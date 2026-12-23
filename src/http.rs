//! The few HTTP requests that Ethotype makes. Bounded, with checked certificates.
use crate::{
    VERSION,
    error::{Error, Kind, Result},
    invalid, need,
};
use rustls::{
    ClientConfig, ClientConnection, RootCertStore, StreamOwned,
    pki_types::{CertificateDer, ServerName, pem::PemObject},
};
use serde_json::Value;
use std::{
    io::{Read, Write},
    path::Path,
    sync::{Arc, OnceLock},
    time::Duration,
};
use ureq::{
    Agent, Body, Proxy,
    http::Response,
    unversioned::{
        resolver::DefaultResolver,
        transport::{
            Buffers, ConnectProxyConnector, ConnectionDetails, Connector, Either, LazyBuffers, NextTimeout,
            SocksConnector, TcpConnector, Transport, TransportAdapter,
        },
    },
};

/// Follow at most this many redirects, like most programs do.
const REDIRECTS: u32 = 10;

/// GET without redirects. Returns the body and the value of one response header.
pub fn get(url: &str, headers: &[(&str, &str)], header: &str, limit: usize) -> Result<(Vec<u8>, String)> {
    get_with(agent()?, url, headers, header, limit)
}

fn get_with(
    agent: &Agent,
    url: &str,
    headers: &[(&str, &str)],
    header: &str,
    limit: usize,
) -> Result<(Vec<u8>, String)> {
    let request = headers.iter().fold(agent.get(url), |request, (name, value)| request.header(*name, *value));
    let response = timed(request, 15).max_redirects(0).build().call().map_err(failure)?;
    need!(response.status() == 200, "HTTP {}", response.status().as_u16());
    // Two values are as wrong as none.
    let values = response.headers().get_all(header).iter().map(|value| value.to_str().unwrap_or("?"));
    let value = values.collect::<Vec<_>>().join(", ");
    Ok((body(response, limit, "oversized block")?, value))
}

/// POST one JSON value and return the body of a successful answer.
pub fn post(url: &str, value: &Value, limit: usize) -> Result<Vec<u8>> {
    post_with(agent()?, url, value, limit)
}

fn post_with(agent: &Agent, url: &str, value: &Value, limit: usize) -> Result<Vec<u8>> {
    let request = agent.post(url).header("Content-Type", "application/json").header("Accept-Encoding", "identity");
    let response = timed(request, 10).max_redirects(REDIRECTS).build().send(value.to_string()).map_err(failure)?;
    need!(response.status().is_success(), "HTTP {}", response.status().as_u16());
    body(response, limit, "Oversized RPC response")
}

/// Stream a file of any size over HTTPS. progress receives the bytes so far and the expected total.
/// The caller must check a digest.
pub fn download(url: &str, sink: &mut dyn Write, progress: &mut dyn FnMut(u64, Option<u64>)) -> Result {
    download_with(agent()?, true, url, sink, progress)
}

fn download_with(
    agent: &Agent,
    https: bool,
    url: &str,
    sink: &mut dyn Write,
    progress: &mut dyn FnMut(u64, Option<u64>),
) -> Result {
    let request = agent.get(url).header("Accept-Encoding", "identity");
    let request = timed(request, 60).https_only(https).max_redirects(REDIRECTS).build();
    let mut response = request.call().map_err(failure)?;
    need!(response.status().is_success(), "HTTP {}", response.status().as_u16());
    let total = response.body().content_length();
    let mut reader = response.body_mut().as_reader();
    let (mut chunk, mut done) = (vec![0; 1 << 16], 0);
    loop {
        let size = reader.read(&mut chunk).map_err(|err| failure(err.into()))?;
        if size == 0 {
            return Ok(());
        }
        sink.write_all(&chunk[..size])?;
        done += size as u64;
        progress(done, total);
    }
}

fn body(mut response: Response<Body>, limit: usize, oversized: &str) -> Result<Vec<u8>> {
    // Reject an oversized stream even without a length.
    let mut data = Vec::new();
    if response.body().content_length().is_none_or(|length| length <= limit as u64) {
        let reader = response.body_mut().as_reader();
        reader.take(limit as u64 + 1).read_to_end(&mut data).map_err(|err| failure(err.into()))?;
        if data.len() <= limit {
            return Ok(data);
        }
    }
    Err(invalid!("{oversized}"))
}

/// The limit applies to connecting and then to each wait for the network, not to the whole transfer.
fn timed<B>(
    request: ureq::RequestBuilder<B>,
    seconds: u64,
) -> ureq::config::ConfigBuilder<ureq::typestate::RequestScope<B>> {
    let limit = Some(Duration::from_secs(seconds));
    request.config().timeout_connect(limit).timeout_per_read(limit).timeout_per_write(limit)
}

/// Never repeat the address, because that of an RPC endpoint can hold a key. A server can choose parts of
/// other texts.
fn failure(err: ureq::Error) -> Error {
    let text = match err {
        ureq::Error::Http(_) | ureq::Error::BadUri(_) => "invalid address".into(),
        ureq::Error::RequireHttpsOnly(_) => "redirect to an address without HTTPS".into(),
        ureq::Error::Timeout(_) => "timed out".into(),
        ureq::Error::Io(err) => err.to_string(),
        err => err.to_string(),
    };
    Error::new(Kind::Os, escaped(&text, 200))
}

/// A text from outside for the terminal, escaped like ascii() in Python and bounded.
pub fn escaped(text: &str, limit: usize) -> String {
    let mut out = String::new();
    for c in text.chars().take(limit) {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            ' '..='~' => out.push(c),
            ..='\u{ff}' => out.push_str(&format!("\\x{:02x}", c as u32)),
            ..='\u{ffff}' => out.push_str(&format!("\\u{:04x}", c as u32)),
            _ => out.push_str(&format!("\\U{:08x}", c as u32)),
        }
    }
    out.truncate(limit);
    out
}

fn agent() -> Result<&'static Agent> {
    static AGENT: OnceLock<Result<Agent>> = OnceLock::new();
    AGENT
        .get_or_init(|| {
            let extra = std::env::var_os("SSL_CERT_FILE").filter(|path| !path.is_empty());
            build(extra.as_ref().map(Path::new), Proxy::try_from_env())
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// rustls marks ring as deprecated because it has no post-quantum key exchange, and the alternative needs
/// CMake. That key exchange protects recorded traffic from being read in the future. Ethotype asks for
/// public data. Nobody can change it on the way with either library.
#[expect(deprecated)]
fn provider() -> Arc<rustls::crypto::CryptoProvider> {
    Arc::new(rustls::crypto::ring::default_provider())
}

/// Trust Mozilla's authorities, and those in the file extra for networks that have their own.
fn build(extra: Option<&Path>, proxy: Option<Proxy>) -> Result<Agent> {
    let mut roots = RootCertStore { roots: webpki_roots::TLS_SERVER_ROOTS.to_vec() };
    if let Some(path) = extra {
        let data = std::fs::read(path).map_err(|err| Error::file(path, err))?;
        let (added, _) = roots.add_parsable_certificates(CertificateDer::pem_slice_iter(&data).flatten());
        need!(added > 0, "{} contains no certificate", path.display());
    }
    let config = ClientConfig::builder_with_provider(provider())
        .with_safe_default_protocol_versions()
        .map_err(|err| invalid!("{err}"))?
        .with_root_certificates(roots)
        .with_no_client_auth();
    let connector =
        ().chain(SocksConnector::default())
            .chain(ConnectProxyConnector::default())
            .chain(TcpConnector::default())
            .chain(Tls(Arc::new(config)));
    // Every request opens its own connection. An idle one may be gone after minutes of Lean.
    let config = Agent::config_builder()
        .http_status_as_error(false)
        .max_idle_connections(0)
        .user_agent(format!("ethotype/{VERSION}"))
        .proxy(proxy)
        .build();
    Ok(Agent::with_parts(config, connector, DefaultResolver::default()))
}

/// ureq can use Mozilla's authorities or a list of certificates, but not both. This is its own connector
/// with a configuration that has both.
#[derive(Debug)]
struct Tls(Arc<ClientConfig>);

impl<In: Transport> Connector<In> for Tls {
    type Out = Either<In, Secure>;

    fn connect(
        &self,
        details: &ConnectionDetails,
        chained: Option<In>,
    ) -> std::result::Result<Option<Self::Out>, ureq::Error> {
        let Some(transport) = chained else { return Ok(None) };
        if !details.needs_tls() || transport.is_tls() {
            return Ok(Some(Either::A(transport)));
        }
        let host = details.uri.host().unwrap_or_default().trim_matches(['[', ']']);
        let name = ServerName::try_from(host).map_err(|_| ureq::Error::Tls("invalid host name"))?.to_owned();
        let mut connection = ClientConnection::new(self.0.clone(), name).map_err(std::io::Error::other)?;
        let mut socket = TransportAdapter::new(transport.boxed(), details.current_time.clone());
        socket.set_timeout(details.timeout);
        connection.complete_io(&mut socket)?;
        let buffers = LazyBuffers::new(details.config.input_buffer_size(), details.config.output_buffer_size());
        Ok(Some(Either::B(Secure { buffers, stream: StreamOwned::new(connection, socket) })))
    }
}

struct Secure {
    buffers: LazyBuffers,
    stream: StreamOwned<ClientConnection, TransportAdapter>,
}

impl std::fmt::Debug for Secure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Secure")
    }
}

impl Transport for Secure {
    fn buffers(&mut self) -> &mut dyn Buffers {
        &mut self.buffers
    }

    fn transmit_output(&mut self, amount: usize, timeout: NextTimeout) -> std::result::Result<(), ureq::Error> {
        self.stream.sock.set_timeout(timeout);
        Ok(self.stream.write_all(&self.buffers.output()[..amount])?)
    }

    fn await_input(&mut self, timeout: NextTimeout) -> std::result::Result<bool, ureq::Error> {
        self.stream.sock.set_timeout(timeout);
        let amount = self.stream.read(self.buffers.input_append_buf())?;
        self.buffers.input_appended(amount);
        Ok(amount > 0)
    }

    fn is_open(&mut self) -> bool {
        self.stream.sock.get_mut().is_open()
    }

    fn is_tls(&self) -> bool {
        true
    }
}

#[cfg(test)]
pub mod testing {
    use super::*;
    use std::{net::TcpListener, sync::mpsc, thread};

    /// Answer one connection after the other with these bytes. Returns the address and what was asked.
    pub fn serve(answers: Vec<Vec<u8>>) -> (String, mpsc::Receiver<String>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap().to_string();
        let (sender, asked) = mpsc::channel();
        thread::spawn(move || {
            for answer in answers {
                let (mut stream, _) = listener.accept().unwrap();
                let _ = sender.send(request(&mut stream));
                let _ = stream.write_all(&answer);
            }
        });
        (address, asked)
    }

    /// One request with its body.
    pub fn request(stream: &mut impl Read) -> String {
        let mut text = String::new();
        let complete = |text: &str| {
            let Some((head, body)) = text.split_once("\r\n\r\n") else { return false };
            let length =
                head.lines().find_map(|line| line.to_lowercase().strip_prefix("content-length: ")?.parse().ok());
            body.len() >= length.unwrap_or(0)
        };
        while !complete(&text) {
            let mut chunk = [0; 4096];
            let size = stream.read(&mut chunk).unwrap();
            assert!(size > 0, "incomplete request");
            text.push_str(std::str::from_utf8(&chunk[..size]).unwrap());
        }
        text
    }

    pub fn answer(status: &str, headers: &str, body: &[u8]) -> Vec<u8> {
        [format!("HTTP/1.1 {status}\r\n{headers}Content-Length: {}\r\n\r\n", body.len()).as_bytes(), body].concat()
    }
}

#[cfg(test)]
mod tests {
    use super::{testing::*, *};
    use crate::sys::{self, TempDir};
    use rustls::{ServerConfig, ServerConnection, pki_types::PrivateKeyDer};
    use serde_json::json;
    use std::{net::TcpListener, process::Command, thread};

    fn plain() -> Agent {
        build(None, None).unwrap()
    }

    fn text<T>(result: Result<T>) -> String {
        result.err().expect("an error").text
    }

    #[test]
    fn blocks_are_bounded_and_never_redirected() {
        let endless = b"HTTP/1.1 200 OK\r\n\r\n123456789".to_vec();
        let chunked = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n9\r\n123456789\r\n0\r\n\r\n".to_vec();
        let (address, asked) = serve(vec![
            answer("200 OK", "X-Root: a\r\n", b"12345678"),
            answer("200 OK", "X-Root: a\r\nx-root: b\r\n", b""),
            answer("200 OK", "", b"123456789"),
            endless,
            chunked,
            b"HTTP/1.1 200 OK\r\nContent-Length: 8\r\n\r\n1234".to_vec(),
            answer("302 Found", "Location: http://127.0.0.1:1/\r\n", b""),
            answer("404 Not Found", "", b""),
            answer("404 \x1b[2J", "", b""),
            b"PASS\r\n\r\n".to_vec(),
        ]);
        let agent = plain();
        let read = || get_with(&agent, &format!("http://{address}/a?b"), &[("Accept", "x/y")], "X-Root", 8);
        assert_eq!(read().unwrap(), (b"12345678".to_vec(), "a".into()));
        assert_eq!(read().unwrap(), (vec![], "a, b".into()));
        for _ in 0..3 {
            assert_eq!(text(read()), "oversized block");
        }
        assert!(read().is_err()); // Cut off.
        assert_eq!(text(read()), "HTTP 302");
        assert_eq!(text(read()), "HTTP 404");
        for _ in 0..2 {
            let text = text(read());
            assert!(!text.contains('\x1b') && !text.starts_with("PASS"), "{text}");
        }
        let first = asked.recv().unwrap().to_lowercase();
        assert!(first.starts_with("get /a?b http/1.1\r\n"), "{first}");
        for line in [&format!("user-agent: ethotype/{VERSION}"), "accept: x/y"] {
            assert_eq!(first.matches(&format!("{line}\r\n")).count(), 1, "{first}");
        }
        assert_eq!(first.matches("accept").count(), 1, "{first}");
    }

    #[test]
    fn posts() {
        let (address, asked) = serve(vec![
            answer("200 OK", "", b"{}"),
            answer("429 Too Many Requests", "", b"{}"),
            answer("200 OK", "", b"123"),
        ]);
        let agent = plain();
        let send = || post_with(&agent, &format!("http://{address}/secret-key"), &json!({"id": 1}), 2);
        assert_eq!(send().unwrap(), b"{}");
        assert_eq!(text(send()), "HTTP 429");
        assert_eq!(text(send()), "Oversized RPC response");
        let first = asked.recv().unwrap();
        assert!(first.starts_with("POST /secret-key ") && first.ends_with("\r\n\r\n{\"id\":1}"), "{first}");
        assert!(first.to_lowercase().contains("content-type: application/json\r\n"), "{first}");
        // The address can hold a key.
        for bad in
            ["https://secret-key:x:y/", "http://secret key/", "http:///secret-key", "http://127.0.0.1:1/secret-key"]
        {
            let text = text(post_with(&agent, bad, &json!({}), 2));
            assert!(!text.contains("secret"), "{text}");
        }
    }

    #[test]
    fn downloads_follow_redirects_over_https_only() {
        let (target, _) =
            serve(vec![answer("200 OK", "", &[7; 100_000]), b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nx".to_vec()]);
        let (address, _) = serve(vec![answer("302 Found", &format!("Location: http://{target}/\r\n"), b"moved")]);
        let agent = plain();
        let (mut data, mut seen) = (vec![], vec![]);
        download_with(&agent, false, &format!("http://{address}/"), &mut data, &mut |done, total| {
            seen.push((done, total))
        })
        .unwrap();
        assert_eq!(data, [7; 100_000]);
        assert!(seen.iter().all(|(_, total)| *total == Some(100_000)) && seen.is_sorted());
        assert_eq!(seen.last().unwrap().0, 100_000);
        // An incomplete file is an error, and so is any step without HTTPS.
        assert!(download_with(&agent, false, &format!("http://{target}/"), &mut vec![], &mut |_, _| ()).is_err());
        assert!(download_with(&agent, true, &format!("http://{target}/"), &mut vec![], &mut |_, _| ()).is_err());
    }

    #[test]
    fn a_proxy_sees_only_the_host() {
        let (address, asked) = serve(vec![answer("403 Forbidden", "", b"\x1b[31m")]);
        let agent = build(None, Some(Proxy::new(&format!("http://{address}")).unwrap())).unwrap();
        assert!(get_with(&agent, "https://one.test/secret", &[], "X", 8).is_err());
        let first = asked.recv().unwrap();
        assert!(first.starts_with("CONNECT one.test:443 HTTP/1.1\r\n") && !first.contains("secret"), "{first}");
    }

    #[test]
    fn certificates() {
        let Some(openssl) = sys::which("openssl") else { return eprintln!("skipped, no openssl") };
        let folder = TempDir::new().unwrap();
        let file = |name: &str| folder.path().join(name);
        std::fs::write(file("ext"), "subjectAltName=DNS:localhost\nbasicConstraints=CA:FALSE\n").unwrap();
        for command in [
            "req -x509 -newkey rsa:2048 -nodes -keyout ca.key -out ca.pem -days 2 -subj /CN=test",
            "req -new -newkey rsa:2048 -nodes -keyout key.pem -out request.pem -subj /CN=localhost",
            "x509 -req -in request.pem -CA ca.pem -CAkey ca.key -CAcreateserial -days 2 -extfile ext -out cert.pem",
        ] {
            let done = Command::new(&openssl).args(command.split(' ')).current_dir(folder.path()).output().unwrap();
            assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
        }
        let chain = CertificateDer::pem_file_iter(file("cert.pem")).unwrap().map(|cert| cert.unwrap()).collect();
        let key = PrivateKeyDer::from_pem_file(file("key.pem")).unwrap();
        let provider = provider();
        let config = ServerConfig::builder_with_provider(provider).with_safe_default_protocol_versions().unwrap();
        let config = Arc::new(config.with_no_client_auth().with_single_cert(chain, key).unwrap());
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        thread::spawn(move || {
            for stream in listener.incoming() {
                let mut stream = StreamOwned::new(ServerConnection::new(config.clone()).unwrap(), stream.unwrap());
                if stream.conn.complete_io(&mut stream.sock).is_ok() {
                    request(&mut stream);
                    stream.write_all(&answer("200 OK", "", b"safe")).unwrap();
                }
            }
        });
        let read = |agent: &Agent, host: &str| get_with(agent, &format!("https://{host}:{port}/"), &[], "X", 8);
        let own = build(Some(&file("ca.pem")), None).unwrap();
        assert_eq!(read(&own, "localhost").unwrap().0, b"safe");
        assert!(text(read(&own, "127.0.0.1")).contains("certificate"));
        assert!(text(read(&plain(), "localhost")).contains("certificate"));
        for bad in ["ext", "absent"] {
            assert!(text(build(Some(&file(bad)), None)).contains(bad));
        }
    }

    #[test]
    fn texts_from_outside() {
        assert_eq!(escaped("a\"'\n\u{1b}[2J\\é\u{202e}🙂", 99), r#"a"'\n\x1b[2J\\\xe9\u202e\U0001f642"#);
        assert_eq!(escaped(&"\n".repeat(200), 101).len(), 101);
    }
}
