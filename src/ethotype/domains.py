"""Look up a single catalog under pcc.<domain>. Never follow offchain redirects."""
from base64 import b32encode, b32decode
from ipaddress import ip_address
import os
import re
import shutil
import subprocess
import sys

from . import dnssec, ipfs

UNIVERSAL = "0xeEeEEEeE14D718C2B47D9923Deab1335E144EeEe"
IPFS_NS = b"\xe3\x01"  # ERC-1577 IPFS multicodec
PUBLIC_DNS = "1.1.1.1"
LABEL = re.compile(r"[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?")


def name(domain):
    labels = domain.split(".")
    if (len(labels) < 2 or len(domain) > 240 or labels[-1].isdigit()
            or not all(LABEL.fullmatch(s) for s in labels)
            or (labels[-1] == "eth" and any(s.startswith("xn--") or s[2:4] == "--"
                                              for s in labels))):
        raise ValueError("Expected a lowercase ASCII domain or ENS name")
    return "pcc." + domain


def record(domain, key):
    host = name(domain)
    if host.endswith(".eth"):
        value = IPFS_NS + b32decode(key[1:].upper() + "======")
        return f"{host} contenthash ipfs://{key} (0x{value.hex()})"
    return f'_dnslink.{host}. IN TXT "dnslink=/ipfs/{key}"'


def _delv(query, server=None):
    """Ask one resolver and check the signatures here. None means the answer did not validate."""
    opts = ["@" + server] if server else []
    try:
        proc = subprocess.run(["delv", *opts, "+nottl", "+noclass", "+nodnssec", "+trust",
                               "-q", query, "-t", "TXT"], capture_output=True, timeout=12)
    except (FileNotFoundError, subprocess.TimeoutExpired):
        return None
    lines = proc.stdout.decode("ascii").splitlines()
    if lines and lines[0] == "; negative response, fully validated":
        raise ValueError(f"No catalog is published at {query} Check the domain name.")
    # Accept a direct TXT record only. Associate the trust marker with its own RRset.
    valid = proc.returncode == 0 and lines and lines[0] in ("; fully validated", "; unsigned answer")
    return lines if valid else None


def _builtin(query, server=None):
    """The same in Python. It cannot prove that a domain is unsigned, so it never returns such an answer."""
    lines = dnssec.lookup(query, server or dnssec.system_resolver())
    if lines and lines[0] == "; fully validated":
        return lines
    if server and lines and lines[0] == "; no record":
        raise ValueError(f"No catalog found at {query} Check the domain name.")
    if server and lines:
        raise ValueError(f"The answer for {query} is not signed and may be forged. Ask the publisher to enable "
                         "DNSSEC, install BIND delv to browse unsigned domains, or use a reviewed catalog CID.")
    return None


def _ask(query, server=None):
    """Either check may accept an answer. macOS brings a delv that cannot verify anything."""
    return (_delv(query, server) if shutil.which("delv") else None) or _builtin(query, server)


def dnslink(host, browse):
    query = "_dnslink." + host + "."
    server = os.environ.get("ETHOTYPE_DNS_SERVER")
    lines = _ask(query, str(ip_address(server)) if server else None)
    # Many routers and Ubuntu's default resolver drop signatures. A public resolver only carries
    # the signed answer, but it sees the name. Never ask it in private mode or against a choice.
    if lines is None and not server and not ipfs.use_kubo():
        print(f"Your DNS resolver did not return a verifiable answer. Asking {PUBLIC_DNS} and "
              "checking the signature here.", file=sys.stderr)
        lines = _ask(query, PUBLIC_DNS)
    if lines is None:
        raise ValueError(f"No validated DNS response for {query} Set ETHOTYPE_DNS_SERVER to a "
                         "DNSSEC-capable resolver IP or use a reviewed catalog CID.")
    if lines[0] == "; unsigned answer":
        if not browse:
            raise ValueError("Unsigned DNSLink. Verify the CID independently or enable DNSSEC")
        print("WARNING unsigned DNSLink, verify the CID independently", file=sys.stderr)
    matches = []
    for line in lines[1:]:
        parts = line.split(None, 2)
        if len(parts) != 3 or parts[0].lower() != query or parts[1] != "TXT":
            raise ValueError(f"Expected direct TXT records at {query}")
        value = parts[2].replace('" "', '')
        if value.startswith('"dnslink='):
            item = re.fullmatch(r'"dnslink=/ipfs/([a-z2-7]+)"', value)
            if not item or not ipfs.valid(item[1]):
                raise ValueError("Expected a direct DNSLink to an Ethotype catalog CID")
            matches.append(item[1])
    if len(matches) != 1:
        raise ValueError(f"Expected one DNSLink at {query}")
    return matches[0]


def cast(*args):
    proc = subprocess.run(["cast", *args], cwd="/", capture_output=True, timeout=8)
    if proc.returncode:
        raise ValueError("Failed to encode or decode ENS record with Foundry cast")
    return proc.stdout.decode("ascii").strip()


def ens(host, rpc):
    if not shutil.which("cast"):
        raise ValueError("Names ending in .eth need the cast command from Foundry. Install it from "
                         "https://getfoundry.sh, or use a DNS name or a reviewed catalog CID.")
    url = os.environ.get("ENS_RPC_URL") or os.environ.get("ETH_RPC_URL")
    if not url or rpc("eth_chainId", [], url) != "0x1":
        raise ValueError("Set ENS_RPC_URL to a trusted Ethereum mainnet RPC endpoint")
    wire = b"".join(bytes([len(s)]) + s.encode("ascii") for s in host.split(".")) + b"\0"
    inner = cast("calldata", "contenthash(bytes32)", cast("namehash", host))
    data = cast("calldata", "resolve(bytes,bytes)", "0x" + wire.hex(), inner)
    raw = rpc("eth_call", [{"to": UNIVERSAL, "data": data}, "latest"], url)
    if not re.fullmatch(r"0x[0-9a-fA-F]+", raw):
        raise ValueError("Invalid ENS RPC response")
    fields = cast("abi-decode", "resolve(bytes,bytes)(bytes,address)", raw).splitlines()
    if (len(fields) != 2 or not re.fullmatch(r"0x[0-9a-fA-F]+", fields[0])
            or not re.fullmatch(r"0x[0-9a-fA-F]{40}", fields[1]) or int(fields[1], 16) == 0):
        raise ValueError("No ENS resolver for this catalog")
    encoded = cast("abi-decode", "contenthash(bytes32)(bytes)", fields[0])
    content = bytes.fromhex(encoded.removeprefix("0x"))
    key = "b" + b32encode(content[len(IPFS_NS):]).decode().lower().rstrip("=")
    if not content.startswith(IPFS_NS) or not ipfs.valid(key):
        raise ValueError("Expected ENS contenthash to point to an Ethotype catalog CID")
    return key


def resolve(domain, rpc, *, browse=False):
    host = name(domain)
    return ens(host, rpc) if host.endswith(".eth") else dnslink(host, browse)
