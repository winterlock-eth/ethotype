//! Validate one TXT record from the DNS root down, for systems without a working BIND delv.
//!
//! Only a positive answer with an unbroken chain of signatures counts. Anything else, including an
//! algorithm or a layout this file does not know, is refused. The resolver is never trusted.
