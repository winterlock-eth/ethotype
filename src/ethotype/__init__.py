"""Check what a smart contract can do, from its bytecode, with a proof anyone can verify."""
import os

__version__ = "0.1.1"

# Ignoring a setting from the PCC preview could send a private lookup to public gateways.
for _name in ("GATEWAYS", "INDEXES", "PUBLISH_INDEX", "DNS_SERVER", "NO_CACHE"):
    if "PCC_" + _name in os.environ:
        os.environ.setdefault("ETHOTYPE_" + _name, os.environ["PCC_" + _name])
