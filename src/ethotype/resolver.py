"""Collect snapshot inputs and discover candidate proof sets. Only the offline verifier decides."""
from hashlib import sha256
from itertools import islice
import zlib

from . import composition, inputs, ipfs, library, property_dag, verifier

MAX_OFFERS = 4
MAX_STEPS = 256
MAX_REPLAYS = 4


def _offers(prop, code, proof_cid=None):
    if proof_cid:
        try:
            yield ipfs.get(proof_cid)
        except ipfs.IpfsError as e:
            raise ipfs.IpfsError(f"Fetching proof {proof_cid} failed. {e}") from e
        return
    yield from _discovered(prop, code)


def _discovered(prop, code):
    keys = ipfs.discover(prop, sha256(code).hexdigest(), *library.indexes())
    for key in keys:
        try:
            yield ipfs.get(key)
        except ValueError:
            continue


class Search:
    """A fact is identified by its property and ordered positions in the wallet's observations."""
    def __init__(self, prop, rule, codes):
        self.target = (prop, tuple(range(len(codes))))
        self.codes = codes
        self.rules = {prop: rule}
        self.cache = {}
        self.steps = 0

    def _dependencies(self, key, code, raw):
        prop, positions = key
        paths, _ = inputs.split(inputs.names(self.rules[prop]))
        if key == self.target and not paths and not raw.startswith(b"proof-v2 LINK "):
            return ()
        if key != self.target and not paths and raw.startswith(composition._header(code, "PASS") + b"\n"):
            return ()
        deps = []
        for local, child in composition.premises(raw, code):
            if child not in self.rules:
                self.rules[child] = property_dag.fetch(child)
            selected = composition.subjects(paths, positions, local, self.rules[child])
            deps.append((child, selected))
        return tuple(deps)

    def _extend(self, deps, active, plan):
        if not deps:
            yield plan
            return
        for extended in self.plans(deps[0], active, plan):
            yield from self._extend(deps[1:], active, extended)

    def plans(self, key, active, plan, offers=None):
        """Yield children before parents. Backtrack on bad providers within a work budget."""
        if key in plan:
            yield plan
            return
        if key in active or len(active) + len(plan) >= composition.MAX_NODES or self.steps >= MAX_STEPS:
            return
        prop, positions = key
        code = self.codes[positions[0]]
        if offers is None:
            if (prop, code) not in self.cache:
                self.cache[prop, code] = tuple(islice(_offers(prop, code), MAX_OFFERS))
            offers = self.cache[prop, code]
        for block in offers:
            if self.steps >= MAX_STEPS:
                return
            self.steps += 1
            try:
                deps = self._dependencies(key, code, composition.unpack(block))
            except (ValueError, zlib.error):
                continue
            for extended in self._extend(deps, active | {key}, plan):
                yield {**extended, key: verifier.Claim(positions, self.rules[prop], block)}


def resolve(prop, rule, codes, proof_cid=None):
    """Yield complete, untrusted candidates. The wallet can replay these after disconnecting."""
    if isinstance(proof_cid, bytes):
        # A local proof is self-contained. No dependency lookup is permitted.
        yield (verifier.Claim((0,), rule, proof_cid),)
        return
    search = Search(prop, rule, codes)
    paths, _ = inputs.split(inputs.names(rule))
    offers = _offers(prop, codes[0], proof_cid)
    if paths:
        offers = islice(offers, MAX_OFFERS)
    remaining = MAX_REPLAYS
    try:
        yield from _replay(search, offers, paths, remaining)
    except ipfs.IpfsError as e:
        if proof_cid:
            raise
        raise ipfs.IpfsError(f"IPFS proof discovery failed. Retry or use --proof CID_OR_FILE. {e}") from e


def _replay(search, offers, paths, remaining):
    for plan in search.plans(search.target, set(), {}, offers):
        if len(plan) > 1:
            if not remaining:
                continue
            remaining -= 1
        yield tuple(plan.values())
        if paths and not remaining:
            break


def observe(snapshots, names, wallet):
    """Resolve only declared paths, at one block, before processing any provider hints."""
    if not 1 <= len(snapshots) <= verifier.MAX_BATCH:
        raise ValueError("Expected 1–100 targets")
    paths, scalars = inputs.split(names)
    codes, addresses, rows, seen = None, [], [], {}
    for snap in snapshots:
        if snap.block_hash != snapshots[0].block_hash or (paths or len(snapshots) > 1) and not snap.block_hash:
            raise ValueError("Batch and code inputs require one block hash")
        values = inputs.collect(scalars, wallet, snap.observe)
        rows.append(values)
        subjects = {"": snap}
        row = []
        for path in paths:
            parent, _, slot = path.rpartition("/")
            address = subjects[parent].dependency("code:" + slot)
            if address not in seen:
                seen[address] = snap.at(address)
            subjects[path] = seen[address]
            row.append(address)
        current = tuple(subject.code for subject in subjects.values())
        if codes is not None and current != codes:
            raise ValueError("Batch requires the same ordered runtimes")
        codes = current
        addresses.append(tuple(row))
    return codes, tuple(addresses), tuple(rows)
