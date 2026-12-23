"""Small offline evaluator. Only a trusted preparation step can supply the pin."""
from hashlib import sha256
import json

from . import content, inputs

MAX_BYTES = 2048
FORMAT = "pcc-guard-v1"


def _run(program, words):
    # Mirrors readProgram in lean/PccCodec.lean. Distinguish bool from int.
    if type(program) is not str or not 1 <= len(program) <= 127:
        raise ValueError("Invalid predicate length")
    stack = []
    for op in program:
        if op == "z":
            stack.append(0)
        elif op in "01234567" and int(op) < len(words):
            stack.append(words[int(op)])
        elif op in "=!&|" and len(stack) >= 2:
            y, x = stack.pop(), stack.pop()
            expected = int if op in "=!" else bool
            if type(x) is not expected or type(y) is not expected:
                raise ValueError("Invalid operand types")
            if expected is int:
                stack.append(x == y if op == "=" else x != y)
            else:
                stack.append(x and y if op == "&" else x or y)
        else:
            raise ValueError("Invalid instruction or stack")
    if len(stack) != 1 or type(stack[0]) is not bool:
        raise ValueError("Expected one Boolean")
    return stack[0]


def _encode(record):
    return json.dumps(record, sort_keys=True, separators=(",", ":")).encode("ascii") + b"\n"


def _package(prop, code, names, proof, program):
    """Called after the kernel accepts the exact program. No observed values."""
    _run(program, (0,) * len(names))
    return _encode(dict(format=FORMAT, property=prop, runtime_sha256=sha256(code).hexdigest(),
                        proof=content.cid(proof), inputs=names, program=program))


def evaluate(packet, pin, code, observations, *, property_id=None):
    """Return a receipt for named, independently authenticated uint256 observations.

    pin must come from the trusted wallet build or local preparation, never
    from the supplier of the packet. No Lean, networking, or disk access.
    """
    try:
        if (type(packet) is not bytes or len(packet) > MAX_BYTES or type(pin) is not str
                or content.cid(packet) != pin):
            raise ValueError("Prepared predicate differs from the trusted CID")
        record = json.loads(packet)
        if (type(record) is not dict or set(record) !=
                {"format", "property", "runtime_sha256", "proof", "inputs", "program"}
                or record["format"] != FORMAT or packet != _encode(record)
                or not content.valid(record["property"], content.DAG) or not content.valid(record["proof"])):
            raise ValueError("Malformed prepared predicate")
        if property_id is not None and record["property"] != property_id:
            raise ValueError("Wrong property")
        if (type(code) is not bytes or not 1 <= len(code) <= 24576
                or sha256(code).hexdigest() != record["runtime_sha256"]):
            raise ValueError("Different runtime bytecode")
        names = record["inputs"]
        inputs.header(names)
        if not names or inputs.split(names)[0] or type(observations) is not dict or observations.keys() != set(names):
            raise ValueError("Supply exactly the named observations from the prepared predicate")
        words = tuple(observations[name] for name in names)
        if any(type(n) is not int or not 0 <= n < 2**256 for n in words):
            raise ValueError("Expected uint256 observations")
        ok = _run(record["program"], words)
        return dict(verdict="PASS" if ok else "FAIL", property=record["property"],
                    proof=record["proof"], prepared=pin)
    except (ValueError, TypeError, RecursionError) as err:
        return dict(verdict="UNKNOWN", reason=str(err))
