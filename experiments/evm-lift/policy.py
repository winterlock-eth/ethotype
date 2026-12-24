"""Wallet decision. The installed policy selects the rule independently of the proof."""
from examples.recovery import guard
from local import ETHOTYPE

PROPERTY = "bafyreift4fcqmmqzqse44ajfz3c7tzvxnnysfure6c3bjbyzmhnpnigzpm"
guard.PROGRAM = ETHOTYPE


def evaluate(packet, pin, runtime, observations):
    return guard.evaluate(packet, pin, runtime, observations, prop=PROPERTY)
