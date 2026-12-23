// SPDX-License-Identifier: CC0-1.0
pragma solidity 0.8.33;

// Toy migration controllers. Send a packed 20-byte destination to switch.
// An empty call reads the current implementation address.
abstract contract Controller {
    // Slots 0..3 / owner, active implementation, pending implementation, request time
    constructor(address first) {
        require(first != address(0));
        assembly {
            sstore(0, caller())
            sstore(1, first)
        }
    }
}

contract ImmediateExit is Controller {
    constructor(address first) Controller(first) {}

    fallback() external {
        assembly {
            if iszero(calldatasize()) {
                mstore(0, sload(1))
                return(0, 32)
            }
            if iszero(eq(caller(), sload(0))) { revert(0, 0) }
            let target := shr(96, calldataload(0))
            if iszero(target) { revert(0, 0) }
            sstore(1, target)
        }
    }
}

contract DelayedExit is Controller {
    constructor(address first) Controller(first) {}

    fallback() external {
        assembly {
            if iszero(calldatasize()) {
                mstore(0, sload(1))
                return(0, 32)
            }
            if iszero(eq(caller(), sload(0))) { revert(0, 0) }
            let target := shr(96, calldataload(0))
            if iszero(target) { revert(0, 0) }
            if iszero(eq(target, sload(2))) {
                sstore(2, target)
                sstore(3, timestamp())
                stop()
            }
            if lt(sub(timestamp(), sload(3)), 172800) { revert(0, 0) }
            sstore(1, target)
            sstore(2, 0)
        }
    }
}

contract VendorVeto is Controller {
    constructor(address first, address vendor) Controller(first) {
        require(vendor != msg.sender && vendor != address(0));
        assembly { sstore(4, vendor) }
    }

    fallback() external {
        assembly {
            if iszero(calldatasize()) {
                mstore(0, sload(1))
                return(0, 32)
            }
            let target := shr(96, calldataload(0))
            if eq(caller(), sload(4)) {
                sstore(2, target)
                stop()
            }
            if iszero(eq(caller(), sload(0))) { revert(0, 0) }
            if iszero(target) { revert(0, 0) }
            if iszero(eq(sload(2), target)) { revert(0, 0) }
            sstore(1, target)
            sstore(2, 0)
        }
    }
}
