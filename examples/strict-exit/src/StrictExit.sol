// SPDX-License-Identifier: CC0-1.0
pragma solidity 0.8.33;

/// Empty calldata reads the active implementation. The owner can replace it
/// by sending exactly 20 bytes containing a nonzero address.
contract StrictExit {
    constructor(address first) {
        require(first != address(0));
        assembly {
            sstore(0, caller())
            sstore(1, first)
        }
    }

    fallback() external {
        assembly {
            if iszero(calldatasize()) {
                mstore(0, sload(1))
                return(0, 32)
            }
            if iszero(eq(calldatasize(), 20)) { revert(0, 0) }
            if iszero(eq(caller(), sload(0))) { revert(0, 0) }
            let target := shr(96, calldataload(0))
            if iszero(target) { revert(0, 0) }
            sstore(1, target)
        }
    }
}
