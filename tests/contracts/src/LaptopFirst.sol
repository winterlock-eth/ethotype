// SPDX-License-Identifier: CC0-1.0
pragma solidity 0.8.33;

import {Policy} from "./Policies.sol";

// The laptop approval is evaluated first. The user can sign in either order.
contract LaptopFirst is Policy {
    function canWithdraw(bool phone, bool laptop, bool) external pure returns (bool) {
        return laptop && phone;
    }
}
