// SPDX-License-Identifier: CC0-1.0
pragma solidity 0.8.33;

// A wallet evaluates the policy on the results of three independent checks
// for the same payment. A caller must never supply its own approval flags.
interface Policy {
    function canWithdraw(bool phone, bool laptop, bool admin) external pure returns (bool);
}

contract Simple is Policy {
    function canWithdraw(bool phone, bool, bool) external pure returns (bool) {
        return phone;
    }
}

contract PhoneFirst is Policy {
    function canWithdraw(bool phone, bool laptop, bool) external pure returns (bool) {
        return phone && laptop;
    }
}

contract Backdoor is Policy {
    function canWithdraw(bool phone, bool laptop, bool admin) external pure returns (bool) {
        return (phone && laptop) || admin;
    }
}
