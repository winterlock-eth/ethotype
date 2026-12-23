// SPDX-License-Identifier: CC0-1.0
pragma solidity 0.8.33;

import {Simple, PhoneFirst, Backdoor} from "../src/Policies.sol";
import {LaptopFirst} from "../src/LaptopFirst.sol";

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
}

contract PoliciesTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function checkRuntime(address deployed, string memory name) private view {
        string memory hexText = vm.readFile(string.concat("runtime/", name, ".hex"));
        bytes memory checked = vm.parseBytes(string.concat("0x", hexText));
        require(keccak256(deployed.code) == keccak256(checked), string.concat(name, " bytecode changed"));
    }

    function testExactRuntimeBytes() public {
        checkRuntime(address(new Simple()), "Simple");
        checkRuntime(address(new PhoneFirst()), "PhoneFirst");
        checkRuntime(address(new LaptopFirst()), "LaptopFirst");
        require(keccak256(type(LaptopFirst).runtimeCode) != keccak256(type(PhoneFirst).runtimeCode));
        checkRuntime(address(new Backdoor()), "Backdoor");
    }

    function testAdminAlone() public {
        require(!new PhoneFirst().canWithdraw(false, false, true));
        require(new Backdoor().canWithdraw(false, false, true));
    }

    function testAll32Decisions() public {
        Simple simple = new Simple();
        PhoneFirst phoneFirst = new PhoneFirst();
        LaptopFirst laptopFirst = new LaptopFirst();
        Backdoor backdoor = new Backdoor();
        for (uint256 i = 0; i < 8; ++i) {
            bool p = i & 1 != 0;
            bool s = i & 2 != 0;
            bool a = i & 4 != 0;
            require(simple.canWithdraw(p, s, a) == p);
            require(phoneFirst.canWithdraw(p, s, a) == (p && s));
            require(laptopFirst.canWithdraw(p, s, a) == (p && s));
            require(backdoor.canWithdraw(p, s, a) == ((p && s) || a));
        }
    }
}
