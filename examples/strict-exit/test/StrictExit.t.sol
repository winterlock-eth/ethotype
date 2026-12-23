// SPDX-License-Identifier: CC0-1.0
pragma solidity 0.8.33;

import {StrictExit} from "../src/StrictExit.sol";

contract OtherCaller {
    function trySwitch(address controller, address target) external returns (bool) {
        (bool ok,) = controller.call(abi.encodePacked(target));
        return ok;
    }
}

contract StrictExitTest {
    address constant FIRST = address(0x1234);
    address constant NEXT = address(type(uint160).max);
    address controller;

    function setUp() public {
        controller = address(new StrictExit(FIRST));
    }

    function active() private view returns (address) {
        (bool ok, bytes memory result) = controller.staticcall("");
        require(ok && result.length == 32);
        return abi.decode(result, (address));
    }

    function testFuzzOwnerSwitchesImmediately(address target) public {
        require(active() == FIRST);
        (bool ok,) = controller.call(abi.encodePacked(target));
        require(ok == (target != address(0)));
        require(active() == (ok ? target : FIRST));
    }

    function reject(bytes memory data) private {
        (bool ok,) = controller.call(data);
        require(!ok && active() == FIRST);
    }

    function testOnlyPackedNonzeroAddressesAreAccepted() public {
        reject(abi.encodePacked(address(0)));
        reject(abi.encodePacked(bytes19(bytes20(NEXT))));
        reject(abi.encodePacked(NEXT, bytes1(0)));
        reject(abi.encode(NEXT));
        (bool ok,) = controller.call(abi.encodePacked(NEXT));
        require(ok && active() == NEXT);
    }

    function testAnotherCallerCannotSwitch() public {
        require(!new OtherCaller().trySwitch(controller, NEXT));
        require(active() == FIRST);
    }
}
