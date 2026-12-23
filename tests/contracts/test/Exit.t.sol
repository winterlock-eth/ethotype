// SPDX-License-Identifier: CC0-1.0
pragma solidity 0.8.33;

import {ImmediateExit, DelayedExit, VendorVeto} from "../src/Exit.sol";
import {Policy, PhoneFirst, Simple} from "../src/Policies.sol";
import {LaptopFirst} from "../src/LaptopFirst.sol";

interface ExitVm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function prank(address sender) external;
    function warp(uint256 time) external;
}

contract ExitTest {
    ExitVm constant vm = ExitVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant VENDOR = address(0xBEEF);
    address constant OUTSIDER = address(0xCAFE);
    uint256 constant START = 10 days;
    address first;
    address next;

    function setUp() public {
        vm.warp(START);
        first = address(new PhoneFirst());
        next = address(new Simple());
    }

    function checkRuntime(address deployed, string memory name) private view {
        string memory hexText = vm.readFile(string.concat("runtime/", name, ".hex"));
        bytes memory checked = vm.parseBytes(string.concat("0x", hexText));
        require(keccak256(deployed.code) == keccak256(checked), string.concat(name, " bytecode changed"));
    }

    function active(address controller) private view returns (address) {
        (bool ok, bytes memory data) = controller.staticcall("");
        require(ok && data.length == 32, "invalid implementation getter");
        return abi.decode(data, (address));
    }

    // The test contract owns each controller. Use prank for other callers.
    function request(address controller, address target) private returns (bool) {
        (bool ok,) = controller.call(abi.encodePacked(target));
        return ok;
    }

    function testExactExitRuntimes() public {
        checkRuntime(address(new ImmediateExit(first)), "ImmediateExit");
        checkRuntime(address(new DelayedExit(first)), "DelayedExit");
        checkRuntime(address(new VendorVeto(first, VENDOR)), "VendorVeto");
    }

    function testImmediateOwnerSwitchChangesSelectedPolicy() public {
        address controller = address(new ImmediateExit(first));
        vm.prank(OUTSIDER);
        require(!request(controller, next));
        require(!request(controller, address(0)));
        require(active(controller) == first);
        // A read-only consumer resolves the policy through the same controller each time.
        require(!Policy(active(controller)).canWithdraw(true, false, false));
        require(request(controller, next));
        require(active(controller) == next);
        require(Policy(active(controller)).canWithdraw(true, false, false));
    }

    function testDelayRequiresOwnerConfirmationAt48Hours() public {
        address controller = address(new DelayedExit(first));
        require(!request(controller, address(0)));
        require(request(controller, next));
        require(active(controller) == first);
        vm.warp(START + 48 hours - 1);
        require(!request(controller, next));
        vm.warp(START + 48 hours);
        vm.prank(OUTSIDER);
        require(!request(controller, next));
        require(active(controller) == first);
        require(request(controller, next));
        require(active(controller) == next);
    }

    function testReplacingPendingTargetRestartsDelay() public {
        address controller = address(new DelayedExit(first));
        address replacement = address(new LaptopFirst());
        require(request(controller, next));
        vm.warp(START + 24 hours);
        require(request(controller, replacement));
        vm.warp(START + 48 hours);
        require(!request(controller, replacement));
        vm.prank(OUTSIDER);
        require(!request(controller, next));
        require(active(controller) == first);
        vm.warp(START + 72 hours);
        require(request(controller, replacement));
        require(active(controller) == replacement);
    }

    function testVendorConsentIsTargetSpecificAndSingleUse() public {
        address controller = address(new VendorVeto(first, VENDOR));
        require(!request(controller, next));
        vm.warp(START + 365 days);
        vm.prank(OUTSIDER);
        require(!request(controller, next));
        require(!request(controller, next));
        vm.prank(VENDOR);
        require(request(controller, next));
        require(active(controller) == first);
        require(!request(controller, address(new LaptopFirst())));
        vm.prank(OUTSIDER);
        require(!request(controller, next));
        require(active(controller) == first);
        require(request(controller, next));
        require(active(controller) == next);
        require(!request(controller, next));
    }

    function testVendorCanWithdrawConsentBeforeOwnerActs() public {
        address controller = address(new VendorVeto(first, VENDOR));
        vm.prank(VENDOR);
        require(request(controller, next));
        vm.prank(VENDOR);
        require(request(controller, address(0)));
        require(!request(controller, next));
        require(!request(controller, address(0)));
        require(active(controller) == first);
    }
}
