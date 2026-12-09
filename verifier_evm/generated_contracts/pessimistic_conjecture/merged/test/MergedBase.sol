// SPDX-License-Identifier: MIT
pragma solidity =0.8.38;

import {IVerificationRegistry} from "../src/IVerificationRegistry.sol";
import {TestRegistry} from "../src/TestRegistry.sol";

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata value) external pure returns (bytes memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function parseJsonKeys(string calldata json, string calldata key) external pure returns (string[] memory);
    function parseJson(string calldata json, string calldata key) external pure returns (bytes memory);
    function parseJsonBytes32(string calldata json, string calldata key) external pure returns (bytes32);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseJsonString(string calldata json, string calldata key) external pure returns (string memory);
    function toString(uint256 value) external pure returns (string memory);
    function etch(address target, bytes calldata code) external;
}

/// A registry that refuses every mark.
contract RevertingRegistry is IVerificationRegistry {
    function markVerified(bytes32, bytes32) external pure override {
        revert("refused");
    }
}

abstract contract MergedBase {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    string constant DATA = "../../../debug_data/pessimistic_conjecture/";
    string constant VERIFIER_ARTIFACT = "out/GkrWhirVerifier.sol/GkrWhirVerifier.json";
    uint256 constant EIP170 = 24_576;
    uint256 constant EIP3860 = 49_152;

    struct ProgramValues {
        bytes32 setupHash;
        uint32 finalPc;
    }

    TestRegistry registry;
    address setupAddress;
    ProgramValues programValues;
    uint256 setupInitcodeBytes;
    uint256 setupCreationGas;

    function _installSetup() internal {
        string memory manifest = vm.readFile("./setup.json");
        bytes memory init = vm.parseJsonBytes(manifest, ".contract.initcode");
        require(init.length > 12 && init.length <= EIP3860, "setup initcode size");
        (setupAddress, setupCreationGas) = _create(init);
        require(setupAddress != address(0), "setup deployment failed");
        bytes memory code = setupAddress.code;
        require(code.length == init.length - 12 && code.length <= EIP170, "setup runtime size");
        bytes32 expectedHash;
        assembly ("memory-safe") {
            expectedHash := keccak256(add(init, 44), sub(mload(init), 12))
        }
        require(keccak256(code) == expectedHash, "setup runtime bytes");
        require(code.length == vm.parseJsonUint(manifest, ".contract.runtime_bytes"), "manifest size");
        bytes32 runtimeHash = vm.parseJsonBytes32(manifest, ".contract.runtime_hash");
        require(keccak256(code) == runtimeHash, "manifest runtime hash");
        uint256 finalPc = vm.parseJsonUint(manifest, ".final_pc");
        require(finalPc <= type(uint32).max, "manifest final PC");
        programValues = ProgramValues(runtimeHash, uint32(finalPc));
        setupInitcodeBytes = init.length;
    }

    function _hex(string memory path) internal view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.readFile(path)));
    }

    function _deploy(string memory artifact) internal returns (address verifier) {
        (verifier,,) = _deployVerifier(artifact, address(registry), setupAddress, programValues);
    }

    function _verifierInitcode(string memory json, address registryAddress, address setup, ProgramValues memory program)
        internal
        pure
        returns (bytes memory init)
    {
        bytes memory creation = vm.parseJsonBytes(json, ".bytecode.object");
        init = bytes.concat(creation, abi.encode(registryAddress, setup, program.setupHash, program.finalPc));
        require(creation.length > 0 && init.length <= EIP3860, "verifier initcode size");
    }

    function _create(bytes memory init) internal returns (address deployed, uint256 creationGas) {
        uint256 beforeCreate = gasleft();
        assembly ("memory-safe") {
            deployed := create(0, add(init, 32), mload(init))
        }
        creationGas = beforeCreate - gasleft();
    }

    function _deployVerifier(string memory artifact, address registryAddress, address setup, ProgramValues memory program)
        internal
        returns (address verifier, uint256 initcodeBytes, uint256 creationGas)
    {
        string memory json = vm.readFile(artifact);
        bytes memory init = _verifierInitcode(json, registryAddress, setup, program);
        initcodeBytes = init.length;
        (verifier, creationGas) = _create(init);
        require(verifier != address(0), "verifier deployment failed");
        bytes memory code = verifier.code;
        require(code.length > 0 && code.length <= EIP170, "verifier runtime size");
        _clearImmutables(json, code);
        require(keccak256(code) == keccak256(vm.parseJsonBytes(json, ".deployedBytecode.object")), "verifier runtime bytes");
    }

    struct ImmutableReference {
        uint256 length;
        uint256 start;
    }

    function _clearImmutables(string memory json, bytes memory code) internal pure {
        string memory key = ".deployedBytecode.immutableReferences";
        string[] memory ids = vm.parseJsonKeys(json, key);
        for (uint256 i; i < ids.length; ++i) {
            ImmutableReference[] memory refs =
                abi.decode(vm.parseJson(json, string.concat(key, ".", ids[i])), (ImmutableReference[]));
            for (uint256 j; j < refs.length; ++j) {
                uint256 offset = refs[j].start;
                require(refs[j].length == 32 && offset + 32 <= code.length, "immutable bounds");
                assembly ("memory-safe") {
                    mstore(add(add(code, 32), offset), 0)
                }
            }
        }
    }

    function _slice(bytes memory b, uint256 from, uint256 to) internal pure returns (bytes memory out) {
        out = new bytes(to - from);
        for (uint256 i; i < out.length; ++i) {
            out[i] = b[from + i];
        }
    }

    function _copy(bytes memory b) internal pure returns (bytes memory) {
        return _slice(b, 0, b.length);
    }

    function _slice32(bytes memory b, uint256 off) internal pure returns (bytes32 out) {
        assembly ("memory-safe") {
            out := mload(add(add(b, 32), off))
        }
    }

    function _accepts(address v, bytes memory data) internal returns (bytes memory ret) {
        bool ok;
        (ok, ret) = v.call(data);
        require(ok, "unmodified proof must verify");
    }

    function _rejects(address v, bytes memory data) internal returns (bool) {
        (bool ok,) = v.call(data);
        return !ok;
    }
}

/// A distinct registry implementation for testing the constructor's registry selection.
contract AlternateRegistry is IVerificationRegistry {
    address public reporter;
    bytes32 public publicInput;
    bytes32 public auxInput;

    function markVerified(bytes32 pi, bytes32 aux) external override {
        reporter = msg.sender;
        publicInput = pi;
        auxInput = aux;
    }
}
