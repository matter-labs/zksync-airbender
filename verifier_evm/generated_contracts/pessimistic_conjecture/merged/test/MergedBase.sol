// SPDX-License-Identifier: MIT
pragma solidity =0.8.38;

import {IVerificationRegistry} from "../src/GkrWhirVerifier.sol";

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata value) external pure returns (bytes memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function parseJsonAddress(string calldata json, string calldata key) external pure returns (address);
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

contract Create2Factory {
    event ContractCreation(address indexed newContract, bytes32 indexed salt);

    function deployCreate2(bytes32 salt, bytes memory initcode) external returns (address deployed) {
        require(uint256(salt) >> 88 == 0, "unsupported salt");
        bytes32 guardedSalt = keccak256(abi.encode(salt));
        assembly ("memory-safe") {
            deployed := create2(0, add(initcode, 32), mload(initcode), guardedSalt)
            if iszero(deployed) { revert(0, 0) }
        }
        emit ContractCreation(deployed, guardedSalt);
    }
}

abstract contract MergedBase {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    string constant DATA = "../../../debug_data/pessimistic_conjecture/";
    string constant VERIFIER_ARTIFACT = "out/GkrWhirVerifier.sol/GkrWhirVerifier.json";
    uint256 constant EIP170 = 24_576;
    uint256 constant EIP3860 = 49_152;

    address setupAddress;
    uint256 setupInitcodeBytes;
    uint256 setupCreationGas;

    function _installSetup() internal returns (address registry) {
        string memory manifest = vm.readFile("./setup.json");
        registry = vm.parseJsonAddress(manifest, ".registry");
        address factory = vm.parseJsonAddress(manifest, ".factory");
        bytes32 salt = vm.parseJsonBytes32(manifest, ".salt");
        vm.etch(factory, type(Create2Factory).runtimeCode);
        bytes memory init = vm.parseJsonBytes(manifest, ".contract.initcode");
        address expected = vm.parseJsonAddress(manifest, ".contract.address");
        require(init.length > 12 && init.length <= EIP3860, "setup initcode size");
        uint256 beforeCreate = gasleft();
        address deployed = Create2Factory(factory).deployCreate2(salt, init);
        setupCreationGas = beforeCreate - gasleft();
        require(deployed == expected, "setup CREATE2 address");
        bytes memory code = deployed.code;
        require(code.length == init.length - 12 && code.length <= EIP170, "setup runtime size");
        bytes32 expectedHash;
        assembly ("memory-safe") {
            expectedHash := keccak256(add(init, 44), sub(mload(init), 12))
        }
        require(keccak256(code) == expectedHash, "setup runtime bytes");
        require(code.length == vm.parseJsonUint(manifest, ".contract.runtime_bytes"), "manifest size");
        require(keccak256(code) == vm.parseJsonBytes32(manifest, ".contract.runtime_hash"), "manifest runtime hash");
        setupAddress = deployed;
        setupInitcodeBytes = init.length;
    }

    function _hex(string memory path) internal view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.readFile(path)));
    }

    function _deploy(string memory artifact) internal returns (address verifier) {
        (verifier,,) = _deployVerifier(artifact);
    }

    function _deployVerifier(string memory artifact)
        internal
        returns (address verifier, uint256 initcodeBytes, uint256 creationGas)
    {
        string memory json = vm.readFile(artifact);
        bytes memory init = vm.parseJsonBytes(json, ".bytecode.object");
        initcodeBytes = init.length;
        require(initcodeBytes > 0 && initcodeBytes <= EIP3860, "verifier initcode size");
        uint256 beforeCreate = gasleft();
        assembly ("memory-safe") {
            verifier := create(0, add(init, 32), mload(init))
        }
        creationGas = beforeCreate - gasleft();
        require(verifier != address(0), "verifier deployment failed");
        bytes memory code = verifier.code;
        require(code.length > 0 && code.length <= EIP170, "verifier runtime size");
        require(keccak256(code) == keccak256(vm.parseJsonBytes(json, ".deployedBytecode.object")), "verifier runtime bytes");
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

/// A distinct registry implementation installed at the same generated address.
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
