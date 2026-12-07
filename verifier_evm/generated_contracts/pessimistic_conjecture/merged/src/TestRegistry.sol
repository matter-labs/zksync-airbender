// SPDX-License-Identifier: UNLICENSED
pragma solidity =0.8.38;

/// Minimal `IVerificationRegistry` for tests and local deployments: records every statement a
/// verifier reports (`markVerified`), keyed by (msg.sender, publicInput, auxInput), and keeps
/// the last mark + its reporter for inspection. Anyone may call it and any chain is accepted.
/// A production registry authorizes each verifier address, checks its setup commitment before
/// approval, and compares `auxInput` with the expected recursion chain hash.
// Keeping this source independent lets CreateX deploy the default registry before the verifier.
contract TestRegistry {
    struct Mark {
        bytes32 publicInput;
        bytes32 auxInput;
    }

    event MarkedVerified(address indexed verifier, bytes32 publicInput, bytes32 auxInput);

    /// Number of marks recorded so far.
    uint256 public count;
    /// The most recent mark and who reported it.
    Mark public last;
    address public lastVerifier;
    /// keccak256(abi.encode(msg.sender, publicInput, auxInput)) => recorded
    mapping(bytes32 => bool) public isVerified;

    function markVerified(bytes32 publicInput, bytes32 auxInput) external {
        count += 1;
        last = Mark(publicInput, auxInput);
        lastVerifier = msg.sender;
        isVerified[keccak256(abi.encode(msg.sender, publicInput, auxInput))] = true;
        emit MarkedVerified(msg.sender, publicInput, auxInput);
    }
}
