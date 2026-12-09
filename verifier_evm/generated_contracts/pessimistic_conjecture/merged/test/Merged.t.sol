// SPDX-License-Identifier: MIT
pragma solidity =0.8.38;

/// The L1 wrap proof, statement and malformed-input controls.
import {TestRegistry} from "../src/TestRegistry.sol";
import {MergedBase, RevertingRegistry, AlternateRegistry} from "./MergedBase.sol";

contract MergedTest is MergedBase {
    event log_named_uint(string key, uint256 val);

    address wrapVerifier;
    bytes proof;
    uint256 gkrBytes;
    uint256 verifierInitcodeBytes;
    uint256 verifierCreationGas;
    string fields;

    function setUp() public {
        _installSetup();
        registry = new TestRegistry();
        (wrapVerifier, verifierInitcodeBytes, verifierCreationGas) =
            _deployVerifier(VERIFIER_ARTIFACT, address(registry), setupAddress, programValues);
        proof = _hex(string.concat(DATA, "single_tx_calldata.hex"));
        fields = vm.readFile(string.concat(DATA, "single_tx_calldata_fields.json"));
        gkrBytes = vm.parseJsonUint(fields, ".gkr_bytes");
        require(vm.parseJsonUint(fields, ".bytes") == proof.length, "calldata and field map disagree");
    }

    function _field(string memory name) internal view returns (uint256 offset, uint256 length) {
        offset = vm.parseJsonUint(fields, string.concat(".fields.", name, ".offset"));
        length = vm.parseJsonUint(fields, string.concat(".fields.", name, ".length"));
    }

    /// Flip the least significant bit of element `j` of the FE-run `name` (stays canonical
    /// unless the element is p − 1).
    function _flipElement(string memory name, uint256 j) internal view returns (bytes memory m) {
        (uint256 offset, uint256 length) = _field(name);
        uint256 bit = 123 * j + 122;
        require(bit < 8 * length, "element out of run");
        m = _copy(proof);
        m[offset + bit / 8] ^= bytes1(uint8(0x80 >> (bit % 8)));
    }

    /// Flip the least significant bit of the last element of the FE-run `name`.
    function _flipLastElement(string memory name) internal view returns (bytes memory m) {
        (, uint256 length) = _field(name);
        return _flipElement(name, 8 * length / 123 - 1);
    }

    function _finalRound(string memory suffix) internal view returns (string memory) {
        return string.concat("whir_", vm.toString(vm.parseJsonUint(fields, ".whir_rounds") - 1), suffix);
    }

    function _flipLastByte(string memory name) internal view returns (bytes memory m) {
        (uint256 offset, uint256 length) = _field(name);
        m = _copy(proof);
        m[offset + length - 1] ^= bytes1(uint8(1));
    }

    function test_create_fits_osaka_limits() external {
        emit log_named_uint("verifier_runtime_bytes", wrapVerifier.code.length);
        emit log_named_uint("verifier_initcode_bytes", verifierInitcodeBytes);
        emit log_named_uint("verifier_create_gas", verifierCreationGas);
        emit log_named_uint("setup_runtime_bytes", setupAddress.code.length);
        emit log_named_uint("setup_initcode_bytes", setupInitcodeBytes);
        emit log_named_uint("setup_create_gas", setupCreationGas);
    }

    function _rejectsConstructor(address registryAddress, address setup, ProgramValues memory program) internal {
        bytes memory init = _verifierInitcode(vm.readFile(VERIFIER_ARTIFACT), registryAddress, setup, program);
        (address verifier,) = _create(init);
        require(verifier == address(0), "invalid constructor arguments accepted");
    }

    function test_constructor_rejects_zero_registry() external {
        _rejectsConstructor(address(0), setupAddress, programValues);
    }

    function test_constructor_rejects_wrong_hash_and_missing_code() external {
        ProgramValues memory program = programValues;
        program.setupHash ^= bytes32(uint256(1));
        _rejectsConstructor(address(registry), setupAddress, program);
        program.setupHash = address(0).codehash;
        _rejectsConstructor(address(registry), address(0), program);
    }

    function test_accepts_setup_deployed_at_another_address_without_a_factory() external {
        address original = setupAddress;
        _installSetup();
        require(setupAddress != original, "setup address reused");
        vm.etch(original, "");
        address verifier = _deploy(VERIFIER_ARTIFACT);
        bytes memory result = _accepts(verifier, proof);
        require(keccak256(result) == keccak256(_hex(string.concat(DATA, "verified_mark.hex"))), "wrong statement");
        require(registry.count() == 1 && registry.lastVerifier() == verifier, "mark not recorded");
    }

    function test_merged_single_tx() external {
        bytes memory result = _accepts(wrapVerifier, proof);
        bytes memory expected = _hex(string.concat(DATA, "verified_mark.hex"));
        require(result.length == 64, "verifier return length");
        require(keccak256(result) == keccak256(expected), "verifier return != Rust verified_mark");
        require(registry.count() == 1 && registry.lastVerifier() == wrapVerifier, "mark not recorded");
        (bytes32 pi, bytes32 aux) = registry.last();
        require(keccak256(abi.encode(pi, aux)) == keccak256(expected), "recorded mark differs");
        require(registry.isVerified(keccak256(abi.encode(wrapVerifier, pi, aux))), "caller mark missing");
        require(!registry.isVerified(keccak256(abi.encode(address(this), pi, aux))), "other caller marked");
        (uint256 registers,) = _field("gkr_registers");
        require(pi == _slice32(proof, registers + 10 * 4), "public input != x10..x17");
        require(aux == _slice32(proof, registers + 18 * 4), "aux input != x18..x25");
    }

    function test_rejects_mutated_gkr_round_pair() external {
        _accepts(wrapVerifier, proof);
        require(_rejects(wrapVerifier, _flipElement("gkr_dr_5_rounds", 0)), "b of a DR round");
        require(_rejects(wrapVerifier, _flipElement("gkr_dr_5_rounds", 1)), "c of a DR round");
        require(_rejects(wrapVerifier, _flipLastElement("gkr_layer_0_rounds")), "c of a circuit round");
    }

    function test_rejects_mutated_evaluations_and_lines() external {
        require(_rejects(wrapVerifier, _flipLastElement("gkr_output_evals")), "output evaluation");
        require(_rejects(wrapVerifier, _flipLastElement("gkr_dr_5_lines")), "LSB line");
        require(_rejects(wrapVerifier, _flipLastElement("gkr_layer_0_evals")), "at-point evaluation");
    }

    function test_rejects_mutated_whir_stream() external {
        require(_rejects(wrapVerifier, _flipElement("whir_0_sumcheck", 0)), "WHIR c0");
        require(_rejects(wrapVerifier, _flipLastElement(_finalRound("_sumcheck"))), "WHIR c2");
        require(_rejects(wrapVerifier, _flipLastElement(_finalRound("_monomials"))), "final monomial");
        require(_rejects(wrapVerifier, _flipLastElement("whir_0_query_0_memory_leaf")), "base leaf");
        require(_rejects(wrapVerifier, _flipLastElement("whir_1_query_0_leaf")), "intermediate leaf");
        require(_rejects(wrapVerifier, _flipLastByte("whir_1_cap")), "intermediate cap");
        require(_rejects(wrapVerifier, _flipLastByte("whir_1_ood")), "OOD value");
        require(_rejects(wrapVerifier, _flipLastByte(_finalRound("_pow_nonce"))), "WHIR PoW nonce");
    }

    function test_rejects_mutated_sibling() external {
        require(_rejects(wrapVerifier, _flipLastByte("whir_0_query_0_memory_path")), "memory+witness sibling");
        require(_rejects(wrapVerifier, _flipLastByte("whir_1_query_0_path")), "intermediate sibling");
        require(_rejects(wrapVerifier, _flipLastByte("whir_0_query_0_setup_path")), "setup sibling");
    }

    function test_rejects_non_canonical_lane() external {
        (uint256 offset,) = _field("gkr_output_evals");
        bytes memory m = _copy(proof);
        m[offset] = 0xff;
        m[offset + 1] = 0xff;
        require(_rejects(wrapVerifier, m), "GKR lane >= p");
        (offset,) = _field("whir_0_query_0_memory_leaf");
        m = _copy(proof);
        m[offset] = 0xff;
        m[offset + 1] = 0xff;
        require(_rejects(wrapVerifier, m), "WHIR lane >= p");
    }

    function test_rejects_nonzero_pad_bit() external {
        require(_rejects(wrapVerifier, _flipLastByte("gkr_layer_0_evals")), "GKR run pad");
        require(_rejects(wrapVerifier, _flipLastByte("gkr_timestamps")), "timestamp run pad");
    }

    function _rejectsRunPad(string memory name) internal {
        (, uint256 length) = _field(name);
        uint256 elements = length * 8 / 123;
        uint256 pad = length * 8 - elements * 123;
        require(pad > 0 && pad < 8, "field map must describe a padded 123-bit run");
        require((elements * 123 + 7) / 8 == length, "run geometry differs");
        require(_rejects(wrapVerifier, _flipLastByte(name)), name);
    }

    function test_rejects_whir_sumcheck_pad() external {
        _rejectsRunPad("whir_0_sumcheck");
        _rejectsRunPad(_finalRound("_sumcheck")); // fold 5: ten fields, then five folding nonces
    }

    function test_rejects_setup_leaf_pad() external {
        _rejectsRunPad("whir_0_query_0_setup_leaf");
    }

    function test_rejects_gkr_round_pad() external {
        _rejectsRunPad("gkr_layer_0_rounds");
    }

    function test_rejects_truncated_extended_or_shifted_streams() external {
        _accepts(wrapVerifier, proof);
        require(_rejects(wrapVerifier, _slice(proof, 0, proof.length - 1)), "truncated");
        require(_rejects(wrapVerifier, bytes.concat(proof, hex"00")), "trailing byte");
        (uint256 offset, uint256 length) = _field("whir_1_query_0_path");
        bytes memory extra = bytes.concat(
            _slice(proof, 0, offset + length),
            _slice(proof, offset + length - 32, offset + length),
            _slice(proof, offset + length, proof.length)
        );
        require(_rejects(wrapVerifier, extra), "extra sibling");
        require(_rejects(wrapVerifier, _slice(proof, 0, gkrBytes)), "GKR section only");
        require(_rejects(wrapVerifier, ""), "empty input");
    }

    function test_rejects_swapped_tree_blocks() external {
        (uint256 mem, uint256 len) = _field("whir_0_query_0_memory_path");
        (uint256 setup, uint256 setupLen) = _field("whir_0_query_0_setup_path");
        if (setupLen < len) len = setupLen; // the setup path stops at the frontier
        bytes memory m = _copy(proof);
        for (uint256 i; i < len; ++i) {
            (m[mem + i], m[setup + i]) = (proof[setup + i], proof[mem + i]);
        }
        require(_rejects(wrapVerifier, m), "memory/setup paths swapped");
    }

    function _rejectsSetupMutation(bytes memory init, bytes memory original, bytes memory altered) internal {
        uint256 count = registry.count();
        vm.etch(setupAddress, altered);
        (address verifier,) = _create(init);
        require(verifier == address(0), "constructor accepted altered setup");
        require(_rejects(wrapVerifier, proof), "altered setup accepted");
        require(registry.count() == count, "altered setup marked");
        vm.etch(setupAddress, original);
    }

    function _flipCodeByte(bytes memory code, uint256 offset) internal pure returns (bytes memory altered) {
        altered = _copy(code);
        altered[offset] ^= 0x01;
    }

    function _setupOffsets() internal view returns (uint256 digestBytes, uint256 cap, uint256 table) {
        uint256 nodes = 1 << vm.parseJsonUint(fields, ".setup_frontier_level");
        digestBytes = vm.parseJsonUint(fields, ".digest_bytes");
        cap = 1 + nodes * digestBytes;
        table = cap + 32 * 8;
    }

    function test_rejects_altered_setup_data() external {
        _accepts(wrapVerifier, proof);
        bytes memory init = _verifierInitcode(vm.readFile(VERIFIER_ARTIFACT), address(registry), setupAddress, programValues);
        bytes memory code = setupAddress.code;
        (, uint256 cap, uint256 table) = _setupOffsets();
        _rejectsSetupMutation(init, code, "");
        _rejectsSetupMutation(init, code, _flipCodeByte(code, 1));
        _rejectsSetupMutation(init, code, _flipCodeByte(code, cap));
        _rejectsSetupMutation(init, code, _flipCodeByte(code, table));
        _rejectsSetupMutation(init, code, bytes.concat(hex"0001", _slice(code, 1, code.length)));
        _accepts(wrapVerifier, proof);
        require(registry.count() == 2, "restored setup did not mark");
    }

    function _rejectsWithRehashedSetup(bytes memory original, bytes memory altered) internal {
        uint256 count = registry.count();
        vm.etch(setupAddress, altered);
        ProgramValues memory program = programValues;
        program.setupHash = keccak256(altered);
        (address verifier,,) = _deployVerifier(VERIFIER_ARTIFACT, address(registry), setupAddress, program);
        require(_rejects(verifier, proof), "proof accepted with rehashed setup mutation");
        require(registry.count() == count, "rehashed setup marked");
        vm.etch(setupAddress, original);
    }

    function test_rejects_rehashed_setup_data() external {
        bytes memory code = setupAddress.code;
        (uint256 digestBytes, uint256 cap, uint256 table) = _setupOffsets();
        _rejectsWithRehashedSetup(code, _flipCodeByte(code, cap));
        // The first table record is linear with its coefficient at byte 2.
        _rejectsWithRehashedSetup(code, _flipCodeByte(code, table + 2));
        bytes memory frontier = _copy(code);
        for (uint256 i = 1; i < cap; i += digestBytes) {
            frontier[i] ^= 0x01;
        }
        _rejectsWithRehashedSetup(code, frontier);
    }

    function test_rejects_altered_register_state() external {
        (uint256 offset,) = _field("gkr_timestamps");
        bytes memory m = _copy(proof);
        m[offset] ^= 0x80; // register 0 low timestamp limb, top bit
        require(_rejects(wrapVerifier, m), "register timestamp limb");
        (offset,) = _field("gkr_registers");
        m = _copy(proof);
        m[offset + 4 * 10] ^= 0x01; // x10 value
        require(_rejects(wrapVerifier, m), "register value");
        require(_rejects(wrapVerifier, _flipLastByte("gkr_memory_cap")), "memory cap");
        require(_rejects(wrapVerifier, _flipLastByte("gkr_external_pow_nonce")), "external PoW nonce");
        require(_rejects(wrapVerifier, _flipLastByte("gkr_batching_pow_nonce")), "batching PoW nonce");
    }

    function test_rejects_wrong_final_pc() external {
        ProgramValues memory program = programValues;
        program.finalPc ^= 1;
        (address wrong,,) = _deployVerifier(VERIFIER_ARTIFACT, address(registry), setupAddress, program);
        require(_rejects(wrong, proof), "verifier with another final PC");
    }

    function test_rejects_external_pow() external {
        address control = _deploy("../negative/external_pow/out/GkrWhirVerifier.sol/GkrWhirVerifier.json");
        require(_rejects(control, proof), "external PoW check missing");
    }

    function test_rejects_batching_pow() external {
        address control = _deploy("../negative/batching_pow/out/GkrWhirVerifier.sol/GkrWhirVerifier.json");
        require(_rejects(control, proof), "batching PoW check missing");
    }

    function test_rejects_query_pow() external {
        uint256 rounds = vm.parseJsonUint(fields, ".whir_rounds");
        for (uint256 r; r < rounds; ++r) {
            address control = _deploy(string.concat(
                "../negative/query_pow_", vm.toString(r), "/out/GkrWhirVerifier.sol/GkrWhirVerifier.json"
            ));
            require(_rejects(control, proof), string.concat("query PoW check missing at round ", vm.toString(r)));
        }
    }

    function test_rejects_folding_pow() external {
        uint256 rounds = vm.parseJsonUint(fields, ".whir_rounds");
        for (uint256 r; r < rounds; ++r) {
            address control = _deploy(string.concat(
                "../negative/folding_pow_", vm.toString(r), "/out/GkrWhirVerifier.sol/GkrWhirVerifier.json"
            ));
            require(_rejects(control, proof), string.concat("folding PoW check missing at round ", vm.toString(r)));
        }
    }

    function test_rejects_ood_pow() external {
        uint256 rounds = vm.parseJsonUint(fields, ".whir_rounds");
        for (uint256 r; r + 1 < rounds; ++r) {
            address control = _deploy(string.concat(
                "../negative/ood_pow_", vm.toString(r), "/out/GkrWhirVerifier.sol/GkrWhirVerifier.json"
            ));
            require(_rejects(control, proof), string.concat("OOD PoW check missing at oracle ", vm.toString(r + 1)));
        }
    }

    function test_rejects_chain_of_the_other_soundness_mode() external {
        // permits the state of the other mode's chain in place of this proof's one
        address control = _deploy("../negative/chain_milestones/out/GkrWhirVerifier.sol/GkrWhirVerifier.json");
        require(_rejects(control, proof), "chain milestones check missing");
    }

    function test_rejects_other_number_of_compression_proofs() external {
        // expects one compression proof less than this proof's chain has
        address control = _deploy("../negative/compression_proofs/out/GkrWhirVerifier.sol/GkrWhirVerifier.json");
        require(_rejects(control, proof), "compression proof count check missing");
    }

    function test_recursion_layer_bound() external {
        // a bound one below the layers of this proof's chain, then a bound equal to them
        address control = _deploy("../negative/recursion_layers/out/GkrWhirVerifier.sol/GkrWhirVerifier.json");
        require(_rejects(control, proof), "recursion layer bound missing");
        control = _deploy("../negative/recursion_layers_at_bound/out/GkrWhirVerifier.sol/GkrWhirVerifier.json");
        _accepts(control, proof);
    }

    function test_refusing_registry_fails_verification() external {
        vm.etch(address(registry), type(RevertingRegistry).runtimeCode);
        require(_rejects(wrapVerifier, proof), "refused registry mark accepted");
    }

    function test_rejects_shifted_frontier_read() external {
        _accepts(wrapVerifier, proof);
        address control = _deploy("../negative/shifted_frontier_read/out/GkrWhirVerifier.sol/GkrWhirVerifier.json");
        require(_rejects(control, proof), "shifted frontier read accepted");
        require(registry.count() == 1, "shifted frontier read marked");
    }

    function test_rejects_selector_only_inputs() external {
        bytes4[4] memory selectors = [bytes4(0xb969ce40), bytes4(0x08b39c85), bytes4(0), bytes4(0x7b103999)];
        for (uint256 i; i < selectors.length; ++i) {
            require(_rejects(wrapVerifier, abi.encodePacked(selectors[i])), "selector-only input accepted");
        }
        require(_rejects(wrapVerifier, ""), "empty input accepted");
        bytes memory m = _copy(proof);
        m[0] = 0x7b;
        m[1] = 0x10;
        m[2] = 0x39;
        m[3] = 0x99;
        require(_rejects(wrapVerifier, m), "old registry selector followed by proof accepted");
    }

    function test_only_constructor_registry_receives_mark() external {
        AlternateRegistry selected = new AlternateRegistry();
        (address verifier,,) = _deployVerifier(VERIFIER_ARTIFACT, address(selected), setupAddress, programValues);
        bytes memory result = _accepts(verifier, proof);
        require(
            keccak256(result) == keccak256(_hex(string.concat(DATA, "verified_mark.hex"))),
            "statement with another registry implementation"
        );
        require(selected.reporter() == verifier, "wrong registry caller");
        require(
            keccak256(abi.encode(selected.publicInput(), selected.auxInput())) == keccak256(result),
            "wrong registry statement"
        );
        require(registry.count() == 0, "other address marked");
    }
}
