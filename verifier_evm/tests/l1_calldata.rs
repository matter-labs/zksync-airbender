//! `l1_wrap_calldata` reproduces the committed calldata of the canonical L1 bundle.
mod common;
use prover::definitions::SoundnessMode;

#[test]
fn l1_wrap_calldata_matches_committed_calldata() {
    for &mode in SoundnessMode::ALL {
        let (_, proof, operation_mode) = common::load(mode);
        let calldata = verifier_evm::l1_wrap_calldata(mode, &proof, &operation_mode);
        let committed = std::fs::read_to_string(common::data_path(mode, common::CALLDATA)).unwrap();
        assert_eq!(hex::encode(calldata), committed.trim(), "{mode:?}");
    }
}
