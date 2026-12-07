use prover::merkle_trees::keccak256_hash_leafs::KECCAK256_MERKLE_DIGEST_BYTES as DIGEST_BYTES;
use sha3::{Digest, Keccak256};

use super::SetupDataContract;
use crate::encoding::digest_wire;

const MAX_RUNTIME_BYTES: usize = 24_576;
const MAX_INITCODE_BYTES: usize = 49_152;
const STOP_PREFIX: [u8; 1] = [0];
pub(super) const FRONTIER_CODE_OFFSET: usize = STOP_PREFIX.len();

const SIZE_ERROR: &str = "setup data contract exceeds Osaka runtime size limit";

pub(super) struct SetupDataLayout {
    pub cap_offset: usize,
    pub table_offset: usize,
}

impl SetupDataLayout {
    fn new(total_nodes: usize, cap_bytes: usize, table_bytes: usize) -> Self {
        assert!(total_nodes.is_power_of_two(), "invalid setup frontier size");
        let cap_offset = total_nodes
            .checked_mul(DIGEST_BYTES)
            .and_then(|bytes| bytes.checked_add(FRONTIER_CODE_OFFSET))
            .expect(SIZE_ERROR);
        let table_offset = cap_offset.checked_add(cap_bytes).expect(SIZE_ERROR);
        let runtime_bytes = table_offset.checked_add(table_bytes).expect(SIZE_ERROR);
        assert!(runtime_bytes <= MAX_RUNTIME_BYTES, "{SIZE_ERROR}");
        Self {
            cap_offset,
            table_offset,
        }
    }
}

pub(super) fn build_setup_data(
    frontier: &[[u32; 8]],
    cap_image: &[u8],
    table: &[u8],
) -> (SetupDataLayout, SetupDataContract) {
    let layout = SetupDataLayout::new(frontier.len(), cap_image.len(), table.len());
    let mut runtime = Vec::with_capacity(layout.table_offset + table.len());
    runtime.extend_from_slice(&STOP_PREFIX);
    runtime.extend(frontier.iter().flat_map(digest_wire));
    runtime.extend_from_slice(cap_image);
    runtime.extend_from_slice(table);
    let length = u16::try_from(runtime.len()).unwrap().to_be_bytes();
    let initcode = [
        &[0x61][..],
        &length,
        &[0x60, 0x0c, 0x5f, 0x39, 0x61],
        &length,
        &[0x5f, 0xf3],
        &runtime,
    ]
    .concat();
    assert!(initcode.len() <= MAX_INITCODE_BYTES);
    let contract = SetupDataContract {
        runtime_hash: Keccak256::digest(runtime).into(),
        initcode,
    };
    (layout, contract)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn setup_data_fits_frontier_and_fixed_sections() {
        let cap = [0x44; 1024];
        let table = [0x55; 3353];
        let frontier: Vec<_> = (1..=512).map(|i| [i, 0, 0, 0, 0, 0, 0, 0]).collect();
        let (layout, contract) = build_setup_data(&frontier, &cap, &table);
        let runtime = contract.runtime();
        assert_eq!(runtime[0], 0);
        assert_eq!(layout.cap_offset, 1 + frontier.len() * DIGEST_BYTES);
        assert_eq!(layout.table_offset, layout.cap_offset + cap.len());
        for (i, node) in frontier.iter().enumerate() {
            let offset = 1 + i * DIGEST_BYTES;
            assert_eq!(&runtime[offset..offset + DIGEST_BYTES], digest_wire(node));
        }
        assert_eq!(&runtime[layout.cap_offset..layout.table_offset], &cap);
        assert_eq!(&runtime[layout.table_offset..], &table);
    }

    #[test]
    fn setup_data_accepts_exact_limit() {
        let frontier = [[0; 8]; 512];
        let cap = [0x44; 1024];
        let table = [0x55; MAX_RUNTIME_BYTES - 1 - 512 * DIGEST_BYTES - 1024];
        let (_, contract) = build_setup_data(&frontier, &cap, &table);
        assert_eq!(contract.runtime().len(), MAX_RUNTIME_BYTES);
    }

    #[test]
    #[should_panic(expected = "setup data contract exceeds Osaka runtime size limit")]
    fn setup_data_rejects_one_byte_over_limit() {
        let cap = [0x44; 1024];
        let table = [0x55; MAX_RUNTIME_BYTES - 512 * DIGEST_BYTES - 1024];
        build_setup_data(&[[0; 8]; 512], &cap, &table);
    }

    #[test]
    #[should_panic(expected = "setup data contract exceeds Osaka runtime size limit")]
    fn setup_data_rejects_oversized_frontier() {
        build_setup_data(&[[0; 8]; 1024], &[], &[]);
    }

    #[test]
    fn setup_data_known_vector() {
        let (_, contract) = build_setup_data(&[[0; 8]], &[], &[]);
        let mut initcode = hex::decode("61001a600c5f3961001a5ff3").unwrap();
        initcode.extend([0; 26]);
        assert_eq!(contract.initcode, initcode);
        assert_eq!(
            hex::encode(contract.runtime_hash),
            "a533db48442c1c18882149f8a3b768b48288edf57aecf5122aa8b9170d52dcb2"
        );
    }

    #[test]
    fn setup_data_rejects_invalid_inputs() {
        assert!(std::panic::catch_unwind(|| SetupDataLayout::new(0, 0, 0)).is_err());
        assert!(std::panic::catch_unwind(|| SetupDataLayout::new(3, 0, 0)).is_err());
        assert!(std::panic::catch_unwind(|| SetupDataLayout::new(1, usize::MAX, 1)).is_err());
        assert!(std::panic::catch_unwind(|| {
            SetupDataLayout::new(1, MAX_RUNTIME_BYTES - DIGEST_BYTES, 0)
        })
        .is_err());
    }
}
