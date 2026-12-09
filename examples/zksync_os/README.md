# ZKsync OS Ethereum STF test fixture

- Use these sibling checkouts. [zksync-os](https://github.com/matter-labs/zksync-os/tree/c61c68b69efff70a49f2f2daae8d90ebeb3d5456), [airbender-platform](https://github.com/matter-labs/airbender-platform/tree/5987d11a44a283590add614cd373a7a448dc303f), and [zksync-airbender](https://github.com/matter-labs/zksync-airbender/tree/cfbdfc8470512b80ae27711e46081a6a883fc9cb)
- From the `zksync_os` guest directory, build with `./dump_bin.sh --type eth-stf-fusaka --reproducible`.
- Ethereum mainnet block `26079216` has hash `0x5dfdbfb9774d582ffc88078007b6663c5972637e029c1b29e1c77a1afe17408a`.
- Copy `tests/instances/eth_runner/26079216/{block,witness}.json` to a scratch directory. From the ZKsync OS repository root, run `cargo run --locked --no-default-features --profile bench-fast -p eth_runner --features rig/eth_stf,fusaka-bpo-2 -- ethproofs-simulation-timing --block-dir "$fixture_dir" --runs 1 --app eth_stf`. Encode the resulting `prover_input.bincode` words as concatenated eight-digit hexadecimal values.
