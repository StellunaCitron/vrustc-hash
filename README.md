# vrustc-hash

Partial Verus verification of `rustc-hash` 2.1.5. The reference source is in `upstream/`.

**What is proved**

For every `usize` seed, `FxHasher::with_seed(seed)` initializes the hash state to `seed`. The inherent `FxHasher::default()` initializes it to zero. Both contracts use the closed `FxHasher::state` specification.

**Trust and limits**

The proofs rely on Verus and `vstd` with no crate-local trusted code. They cover initialization only, not word updates, byte compression, finalization, or hasher builders.

**Reproduce**

```sh
cargo vk check-all
cargo vk test --no-default-features
rustfmt --edition 2021 --check src/lib.rs src/seeded_state.rs src/random_state.rs
```
