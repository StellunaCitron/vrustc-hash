# vrustc-hash verification rules

Read verikit's `docs/VERIFICATION_STANDARD.md` and `docs/coding-guidelines/`.
Keep `upstream/` unchanged as the baseline for rustc-hash 2.1.5.
Preserve executable behavior, public APIs and upstream tests. Never use `assume` or `admit`.
Justify each trust boundary in `[[tcb.allow]]` with file, kind, symbol and reason.
Run `cargo vk check-all` before delivery. A focused verification is not a full check.