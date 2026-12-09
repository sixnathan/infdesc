`Nat.totient n`, written `φ n` (after `open scoped Nat`): Euler's totient, the number of `k` with `0 ≤ k < n` that are coprime to `n`.

`Nat.totient_eq_card_coprime n : φ n = {a ∈ Finset.range n | n.Coprime a}.card`.

Examples: `φ 1 = 1`, `φ 6 = 2`, `φ p = p - 1` for a prime `p`. The book counts `1, …, n`
instead of `0, …, n - 1`; the answer is the same.
