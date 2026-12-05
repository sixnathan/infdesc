Pascal's rule: `(n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)`.

Lean treats a numeral such as `2` as `1 + 1` when matching, so `rw [Nat.choose_succ_succ']` also
rewrites `(n + 1).choose 2`. To pick a particular occurrence, give the arguments:
`rw [Nat.choose_succ_succ' (n + 1) k]`.
