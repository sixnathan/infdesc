`n.choose k` (or `Nat.choose n k`): the binomial coefficient $\binom{n}{k}$.

It counts the `k`-element subsets of an `n`-element set. Defined by Pascal's recursion:

    n.choose 0 = 1
    0.choose (k + 1) = 0
    (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)

Facts: `Nat.choose_zero_right`, `Nat.choose_one_right`, `Nat.choose_self`,
`Nat.choose_succ_succ`.
