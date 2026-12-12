The binomial coefficient $\binom{n}{k}$: the number of `k`-element subsets of an `n`-element set.

## Usage
```
n.choose 0 = 1
0.choose (k + 1) = 0
(n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)
```
Also written `Nat.choose n k`.

## Notes
- Facts: `choose_zero_right`, `choose_one_right`, `choose_self`, `choose_succ_succ`.
