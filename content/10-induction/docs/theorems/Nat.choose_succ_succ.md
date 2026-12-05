`choose_succ_succ n k : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)`: Pascal's rule.

To control where it rewrites, give the arguments: `rw [choose_succ_succ a b]`.
