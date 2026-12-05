Prove a statement about every natural number from a base case and an induction step.

**Usage.**

    induction n with
    | zero => ...          -- goal: the statement for 0
    | succ k ih => ...     -- ih : the statement for k; goal: the statement for k + 1

**Tips.**
* Hypotheses that mention `n` are folded into the statement automatically, so `ih` includes them
  as assumptions. If you want a stronger `ih`, keep variables general (do not `intro` them) before
  calling `induction`.
* In the `succ` case, the usual move is to rewrite the goal so that the statement for `k` appears,
  then use `ih`.

**Variants.**
* Starting from a base other than `0`: `induction n, hn using Nat.le_induction with` where
  `hn : a ≤ n`; cases `base` and `succ k hk ih`.
* Strong induction, where `ih` covers *all* smaller numbers:
  `induction n using Nat.strong_induction_on with | _ n ih => ...` with
  `ih : ∀ m < n, P m`.

**Example.**

    example (n : ℕ) : n < 2 ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ]
        omega
