`ConvergesTo a L`: the sequence `a : ℕ → ℝ` converges to the limit `L`.

    def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

In words: for every tolerance `ε > 0` there is an index `N` from which on every term `a n` lies
within `ε` of `L`.

**Proving `ConvergesTo a L`:**

    intro ε hε        -- let ε > 0
    use N             -- choose N (often obtained from a hypothesis or `exists_nat_gt`)
    intro n hn        -- let n ≥ N
    ...               -- show |a n - L| < ε

**Using `h : ConvergesTo a L`:** apply it to a tolerance and its positivity proof:
`obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)`; then `hN n hn : |a n - L| < ε / 2` for `hn : n ≥ N`.

`unfold ConvergesTo` displays the definition; `intro` and application also see through it
directly. Lean shows a sequence given as `fun n => ...` applied to `n` unreduced; restate a
hypothesis with an explicit type (`have h : |... - L| < ε := hN n hn`) to get a cleaner form.
