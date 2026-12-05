Strong induction on the natural numbers.

    induction n using Nat.strong_induction_on with
    | _ n ih => ...      -- ih : ∀ m < n, P m ; goal: P n

To use the hypothesis at a smaller number `m`, write `ih m hm` with `hm : m < n`, for example
`ih (n - 2) (by omega)`. There is no separate base case; small values of `n` are usually
handled by splitting into cases (`by_cases`, `rcases n with _ | _ | m`, `interval_cases`).
