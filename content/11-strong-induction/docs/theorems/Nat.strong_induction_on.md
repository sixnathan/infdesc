Strong induction on the natural numbers.

## Usage
```
induction n using Nat.strong_induction_on with
| _ n ih => ...      -- ih : ∀ m < n, P m ; goal: P n
```
Use `ih` at a smaller `m` as `ih m hm`, for example `ih (n - 2) (by omega)`.

## Notes
- There is no separate base case.
- Handle small `n` by splitting: `by_cases`, `rcases n with _ | _ | m` or `interval_cases`.
