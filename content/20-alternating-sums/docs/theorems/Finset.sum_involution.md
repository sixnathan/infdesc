The involution principle: a sum vanishes when a map `g` pairs off its terms so that they cancel.

## Usage
```
apply Finset.sum_involution (fun x _ => g x)
```
leaves four goals, in this order:
1. `f x + f (g x) = 0`
2. `f x ≠ 0 → g x = x → False`
3. `g x ∈ s`
4. `g (g x) = x`

## Notes
- Each goal starts with `∀ x (hx : x ∈ s)`, so begin with `intro x hx`.
