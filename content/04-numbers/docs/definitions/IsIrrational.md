`IsIrrational x`: the real number `x` is not equal to any rational number.

Defined in this game as

```
def IsIrrational (x : ℝ) : Prop := ∀ q : ℚ, x ≠ q
```

where `(q : ℝ)`, displayed `↑q`, is the rational `q` viewed as a real number.

- **To prove** `IsIrrational x`: `unfold IsIrrational`, then `intro q hq` with `hq : x = ↑q`,
  and derive `False`.
- **To use** `hx : IsIrrational x`: `hx q : x ≠ ↑q` for any rational `q`.

(Mathlib's own version is called `Irrational`.)
