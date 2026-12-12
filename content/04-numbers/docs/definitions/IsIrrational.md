`IsIrrational x` means `∀ q : ℚ, x ≠ q`: the real number `x` equals no rational number.

## Usage
```
unfold IsIrrational    -- goal becomes ∀ q : ℚ, x ≠ ↑q
intro q hq             -- hq : x = ↑q, goal False
hx q                   -- from hx : IsIrrational x, get x ≠ ↑q
```

## Notes
- `↑q` is the rational `q` viewed as a real number.
- Mathlib's own version is called `Irrational`.
