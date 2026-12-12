`p ↔ q` (“p if and only if q”) means `(p → q) ∧ (q → p)`: `p` and `q` are *logically equivalent*.

## Usage
```
constructor               -- prove p ↔ q: goals p → q and q → p
h.mp                      -- from h : p ↔ q, get p → q
h.mpr                     -- and q → p
rw [h]                    -- replace p by q in the goal
obtain ⟨hpq, hqp⟩ := h    -- split h like an ∧
```
Type `\iff` for ↔.

## Notes
- `p ↔ q` is true exactly when `p` and `q` have the same truth value.
