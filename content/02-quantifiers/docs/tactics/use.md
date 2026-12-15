Proves "there exists" by giving the element.

## Example
To show that some real is bigger than `x`, offer `x + 1`.
```example
x : ℝ
⊢ ∃ y, y > x
---
use x + 1
---
⊢ x + 1 > x
```
Now prove that it works, here with `linarith`.

## Other forms
```
-- for ∃ x, ∃ y, …
use 2, 3
```

## Notes
- Work out the right element on paper first; Lean won't find it for you.
- If what remains is obvious, `use` closes it as well.
