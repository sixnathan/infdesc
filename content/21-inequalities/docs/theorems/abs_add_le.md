The triangle inequality.

## Usage
```
abs_add_le a b : |a + b| ≤ |a| + |b|
have tri := abs_add_le (a n - L) (b n - M)    -- then linarith
```

## Notes
- To bound `|x + y|`, first bring it into the form `|p + q|` with `have key : … := by ring` and `rw [key]`.
