Proves a statement by running a checking procedure, when one exists and the statement is true.

## Usage
```
decide
```

## Example
```
example : (7 : ℕ) ∣ 91 ∧ 2 ^ 5 = 32 := by decide
```

## Notes
- Works for specific, small naturals and integers, and finite checks joined by ∧, ∨, ¬, →.
- Fails with variables, with real numbers, and on large computations. Try `norm_num` there.
