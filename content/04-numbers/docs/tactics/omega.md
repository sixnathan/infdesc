Decides linear arithmetic over `ℕ` and `ℤ`, including `/` and `%` by constants.

## Usage

```
omega
```

## Examples

```
example (n : ℕ) (h : n % 4 = 3) : n % 2 = 1 := by omega
example (x y : ℤ) (h : 2 * x + 1 = 2 * y) : False := by omega
```

## Notes

- Understands `+`, `-` (including truncated subtraction on `ℕ`), multiplication by numerals,
  `/` and `%` by numerals, `∣` by numerals, `<`, `≤`, `=`, and ∧, ∨, ¬, → between them.
- Products of variables, like `x * y` or `x ^ 2`, are treated as unknown quantities.
- Does not work over `ℚ` or `ℝ`; use `linarith` there.
