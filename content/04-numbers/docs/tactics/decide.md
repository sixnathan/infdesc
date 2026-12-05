Proves a statement by running a checking procedure, when one exists and the statement is true.

## Usage

```
decide
```

## Examples

```
example : ¬ (3 : ℕ) ∣ 100 := by decide
example : (7 : ℕ) ∣ 91 ∧ 2 ^ 5 = 32 := by decide
```

## Limits

Works for specific, small natural numbers and integers, booleans, and finite checks combined
with ∧, ∨, ¬, →. It fails with variables, with real numbers, and when the computation is too
large. Try `norm_num` instead.
