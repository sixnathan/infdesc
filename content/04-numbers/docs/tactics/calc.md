Proves a goal by a chain of equalities and inequalities, each with its own proof.

## Usage

```
calc a = b := by ring
  _ = c := by rw [h]
  _ ≤ d := by linarith
```

`_` stands for the right-hand side of the previous step. The chain proves that the first term
is related to the last (here `a ≤ d`).

## Example

```
example (a b : ℤ) (h : a - b = 3) : a ^ 2 - b ^ 2 = 3 * (a + b) := by
  calc a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    _ = 3 * (a + b) := by rw [h]
```

## Notes

Mixing `<` and `≤` gives `<`; any `=` steps keep the relation of the others. The steps after the
first must be indented consistently.
