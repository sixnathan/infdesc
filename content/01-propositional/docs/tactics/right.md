Proves a disjunction `p ∨ q` by proving its right side `q`.

## Usage

```
right
```

Changes the goal `p ∨ q` into `q`.

## Example

```
example (p q : Prop) (hq : q) : p ∨ q := by
  right
  exact hq
```

See also `left`.
