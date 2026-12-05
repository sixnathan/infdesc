Proves an intermediate fact and adds it as a new hypothesis.

## Usage

```
have hq : q := hpq hp       -- prove it right away with a term
have hq : q                 -- or: prove q now as a new goal, then continue with hq available
```

## Example

```
example (p q r : Prop) (hp : p) (hpq : p → q) (hqr : q → r) : r := by
  have hq : q := hpq hp
  exact hqr hq
```

## Notes

`have` is the Lean version of "First we show that ...". It is especially helpful when the
same fact is needed more than once, or to make a long proof readable.
