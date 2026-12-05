Proof by contraposition: swaps a hypothesis with the goal, negating both and pushing the negations inside.

## Usage

```
contrapose! h
```

If `h : p` and the goal is `q`, afterwards `h : ¬q` (simplified) and the goal is `¬p`
(simplified). Negations are pushed inwards as by `push Not`.

## Example

```
example (p q : Prop) (h : ¬q → ¬p) : p → q := by
  intro hp
  contrapose! hp
  exact h hp
```

## Notes

The contrapositive `¬q → ¬p` is equivalent to `p → q`; the converse `q → p` is not.
Plain `contrapose h` does the same swap without pushing the negations.
