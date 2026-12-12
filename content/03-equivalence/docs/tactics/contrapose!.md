Proof by contraposition: swaps a hypothesis and the goal, negating both and pushing the negations inside.

## Usage
```
contrapose! h     -- h : p, goal q  becomes  h : ¬q, goal ¬p
```

## Notes
- Negations are pushed inwards as by `push Not`. Plain `contrapose h` skips that step.
- The contrapositive `¬q → ¬p` is equivalent to `p → q`. The converse `q → p` is not.
