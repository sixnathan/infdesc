Restates the goal in another form that means the same thing by definition.

Use it to see what the goal really says.

## Example
```example
p : Prop
h : p → False
⊢ ¬p
---
show p → False
---
⊢ p → False
```

## Notes
- The new form must be equal *by definition*. If a theorem is needed, use `rw`.
- With several goals, `show` picks the one that matches.
