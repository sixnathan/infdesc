Closes any goal when two hypotheses plainly contradict each other.

Use it when a case is impossible.

## Example
```example
p q : Prop
hp : p
hnp : ¬p
⊢ q
---
contradiction
---
done
```

## Notes
- It also closes the goal if you have `h : False` or `h : a ≠ a`.
- It only looks at what is there. If the contradiction takes work, use `exfalso` and derive it.
