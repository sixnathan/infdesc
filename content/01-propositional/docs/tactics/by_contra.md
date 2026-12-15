Proof by contradiction: assume the goal is false, then derive `False`.

Use it when the goal gives you nothing to work with but its negation does.

## Example
```example
p q : Prop
h : ¬p → q
hq : ¬q
⊢ p
---
by_contra hp
---
hp : ¬p
⊢ False
```
Here `exact hq (h hp)` finishes.

## Notes
- If the goal is already `¬p`, `intro hp` does the job.
