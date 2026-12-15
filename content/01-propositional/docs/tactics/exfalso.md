Replaces the goal by `False`, since anything follows from a contradiction.

Use it when your hypotheses contradict each other and the goal no longer matters.

## Example
```example
p q : Prop
hp : p
hnp : ¬p
⊢ q
---
exfalso
---
⊢ False
```
Now `exact hnp hp` finishes, because `¬p` means `p → False`.

## Notes
- The old goal is gone, so be sure that the hypotheses really clash.
