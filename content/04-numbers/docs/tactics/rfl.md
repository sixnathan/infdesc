Proves `a = b` when both sides are the same thing, perhaps after computing.

It is short for "reflexivity".

## Example
```example
⊢ 2 + 2 = 4
---
rfl
---
done
```

## Notes
- It also proves `p ↔ p` and `a ≤ a`.
- It can't prove `x + y = y + x`, which needs a law of algebra. Use `ring`.
