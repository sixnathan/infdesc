Proves anything that follows by pure logic, as a truth table would.

Use it when the goal only needs ∧, ∨, →, ¬ and ↔.

## Example
```example
p q : Prop
h : ¬(p ∨ q)
⊢ ¬q ∧ ¬p
---
tauto
---
done
```

## Notes
- It closes the goal or fails; it never leaves part of the work.
- It knows nothing about numbers and little about ∀ and ∃.
- Some levels turn it off so that you practise the steps.
