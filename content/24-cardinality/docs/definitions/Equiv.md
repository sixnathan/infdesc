`α ≃ β` (type `\equiv`) is the type of equivalences: bijections from `α` to `β`, packaged with their inverses.

An `e : α ≃ β` consists of `e : α → β`, `e.symm : β → α`, and proofs that they are inverse to
each other.

## Building equivalences

- `Equiv.ofBijective f hf` from a bijective function `f`;
- `e.symm : β ≃ α` and `e.trans e' : α ≃ γ`;
- named equivalences in Mathlib, such as `Equiv.sumComm α β : α ⊕ β ≃ β ⊕ α`.
