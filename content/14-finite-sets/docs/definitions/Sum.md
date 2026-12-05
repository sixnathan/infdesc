`α ⊕ β` is the disjoint union of the types `α` and `β` (type `⊕` as `\oplus`).

Its elements are `Sum.inl a` for `a : α` and `Sum.inr b` for `b : β`. The two copies are kept
apart, even if `α` and `β` are the same type: `ℕ ⊕ ℕ` contains two copies of each natural
number.

For finite types, `Fintype.card (α ⊕ β) = Fintype.card α + Fintype.card β`.
