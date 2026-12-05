`A.Nonempty`, the set `A` is inhabited: it has at least one element.

By definition `A.Nonempty` means `∃ x, x ∈ A`.

- To prove it: `use a`, then show `a ∈ A`.
- To use it: `obtain ⟨x, hx⟩ := h`.

The book calls such sets *inhabited*. It is equivalent to `A ≠ ∅`, but the definitions differ.
