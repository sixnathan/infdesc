`Set.mem_image f A y : y ∈ f '' A ↔ ∃ x ∈ A, f x = y`, membership in an image.

To prove `y ∈ f '' A`: give the witness, e.g. `exact ⟨x, hx, rfl⟩` or `use x`. To use it:
`obtain ⟨x, hx, hxy⟩ := h`, or `rintro ⟨x, hx, rfl⟩` to substitute `y := f x`.
