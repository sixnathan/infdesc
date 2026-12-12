`Set.mem_image f A y : y ∈ f '' A ↔ ∃ x ∈ A, f x = y`, membership in an image.

## Usage
```
rw [Set.mem_image]
exact ⟨x, hx, rfl⟩             -- prove it with a witness
obtain ⟨x, hx, hxy⟩ := h       -- use it
rintro ⟨x, hx, rfl⟩            -- use it, replacing y by f x
```
