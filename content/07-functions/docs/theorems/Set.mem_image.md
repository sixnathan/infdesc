`y` is in the image of `A` when some element of `A` is sent to `y`.

## Usage
```
rw [Set.mem_image]
exact ⟨x, hx, rfl⟩             -- prove it with a witness
obtain ⟨x, hx, hxy⟩ := h       -- use it
rintro ⟨x, hx, rfl⟩            -- use it, replacing y by f x
```
