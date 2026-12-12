`f '' A`, the image of `A` under `f`: the outputs `f x` with `x ∈ A`.

## Usage
```
rw [Set.mem_image]     -- y ∈ f '' A ↔ ∃ x ∈ A, f x = y
exact ⟨x, hx, rfl⟩     -- proves f x ∈ f '' A
rintro ⟨x, hx, rfl⟩    -- uses an element of f '' A
```
Type `''` as two single quotes.

## Notes
- The book writes `f[A]`. If `A : Set X`, then `f '' A : Set Y`.
