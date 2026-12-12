`A ⊆ B`: `A` is a *subset* of `B`, every element of `A` is an element of `B`.

## Usage
```
intro x hx   -- prove A ⊆ B: then show x ∈ B
h hx         -- use h : A ⊆ B on hx : x ∈ A, giving x ∈ B
```
Type `\sub` for ⊆.

## Notes
- By definition `A ⊆ B` means `∀ x, x ∈ A → x ∈ B`.
- Strict subset `A ⊂ B` (`\ssub`) means `A ⊆ B` and `¬ B ⊆ A`.
