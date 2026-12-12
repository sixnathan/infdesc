Changes a sum term by term.

## Usage
```
Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g
apply Finset.sum_congr rfl
intro x hx               -- now prove f x = g x, knowing hx : x ∈ s
```
