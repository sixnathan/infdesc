Disjointness, one element at a time.

## Usage
```
Finset.disjoint_left : Disjoint s t ↔ ∀ a, a ∈ s → a ∉ t
rw [Finset.disjoint_left]
intro x hxs hxt   -- then derive False
```
