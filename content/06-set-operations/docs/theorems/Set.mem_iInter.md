Membership in an indexed intersection.

## Usage
```
Set.mem_iInter : x ∈ ⋂ i, A i ↔ ∀ i, x ∈ A i
```

## Notes
- To prove membership: rewrite, then `intro i`.
- To use `h`: rewrite `at h`, then `h i : x ∈ A i`.
