Additivity: disjoint probabilities add.

## Usage
```
prob_union_of_disjoint A B h : prob (A ∪ B) = prob A + prob B   -- h : Disjoint A B
prob_union_of_disjoint _ _ h   -- Lean infers A and B from h
```
