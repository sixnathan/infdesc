Proves `p → q` by proving "not `q` implies not `p`".

Use it when the negation of the goal is easier to work with than the hypothesis.

## Example
```example
m n : ℕ
h : 10 < m + n
⊢ 5 < m ∨ 5 < n
---
contrapose! h
---
h : m ≤ 5 ∧ n ≤ 5
⊢ m + n ≤ 10
```
The goal and `h` have swapped places, both negated. `omega` finishes.

## Notes
- The `!` simplifies the negations. `contrapose h` leaves the `¬` in front.
- If the goal itself is an implication, write `contrapose!` with no name.
