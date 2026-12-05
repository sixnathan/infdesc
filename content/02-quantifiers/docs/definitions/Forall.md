`∀ x, P x` ("for all x, P x"): `P x` holds for every `x`.

Type `∀` as `\forall` or `\all`. A type can be given: `∀ n : ℕ, P n`. Several variables:
`∀ x y, R x y`.

- **To prove** `∀ x, P x`: let `x` be arbitrary with `intro x`, then prove `P x`.
- **To use** `h : ∀ x, P x`: for a particular `a`, `h a : P a`. Or `specialize h a`.

An implication `p → q` is a special case: proofs of both are functions, and both are proved
with `intro` and used by application.
