`Finset α` is the type of finite sets of elements of `α`.

Write a finite set by listing its elements: `({1, 2, 3} : Finset ℕ)`. Order and repetition do
not matter: `{1, 2} = {2, 1, 1}`.

`Finset.range n` is the finite set `{0, 1, …, n - 1}`.

Finite sets have the usual operations `∪`, `∩`, `\` and the relation `⊆`, and every finite
set has a size, `s.card`.
