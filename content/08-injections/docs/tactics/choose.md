Turns "for every `x` there is a `y`" into a function that gives such a `y`.

This is the axiom of choice. Use it when you need all the `y`s at once.

## Example
```example
h : ∀ (x : ℕ), ∃ y, x < y
⊢ ∃ g : ℕ → ℕ, ∀ x, x < g x
---
choose g hg using h
---
g : ℕ → ℕ
hg : ∀ (x : ℕ), x < g x
⊢ ∃ g, ∀ (x : ℕ), x < g x
```
Name the function first, then the fact about it.

## Notes
- If the `y` has two properties (`P ∧ Q`), give two names: `choose g hP hQ using h`.
