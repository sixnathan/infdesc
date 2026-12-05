Turn "for every `x` there is a `y` with ..." into a function picking such a `y` for each `x` (the axiom of choice).

## Summary

If `h : ∀ x, ∃ y, P x y`, then `choose g hg using h` introduces a function `g` and a proof
`hg : ∀ x, P x (g x)`.

## Example

    -- hf : ∀ y, ∃ x, f x = y          (f is surjective)
    choose g hg using hf
    -- g : Y → X
    -- hg : ∀ y, f (g y) = y

## Variants

- Several existentials at once: from `h : ∀ x, ∃ y z, P x y z`, `choose g k hgk using h` gives two
  functions.
- Conjunctions: from `h : ∀ x, ∃ y, P x y ∧ Q x y`, `choose g hP hQ using h` splits the proof.
- `choose` also works with several `∀`s in front: `∀ a b, ∃ c, ...` gives a function of two
  arguments.

## Details

Building `g` uses the axiom of choice, so `g` is not computable in general. That doesn't matter
for proofs.
