Turns “for every `x` there is a `y` with …” into a function picking such a `y`: the axiom of choice.

## Usage
```
choose g hg using h       -- h : ∀ x, ∃ y, P x y
                          -- g : X → Y, hg : ∀ x, P x (g x)
choose g k hgk using h    -- ∃ y z, …: two functions
choose g hP hQ using h    -- ∃ y, P x y ∧ Q x y: two proofs
```

## Notes
- Several `∀`s in front give a function of several arguments.
- `g` is not computable in general. Proofs don't mind.
