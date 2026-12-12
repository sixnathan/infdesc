The set of equivalence classes of a setoid `s : Setoid X`.

## Usage

```
⟦a⟧                                -- the class of a (Quotient.mk s a)
Quotient.sound : a ≈ b → ⟦a⟧ = ⟦b⟧
Quotient.exact : ⟦a⟧ = ⟦b⟧ → a ≈ b
Quotient.exists_rep q : ∃ a, ⟦a⟧ = q
```

Type `\[[` `\]]` for ⟦ ⟧.

## Notes

- A `Setoid X` is an equivalence relation on `X`, written `a ≈ b`.
