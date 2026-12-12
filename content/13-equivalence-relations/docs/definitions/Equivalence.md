`R` is an equivalence relation: reflexive, symmetric and transitive.

## Usage

```
constructor      -- to prove Equivalence R: three goals
hR.refl x        -- R x x
hR.symm h        -- R y x, from h : R x y
hR.trans h1 h2   -- R x z, from R x y and R y z
```

## Notes

- In the fields `symm` and `trans`, `x y z` are implicit: Lean fills them in.
