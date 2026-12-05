`exact_mod_cast h` closes the goal with `h` when they agree once casts are normalised.

## Example

    h : s.card + 1 < t.card
    ⊢ (s.card : ℤ) + 1 < (t.card : ℤ)

`exact_mod_cast h` closes this goal.

## Details

It normalises casts in both `h` and the goal, in the same way `norm_cast` does, then works like
`exact`. If you get a type mismatch, the two statements differ by more than casts: check that the
inequality or equation really is the same.
