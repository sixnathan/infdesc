Closes the goal with `h` when the two agree once casts are normalised.

## Usage

```
exact_mod_cast h
```

## Example

```
h : s.card + 1 < t.card
⊢ (s.card : ℤ) + 1 < (t.card : ℤ)
```

`exact_mod_cast h` closes this goal.

## Notes

- A type mismatch means the two statements differ by more than casts.
