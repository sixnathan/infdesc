Removes casts such as `(n : ℤ)` from the goal, turning it into the equivalent statement about natural numbers.

## Usage

- `norm_cast` works on the goal.
- `norm_cast at h` works on the hypothesis `h`.

## Example

With `h : a ≤ b` for `a b : ℕ`, the goal `(a : ℤ) ≤ (b : ℤ)` becomes `a ≤ b` after `norm_cast`,
and `exact h` finishes.

## Details

Lean shows a cast as `↑a`. `norm_cast` moves casts outwards (`↑a + ↑b` becomes `↑(a + b)`) and
then cancels them on both sides of `=`, `≤`, `<` when that is valid. It knows about numerals, so
`(2 : ℤ)` counts as the cast of `2 : ℕ`.
