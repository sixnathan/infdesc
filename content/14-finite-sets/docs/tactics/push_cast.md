Pushes casts inwards: `↑(a + b)` becomes `↑a + ↑b`, `↑(a * b)` becomes `↑a * ↑b`, and so on.

## Usage

- `push_cast` works on the goal; `push_cast at h` on a hypothesis.

## Example

    ⊢ ((s.card + 1 : ℕ) : ℤ) - 1 = (s.card : ℤ)

After `push_cast` the goal reads `↑s.card + 1 - 1 = ↑s.card`, which `ring` closes.

## Details

This is the opposite direction to `norm_cast`. Use it when you want to work in the bigger number
system (say `ℤ`) with `ring` or `linarith`. Be careful with subtraction: a natural-number
difference `↑(a - b)` is only pushed inwards when Lean knows `b ≤ a`.
