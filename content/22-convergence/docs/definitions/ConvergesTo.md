`ConvergesTo a L`: the sequence `a : ℕ → ℝ` tends to `L`.

## Usage
```
def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε
```
To prove it:
```
intro ε hε     -- let ε > 0
use N          -- choose N
intro n hn     -- let n ≥ N, then show |a n - L| < ε
```
To use `h : ConvergesTo a L`:
```
obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
```

## Notes
- `unfold ConvergesTo` shows the definition; `intro` sees through it anyway.
- If a term shows as `(fun n => …) n`, restate it with `have h : |… - L| < ε := hN n hn`.
