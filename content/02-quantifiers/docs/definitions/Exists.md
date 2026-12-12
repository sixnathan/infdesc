`∃ x, P x` ("there exists x such that P x"): at least one `x` satisfies `P x`.

Type `\exists` or `\ex` for ∃.

## Usage
```
use a                  -- prove ∃ x, P x: give a witness a, then prove P a
exact ⟨a, ha⟩          -- or all at once
obtain ⟨x, hx⟩ := h    -- use h : ∃ x, P x
```

## Notes
- From `obtain` you learn nothing about `x` beyond `hx : P x`.
- The book's `∃! x, P x` means `∃ x, P x ∧ ∀ y, P y → y = x`. Start its proof with `refine ⟨a, ha, ?_⟩`.
