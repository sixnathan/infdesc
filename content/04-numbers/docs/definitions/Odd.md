`Odd n` means `n = 2 * k + 1` for some `k`.

## Usage
```
use k                  -- prove Odd n, then show n = 2 * k + 1
obtain ⟨k, hk⟩ := h    -- from h : Odd n, get hk : n = 2 * k + 1
unfold Odd             -- show the ∃
```

## Notes
- Related: `Int.even_or_odd'`, and `Int.not_even_iff_odd : ¬Even n ↔ Odd n`.
