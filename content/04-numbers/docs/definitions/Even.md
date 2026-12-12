`Even n` means `n = r + r` for some `r`: the book's `n = 2k`, written as a sum.

## Usage
```
use r                  -- prove Even n, then show n = r + r
obtain ⟨r, hr⟩ := h    -- from h : Even n, get hr : n = r + r
```

## Notes
- For integers, `Even n` is equivalent to `2 ∣ n`.
