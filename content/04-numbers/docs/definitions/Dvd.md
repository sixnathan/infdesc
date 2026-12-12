`a ∣ b` (“a divides b”) means `b = a * k` for some `k`.

## Usage
```
use k                  -- prove a ∣ b, then show b = a * k
obtain ⟨k, hk⟩ := h    -- from h : a ∣ b, get hk : b = a * k
decide                 -- specific numbers (or norm_num)
```
Type `\|` or `\mid` for ∣.

## Notes
- `∣` is not the ordinary vertical bar `|`.
