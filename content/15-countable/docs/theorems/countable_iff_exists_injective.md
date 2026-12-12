Countable means some injection labels the elements by natural numbers.

## Usage

```
countable_iff_exists_injective α : Countable α ↔ ∃ f : α → ℕ, Function.Injective f
rw [countable_iff_exists_injective]
use f   -- your injection α → ℕ
```
