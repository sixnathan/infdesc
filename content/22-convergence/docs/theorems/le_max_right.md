The maximum is at least its right argument.

## Usage
```
le_max_right a b : b ≤ max a b
```

## Example
```
h2 (max N₁ N₂) (le_max_right N₁ N₂)    -- h2 : ∀ n ≥ N₂, Q n
```
