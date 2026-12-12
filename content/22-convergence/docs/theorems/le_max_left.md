The maximum is at least its left argument.

## Usage
```
le_max_left a b : a ≤ max a b
```

## Example
```
h1 (max N₁ N₂) (le_max_left N₁ N₂)    -- h1 : ∀ n ≥ N₁, P n
```
