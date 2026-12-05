`le_max_left a b : a ≤ max a b`.

Typical use: if `h1 : ∀ n ≥ N₁, P n` then `h1 (max N₁ N₂) (le_max_left N₁ N₂) : P (max N₁ N₂)`.
