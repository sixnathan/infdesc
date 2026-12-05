`le_max_right a b : b ≤ max a b`.

Typical use: if `h2 : ∀ n ≥ N₂, Q n` then `h2 (max N₁ N₂) (le_max_right N₁ N₂) : Q (max N₁ N₂)`.
