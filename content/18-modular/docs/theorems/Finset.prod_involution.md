A product is `1` when its factors pair off, `x` with `g x hx`, so that each pair multiplies to `1`.

## Usage

```
Finset.prod_involution g h1 h2 h3 h4 : ∏ x ∈ s, f x = 1
h1 : ∀ x hx, f x * f (g x hx) = 1     -- pairs multiply to 1
h2 : ∀ x hx, f x ≠ 1 → g x hx ≠ x     -- only 1 may be its own partner
h3 : ∀ x hx, g x hx ∈ s               -- partners stay in s
h4 : ∀ x hx, g (g x hx) _ = x         -- the partner's partner is x
```
