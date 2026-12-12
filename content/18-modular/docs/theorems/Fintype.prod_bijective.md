Reindexes a product over a whole finite type along a bijection: the same factors in a different order.

## Usage

```
Fintype.prod_bijective e he f g h : ∏ x, f x = ∏ x, g x
    -- he : Function.Bijective e,  h : ∀ x, f x = g (e x)
```
