Multiplying by a unit permutes the units, so it does not change their product.

## Usage

```
prod_units_mul_left n u : ∏ x : (ZMod n)ˣ, u * x = ∏ x : (ZMod n)ˣ, x
    -- needs [NeZero n]
```
