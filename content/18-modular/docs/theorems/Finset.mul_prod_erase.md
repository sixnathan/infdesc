Takes one factor out of a product.

## Usage

```
Finset.mul_prod_erase s f h : f a * ∏ x ∈ s.erase a, f x = ∏ x ∈ s, f x     -- h : a ∈ s
```
