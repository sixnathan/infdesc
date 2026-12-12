If `a` divides every term of a finite sum, it divides the sum.

## Usage

```
Finset.dvd_sum h : a ∣ ∑ i ∈ s, f i      -- h : ∀ i ∈ s, a ∣ f i
apply Finset.dvd_sum                     -- then intro i hi
```
