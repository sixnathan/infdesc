`Finset.dvd_sum h : a ∣ ∑ i ∈ s, f i` for `h : ∀ i ∈ s, a ∣ f i`.

If `a` divides every term of a finite sum, it divides the sum. Typical use: `apply Finset.dvd_sum`,
then `intro i hi`.
