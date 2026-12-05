Proves an existential statement by providing a witness.

## Usage

```
use a
```

On a goal `∃ x, P x`, changes the goal to `P a`. If `P a` is then obvious (it is a hypothesis,
or holds by `rfl`), `use` closes the goal immediately.

For several nested existentials you can give several witnesses: `use a, b`.

## Example

```
example : ∀ n : Nat, ∃ m : Nat, n < m := by
  intro n
  use n + 1
  exact Nat.lt_add_one n
```

## Notes

Choosing the witness is the creative part of the proof; it may depend on variables you
introduced earlier.
