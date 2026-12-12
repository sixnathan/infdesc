Proves an existential statement by providing a witness.

## Usage
```
use a       -- goal ∃ x, P x becomes P a
use a, b    -- several nested ∃
```

## Notes
- If `P a` is then obvious (a hypothesis, or true by `rfl`), `use` closes the goal.
- The witness may depend on variables introduced earlier. Choosing it is the creative part.
