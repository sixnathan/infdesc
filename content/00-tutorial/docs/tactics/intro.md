Assumes the hypothesis of an implication, or names the variable of a "for all".

## Usage
```
intro hp       -- ⊢ P → Q  becomes  hp : P ⊢ Q
intro x        -- ⊢ ∀ x, P x  becomes  ⊢ P x, for an arbitrary x
intro a b c    -- several at once
```
