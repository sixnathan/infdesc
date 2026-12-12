The negation of `≤` is the reverse `<`.

## Usage
```
not_le : ¬ a ≤ b ↔ b < a
not_le.mp hlt : b < a    -- after by_contra hlt on a goal a ≤ b
```
