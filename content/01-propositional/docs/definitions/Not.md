`¬p` ("not p"): by definition, `p → False`.

Type `\not` or `\n` for ¬.

## Usage
```
intro hp          -- prove ¬p: assume p, then prove False
exact hnp hp      -- use hnp : ¬p with hp : p to get False
show p → False    -- unfold a goal ¬p
```

| p | ¬p |
|---|---|
| T | F |
| F | T |
