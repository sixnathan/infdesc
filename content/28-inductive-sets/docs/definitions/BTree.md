The inductive type of binary trees: every tree is `leaf` or `node l r`.

```
inductive BTree where
  | leaf : BTree
  | node : BTree → BTree → BTree
```

## Usage
```
induction t with
| leaf => ...
| node l r ihl ihr => ...
```

## Notes
- Defined in this game, not in Mathlib.
