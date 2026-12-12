`t.height` is the length of a longest path from the root of `t` down to a leaf.

```
def height : BTree → ℕ
  | leaf => 0
  | node l r => max (height l) (height r) + 1
```

## Usage
```
rw [BTree.height]   -- unfolds one equation
```

## Notes
- `omega` understands the `max` this leaves behind.
