`t.nodes` is the number of internal nodes of `t`; leaves don't count.

```
def nodes : BTree → ℕ
  | leaf => 0
  | node l r => nodes l + nodes r + 1
```

## Usage
```
rw [BTree.nodes]   -- unfolds one equation
```
