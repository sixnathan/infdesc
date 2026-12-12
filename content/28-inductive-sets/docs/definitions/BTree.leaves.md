`t.leaves` is the number of leaves of `t`.

```
def leaves : BTree → ℕ
  | leaf => 1
  | node l r => leaves l + leaves r
```

## Usage
```
rw [BTree.leaves]   -- unfolds one equation
```
