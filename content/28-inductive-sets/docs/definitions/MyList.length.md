`xs.length` is the number of entries of `xs`.

```
def length : MyList α → ℕ
  | nil => 0
  | cons _ xs => length xs + 1
```

## Usage
```
rw [MyList.length]   -- unfolds one equation
```
