`xs.reverse` lists the entries of `xs` in the opposite order.

```
def reverse : MyList α → MyList α
  | nil => nil
  | cons x xs => append (reverse xs) (cons x nil)
```

## Usage
```
rw [MyList.reverse]   -- unfolds one equation
```
