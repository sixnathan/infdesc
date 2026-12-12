Turns a bijective function into an equivalence.

## Usage
```
Equiv.ofBijective f (hf : Function.Bijective f) : α ≃ β
```

## Example
```
exact Cardinal.mk_congr (Equiv.ofBijective f hf)   -- #α = #β
```
