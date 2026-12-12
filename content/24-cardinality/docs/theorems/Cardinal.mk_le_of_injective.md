An injection `f : α → β` shows that `α` is no bigger than `β`.

## Usage
```
Cardinal.mk_le_of_injective (hf : Function.Injective f) : #α ≤ #β
apply Cardinal.mk_le_of_injective (f := g)   -- names the function
```
