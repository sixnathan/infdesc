`Function.comp_apply : (g ∘ f) x = g (f x)`, evaluating a composite.

## Usage
```
rw [Function.comp_apply]
```

## Notes
- It holds by definition, so `dsimp`, `change` and `rfl` know it.
