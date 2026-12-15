Proves two functions equal by showing that they agree at every input.

## Example
```example
f g : ℕ → ℕ
h : ∀ (x : ℕ), f x = g x
⊢ f = g
---
funext x
---
x : ℕ
⊢ f x = g x
```
Now `exact h x` finishes.

## Other forms
```
-- functions of two arguments
funext x y
```
