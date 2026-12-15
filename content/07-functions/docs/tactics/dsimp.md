Tidies up the goal: puts arguments into functions and unfolds `∘` and `id`.

Use it when you see something like `(fun n ↦ n + 1) x`.

## Example
```example
x y : ℕ
⊢ (fun n ↦ n + 1) x = y
---
dsimp
---
⊢ x + 1 = y
```

## Other forms
```
-- in the hypothesis h
dsimp at h
-- unfold foo and nothing else
dsimp only [foo]
```

## Notes
- "dsimp made no progress" means there was nothing to tidy.
- It does no algebra. Use `simp` or `ring` for that.
