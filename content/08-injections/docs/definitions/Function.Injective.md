`Function.Injective f`: `f` is injective (one-to-one). Equal outputs come from equal inputs.

## Usage
```
intro a b h      -- to prove it: h : f a = f b, then show a = b
hf h             -- with h : f a = f b, a proof of a = b
apply hf         -- turns a goal a = b into f a = f b
```

## Notes
- By definition it means `∀ a b, f a = f b → a = b`.
