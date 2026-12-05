`Function.Injective f`: `f` is injective (one-to-one), i.e. equal outputs come from equal inputs.

By definition `Function.Injective f` means `∀ a b, f a = f b → a = b`.

- To prove it: `intro a b h` and show `a = b`.
- To use `hf : Function.Injective f`: from `h : f a = f b`, `hf h : a = b`; or `apply hf` to turn
  a goal `a = b` into `f a = f b`.
