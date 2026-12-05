Prove two functions are equal by comparing their values at an arbitrary input.

## Summary

If the goal is `f = g` for functions `f g : X → Y`, then `funext x` introduces `x : X` and changes
the goal to `f x = g x`. If `f` or `g` is written `fun x ↦ ...`, the input is plugged in.

## Example

    -- ⊢ (fun x : ℤ ↦ (x + 1) ^ 2) = fun x ↦ x ^ 2 + 2 * x + 1
    funext x
    -- ⊢ (x + 1) ^ 2 = x ^ 2 + 2 * x + 1

## Variants

`funext x y` handles functions of two arguments. `ext x` also works on function equalities.
