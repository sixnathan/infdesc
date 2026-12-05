`condProb A B` is the conditional probability of `A` given `B`: `prob (A ∩ B) / prob B`.

When `prob B = 0` it is `0`, because Lean defines `x / 0 = 0`. Use `unfold condProb` to see the
definition.
