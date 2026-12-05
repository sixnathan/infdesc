`MyList α` is the inductive type of lists with entries in `α`: `nil` (the empty list) or
`cons x xs` (the entry `x` in front of the list `xs`).

    inductive MyList (α : Type) where
      | nil : MyList α
      | cons : α → MyList α → MyList α

A copy of Lean's `List`, defined in this game so that no facts about it come for free. Induct with
`induction xs with | nil => ... | cons x xs ih => ...`.
