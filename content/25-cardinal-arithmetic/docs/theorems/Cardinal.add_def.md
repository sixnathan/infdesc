`Cardinal.add_def α β : #α + #β = #(α ⊕ β)`. Cardinal addition is the size of a disjoint union.

Use it forwards to unfold a sum, or backwards (`rw [← Cardinal.add_def]`) to turn `#(α ⊕ β)`
into a sum.
