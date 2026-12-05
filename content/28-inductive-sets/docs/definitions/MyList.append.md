`xs.append ys` is `xs` followed by `ys`.

    def append : MyList α → MyList α → MyList α
      | nil, ys => ys
      | cons x xs, ys => cons x (append xs ys)

It recurses on the first list, so proofs about `append` usually induct on that one.
