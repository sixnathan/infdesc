`l.prod`: the product of the entries of a list of numbers.

`[2, 3, 7].prod = 42`, and the empty product is `[].prod = 1`. A list is either empty, `[]`, or `a :: l` (first entry `a`, then the list `l`).

Key lemmas: `List.prod_nil : [].prod = 1`, `List.prod_cons : (a :: l).prod = a * l.prod`.
