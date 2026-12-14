## The idea

Combinatorics begins with the question *how many?* How many passwords of a given shape, how many
handshakes at a party, how many ways to pick a committee. Listing the possibilities one by one is
hopeless beyond tiny cases, so we need principles that turn a counting problem into arithmetic.
This section (Book, Section 8.1) develops a small toolkit: the sum and product principles, subsets
and binomial coefficients, the pigeonhole principle, and double counting. Almost every counting
argument you will meet is a combination of these.

Throughout, $|X|$ is the size of a finite set $X$, and $[n] = \{1, 2, \ldots, n\}$. A set has
size $n$ exactly when there is a bijection between it and $[n]$; most principles below come from
building a bijection between the set we want to count and one we already understand.

## The sum and product principles

**Theorem (sum principle).** If $A$ and $B$ are finite and disjoint, then $|A \cup B| = |A| + |B|$.
More generally, if $A_1, \ldots, A_k$ are pairwise disjoint, the size of their union is the sum of
their sizes.

**Proof.** Line up the elements of $A$ as $1, \ldots, |A|$ and those of $B$ as
$|A| + 1, \ldots, |A| + |B|$. Because no element is in both sets, this numbers each element of
$A \cup B$ exactly once. The general version follows by induction on $k$.

Two useful consequences. If every element of $X$ either has a property or doesn't, $X$ splits
into two disjoint pieces whose sizes add to $|X|$. And if $A \subseteq B$, then $B$ is the disjoint
union of $A$ and $B \setminus A$, so $|B \setminus A| = |B| - |A|$: sometimes it is easier to
count what you *don't* want and subtract.

**Theorem (product principle).** If $A$ and $B$ are finite, then $|A \times B| = |A| \cdot |B|$.

**Proof.** Split $A \times B$ by first coordinate: for each $a \in A$ the pairs $(a, b)$ form a
copy of $B$, and these $|A|$ pieces are disjoint. By the sum principle the total is $|A|$ copies
of $|B|$.

In practice the product principle is used as a statement about *sequences of choices*: if a
procedure makes a first choice in $m$ ways and then, whatever happened, a second choice in $n$
ways, it has $mn$ outcomes. What matters is that the *number* of options at the second step does
not depend on the first choice, even if the options themselves do.

## Subsets and binomial coefficients

To build a subset of an $n$-element set, go through the elements one at a time and decide *in*
or *out*. That is $n$ independent two-way choices, so an $n$-element set has exactly $2^n$
subsets.

**Definition.** For natural numbers $n$ and $k$, the *binomial coefficient* $\binom{n}{k}$ is the
number of $k$-element subsets of an $n$-element set. It is read "$n$ choose $k$".

So $\binom{n}{0} = 1$ (only the empty set), $\binom{n}{1} = n$, and $\binom{n}{k} = 0$ when $k > n$.
Choosing an ordered list of $k$ distinct elements can be done in $n(n-1)\cdots(n-k+1)$ ways, and
each $k$-element subset arises from exactly $k!$ such lists, which gives the familiar formula
$\binom{n}{k} = \frac{n!}{k!\,(n-k)!}$ for $k \le n$.

The combinatorial definition makes several identities obvious, with no algebra at all.

**Theorem (symmetry).** For $k \le n$, $\binom{n}{n-k} = \binom{n}{k}$.

**Proof.** Sending a subset to its complement is a bijection from the $k$-element subsets to the
$(n-k)$-element subsets: choosing what to take is the same as choosing what to leave behind.

**Theorem (Pascal's rule).** $\binom{n+1}{k+1} = \binom{n}{k} + \binom{n}{k+1}$.

**Proof.** Count the $(k+1)$-element subsets of $\{0, 1, \ldots, n\}$ according to whether they
contain $n$. Those that do are $\{n\}$ together with a $k$-element subset of the other $n$
elements: $\binom{n}{k}$ of them. Those that don't are $(k+1)$-element subsets of the other $n$
elements: $\binom{n}{k+1}$. Add, by the sum principle.

**Theorem.** $\sum_{k=0}^{n} \binom{n}{k} = 2^n$.

**Proof.** Both sides count all subsets of an $n$-element set: the left side sorts them by size.

## Pigeonholes

**Theorem (pigeonhole principle).** If $f : A \to B$ with $A, B$ finite and $|A| > |B|$, then there
are $a \ne a'$ in $A$ with $f(a) = f(a')$. Equivalently, if $f$ is injective then $|A| \le |B|$.

**Proof.** If $f$ were injective, the sets $f^{-1}(\{b\})$ for $b \in B$ would each have at most
one element; they are disjoint and cover $A$, so $|A| \le |B|$ by the sum principle.

The principle is pure existence: it says that a collision happens, not where. The skill is in
choosing the pigeons and the holes.

**Example.** Among any $n + 1$ integers, two leave the same remainder on division by $n$. Pigeons:
the integers. Holes: the $n$ possible remainders $0, 1, \ldots, n-1$.

## Double counting

**Double counting** proves an equation by showing both sides count the same set. The row sum above
is one example. Another: a grid of numbers totals the same whether you add row by row or column by
column.

**Example.** Write $S = 0 + 1 + \cdots + n$ forwards and then backwards underneath:
$$S = 0 + 1 + \cdots + n, \qquad S = n + (n-1) + \cdots + 0.$$
Each of the $n + 1$ columns adds up to $n$, so $2S = n(n+1)$.

**Example (hockey stick).** For all $n, k$,
$$\sum_{i=0}^{n} \binom{i}{k} = \binom{n+1}{k+1}.$$
The right side counts $(k+1)$-element subsets of $\{0, 1, \ldots, n\}$. Sort them by their largest
element $i$: the remaining $k$ elements form a subset of $\{0, \ldots, i-1\}$, and there are
$\binom{i}{k}$ of those. Summing over $i$ gives the left side. (An induction on $n$ using Pascal's
rule proves the same thing; the inductive step is exactly the case "largest element is $n$".)

**Example.** How many 4-letter strings over $\{a, b, c\}$ use the letter $a$ at least once? All
strings: $3^4 = 81$ by the product principle. Strings without $a$: $2^4 = 16$. By the complement
rule, $81 - 16 = 65$.

## Common mistakes

**Careful.** The sum principle needs *disjoint* sets. If they overlap, $|A| + |B|$ counts the
overlap twice; the next world fixes this with inclusion–exclusion.

**Careful.** In the product principle, the number of options at each step must not depend on
earlier choices. Counting "two distinct digits" as $10 \cdot 10$ is wrong; it is $10 \cdot 9$.

**Careful.** Decide whether order matters. Ordered selections of $k$ from $n$ number
$n(n-1)\cdots(n-k+1)$; unordered ones number $\binom{n}{k}$. A double-counting argument can catch
an error here: each unordered choice must correspond to exactly $k!$ ordered ones.

> In Lean a finite set is a `Finset` and its size is `s.card`; $\binom{n}{k}$ is `n.choose k`.

## Try on paper

1. How many subsets of $\{1, \ldots, 10\}$ contain neither $1$ nor $2$? How many contain at least one of them?
2. Prove that $k\binom{n}{k} = n\binom{n-1}{k-1}$ for $1 \le k \le n$ by counting committees of $k$ people with one chair.
3. Show that among any five points in a unit square, two are at distance at most $\frac{\sqrt{2}}{2}$.
4. Prove that $\sum_{k=0}^{n} \binom{n}{k}^2 = \binom{2n}{n}$. (Choose $n$ people from $n$ men and $n$ women.)
5. Prove that among any $n + 1$ numbers chosen from $\{1, 2, \ldots, 2n\}$, one divides another.
6. Prove that at any party, two people have the same number of friends at the party.
