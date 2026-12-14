## The idea

Counting is something we learn as children, by pointing at objects and saying "one, two, three".
Mathematically, pointing and counting is a function: it assigns to each number $1, 2, \ldots, n$ an
object, and it is a good count exactly when every object is pointed at once and only once, that
is, when the function is a bijection. This turns "size" into a statement about functions, and then
every fact about sizes (subsets are smaller, sizes add under disjoint unions, the pigeonhole
principle) becomes a theorem about injections and surjections that can be proved rather than
taken on trust (Book, Section 6.1).

## Definitions

**Definition.** For $n \in \mathbb{N}$, let $[n] = \{1, 2, \ldots, n\}$; in particular
$[0] = \varnothing$.

**Definition.** A set $X$ is *finite* if there is a bijection $f : [n] \to X$ for some
$n \in \mathbb{N}$. Then $n$ is the *size* (or *cardinality*) of $X$, written $|X|$. A set that is
not finite is *infinite*.

The bijection lists the elements of $X$ as $f(1), f(2), \ldots, f(n)$ with no repeats and no
omissions. For instance $\{2, 3, 5, 7\}$ has size $4$, via $1 \mapsto 2$, $2 \mapsto 3$,
$3 \mapsto 5$, $4 \mapsto 7$. A set listed with repeats, such as $\{1, 1, 2\}$, is just $\{1, 2\}$ and
has size $2$.

Before "the size" means anything we must know it is unique: a set cannot be counted both as $m$ and
as $n$ with $m \ne n$. That follows from the next theorem, since bijections $[m] \to X$ and
$[n] \to X$ combine (one followed by the inverse of the other) into a bijection $[m] \to [n]$.

## Key results

**Theorem.** If there is an injection $[m] \to [n]$ then $m \le n$.

**Proof.** By induction on $n$. If $n = 0$ then $[n]$ is empty, and a function into the empty set
can only have empty domain, so $m = 0$. Suppose the result holds for $n$ and $f : [m] \to [n+1]$ is
injective. If $m = 0$ we are done. Otherwise, if some input is sent to $n + 1$, swap that input's
value with $f(m)$ (still an injection), so that only $m$ could be sent to $n + 1$. Then $f$
restricted to $[m-1]$ is an injection into $[n]$, so $m - 1 \le n$ by the induction hypothesis,
and $m \le n + 1$.

**Corollary.** If $X$ and $Y$ are finite and there is an injection $X \to Y$, then
$|X| \le |Y|$. If there is a surjection $X \to Y$, then $|X| \ge |Y|$. If there is a bijection,
$|X| = |Y|$.

**Proof.** Composing with the counting bijections turns an injection $X \to Y$ into one
$[|X|] \to [|Y|]$. For a surjection $g : X \to Y$, choose for each $y \in Y$ one $x$ with
$g(x) = y$; this choice is an injection $Y \to X$, because distinct $y$ get preimages with distinct
images.

**Theorem (pigeonhole principle).** If $|X| > |Y|$, then every function $f : X \to Y$ has two
distinct inputs $x \ne x'$ with $f(x) = f(x')$.

**Proof.** Otherwise $f$ would be injective, giving $|X| \le |Y|$.

**Theorem.** Let $A$ and $B$ be finite.

- If $A \subseteq B$ then $|A| \le |B|$ (the inclusion map is an injection).
- If $A \cap B = \varnothing$ then $|A \cup B| = |A| + |B|$ (the *addition principle*).
- In general $|A \cup B| = |A| + |B| - |A \cap B| \le |A| + |B|$.
- $|A \times B| = |A| \cdot |B|$ (the *multiplication principle*).

**Proof.** For the addition principle, list $A$ as $a_1, \ldots, a_m$ and $B$ as
$b_1, \ldots, b_n$; then $a_1, \ldots, a_m, b_1, \ldots, b_n$ lists $A \cup B$, with no repeats
because nothing lies in both. For the general case, $A \cup B$ is the disjoint union of $A$ and
$B \setminus A$, and $B$ is the disjoint union of $B \setminus A$ and $A \cap B$; subtract. For
products, $A \times B$ is the disjoint union of the $m$ sets $\{a_i\} \times B$, each of size $n$.

## Worked examples

**Example.** Any $10$ people include two with the same favourite among $3$ colours. The "favourite
colour" function goes from a $10$-element set to a $3$-element set, and $10 > 3$. Notice that the
argument says nothing about *which* two people: pigeonhole proofs establish existence without
producing a witness. In fact $4$ people already suffice.

**Example.** Two $6$-element subsets $S, T$ of $\{0, 1, \ldots, 9\}$ must intersect. If they were
disjoint, $|S \cup T| = 6 + 6 = 12$ by the addition principle; but $S \cup T \subseteq \{0, \ldots, 9\}$,
so $|S \cup T| \le 10$. Contradiction.

**Example.** How many elements does $([3] \times \{\mathrm{T}, \mathrm{F}\}) \cup [2]'$ have, where
$[2]'$ is a separate copy of $[2]$ that shares nothing with the product? The product has
$3 \cdot 2 = 6$ elements, the union is disjoint, so $6 + 2 = 8$. Complicated counts are usually
done this way: break the set into disjoint pieces and products of sets whose sizes are known.

**Example.** Among any $n + 1$ integers, two differ by a multiple of $n$. The pigeons are the
integers and the holes are the $n$ possible remainders on division by $n$.

## Common mistakes

**Careful.** An injection gives $|X| \le |Y|$; a surjection gives the reverse, $|X| \ge |Y|$.
Picture the arrows: an injection spreads $X$ out inside $Y$, a surjection must cover all of $Y$.

**Careful.** $|A \cup B| = |A| + |B|$ needs disjointness. $\{1, 2\} \cup \{2, 3\}$ has $3$ elements,
not $4$; the shared element would be counted twice.

**Careful.** Subtraction of sizes lives in the integers. In $\mathbb{N}$ with truncated subtraction
(as in Lean), $3 - 5 = 0$, so a formula like $|A| - |A \cap B|$ is safe but $|A| - |B|$ may not mean
what you intend.

> In Lean a finite set of numbers is a `Finset`, and its size $|s|$ is written `s.card`.

## Try on paper

1. Write down an explicit bijection $[5] \to \{0, 2, 4, 6, 8\}$, and its inverse.
2. Prove that if $f : X \to Y$ is a surjection between finite sets with $|X| = |Y|$, then $f$ is a
   bijection.
3. Show that among any $5$ points in a $2 \times 2$ square, two are at distance at most $\sqrt{2}$.
4. Prove $|A \cup B \cup C| = |A| + |B| + |C| - |A \cap B| - |A \cap C| - |B \cap C| + |A \cap B \cap C|$
   using the two-set formula.
5. Prove by induction on $|X|$ that a finite set $X$ has $2^{|X|}$ subsets.
6. Show that among any $n + 1$ numbers chosen from $[2n]$, one divides another. (Hint: write each
   number as $2^k m$ with $m$ odd.)
