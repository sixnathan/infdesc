## The idea

The sum principle only adds sizes of *disjoint* sets. Real counting problems overlap: how many
numbers up to 100 are divisible by 2 or by 3? Adding the two counts overcounts the numbers
divisible by both, so we subtract them, and with more sets we must then add back what we
subtracted too often. The result is a sum with alternating signs. This section (Book, Section 8.2)
studies such sums with two tools: *inclusion–exclusion*, which corrects an overcount step by step,
and *involutions*, which make terms cancel in pairs.

## Inclusion–exclusion

**Theorem (two sets).** For finite sets $A$ and $B$,
$$|A \cup B| = |A| + |B| - |A \cap B|.$$

**Proof.** $A$ is the disjoint union of $A \setminus B$ and $A \cap B$, so
$|A| = |A \setminus B| + |A \cap B|$. Likewise $A \cup B$ is the disjoint union of $A \setminus B$
and $B$, so $|A \cup B| = |A \setminus B| + |B|$. Eliminate $|A \setminus B|$.

Two consequences are worth stating. Since $|A \cap B| \ge 0$, we get the *union bound*
$|A \cup B| \le |A| + |B|$. And the equation can be written without subtraction,
$|A \cup B| + |A \cap B| = |A| + |B|$, which is the form to use when working only with natural
numbers.

**Theorem (three sets).** For finite sets $A$, $B$, $C$,
$$|A \cup B \cup C| = |A| + |B| + |C| - |A \cap B| - |A \cap C| - |B \cap C| + |A \cap B \cap C|.$$

**Proof.** Apply the two-set formula to $A \cup B$ and $C$:
$|A \cup B \cup C| = |A \cup B| + |C| - |(A \cup B) \cap C|$. Intersection distributes over union,
$(A \cup B) \cap C = (A \cap C) \cup (B \cap C)$, and the intersection of those two pieces is
$A \cap B \cap C$. Apply the two-set formula to $A \cup B$ and to this union, and substitute.

There is a second way to see it, which generalises. Take an element $x$ lying in exactly $m \ge 1$
of the three sets. On the right it is counted $m$ times in the first group, $\binom{m}{2}$ times in
the second, and $\binom{m}{3}$ times in the last, for a total of
$$\binom{m}{1} - \binom{m}{2} + \binom{m}{3} = 1,$$
as you can check for $m = 1, 2, 3$. So every element of the union is counted exactly once.

**Theorem (inclusion–exclusion).** For finite sets $A_1, \ldots, A_n$,
$$\left| \bigcup_{i=1}^{n} A_i \right| = \sum_{k=1}^{n} (-1)^{k+1} \sum_{|I| = k} \left| \bigcap_{i \in I} A_i \right|,$$
where the inner sum runs over the $k$-element subsets $I$ of $\{1, \ldots, n\}$.

**Proof.** An element in exactly $m \ge 1$ of the sets is counted
$\sum_{k=1}^{m} (-1)^{k+1} \binom{m}{k}$ times. This equals $1$, because
$\sum_{k=0}^{m} (-1)^k \binom{m}{k} = 0$, which is the next result.

## Alternating binomial sums and involutions

**Theorem.** For $n \ge 1$, $\sum_{k=0}^{n} (-1)^k \binom{n}{k} = 0$. For $n = 0$ the sum is $1$.

One proof: by the binomial theorem the sum is $(1 - 1)^n = 0^n$. A better proof explains *why*.
The sum is (number of even-size subsets) minus (number of odd-size subsets) of an $n$-element set
$X$. Fix an element $x \in X$ and define $g(S)$ by toggling $x$: remove it if $S$ contains it,
add it if not. Then $g(g(S)) = S$, and $g$ changes the size of $S$ by exactly one, so it pairs each
even-size subset with an odd-size one. The two counts are equal.

**Definition.** An *involution* of a set $X$ is a function $g : X \to X$ with $g(g(x)) = x$ for
all $x \in X$. A *fixed point* of $g$ is an $x$ with $g(x) = x$.

An involution splits $X$ into pairs $\{x, g(x)\}$ and fixed points.

**Theorem (involution principle).** Let $X$ be finite, $f : X \to \mathbb{Z}$, and $g$ an
involution of $X$ such that $f(x) + f(g(x)) = 0$ whenever $g(x) \ne x$, and $f(x) = 0$ whenever
$g(x) = x$. Then $\sum_{x \in X} f(x) = 0$.

**Proof.** Group the sum by the pairs and fixed points of $g$. Each pair contributes
$f(x) + f(g(x)) = 0$ and each fixed point contributes $f(x) = 0$.

More generally, without the condition on fixed points, the sum equals the sum of $f$ over the
fixed points alone. This is a powerful way to evaluate a signed sum: find a sign-reversing
involution, and only the fixed points survive.

## Telescoping

A *telescoping sum* is one where consecutive terms cancel:
$$\sum_{i=0}^{n-1} (f(i+1) - f(i)) = f(n) - f(0).$$
Written out, $f(1) - f(0) + f(2) - f(1) + \cdots + f(n) - f(n-1)$, every value except $f(n)$ and
$-f(0)$ appears once with each sign. A formal proof is a short induction on $n$. The trick is to
recognise a summand as a difference: for instance
$\frac{1}{i(i+1)} = \frac{1}{i} - \frac{1}{i+1}$, so
$\sum_{i=1}^{n} \frac{1}{i(i+1)} = 1 - \frac{1}{n+1}$.

## Worked examples

**Example.** How many integers in $\{1, \ldots, 100\}$ are divisible by $2$, $3$ or $5$? Let $A$, $B$,
$C$ be the multiples of $2$, $3$, $5$. Then $|A| = 50$, $|B| = 33$, $|C| = 20$, $|A \cap B| = 16$
(multiples of $6$), $|A \cap C| = 10$, $|B \cap C| = 6$, $|A \cap B \cap C| = 3$. So the answer is
$50 + 33 + 20 - 16 - 10 - 6 + 3 = 74$.

**Example.** $\sum_{i=0}^{n} (n - 2i) = 0$. Pair $i$ with $n - i$: the terms $n - 2i$ and
$n - 2(n - i) = -(n - 2i)$ cancel. The only possible fixed point is $i = \frac{n}{2}$, and its term
is $0$. By the involution principle the sum is $0$.

**Example.** $0 - 1 + 2 - 3 + \cdots + (2n-2) - (2n-1) = -n$. Group the terms in pairs
$(2k) - (2k+1) = -1$ for $k = 0, \ldots, n-1$: there are $n$ pairs.

## Common mistakes

**Careful.** In the three-set formula the triple intersection is *added*, not subtracted. Each
element of $A \cap B \cap C$ was added three times and subtracted three times, so it must be added
back once.

**Careful.** Subtraction of natural numbers is not always defined, so state inclusion–exclusion in
$\mathbb{Z}$, or use the subtraction-free form. In Lean, `3 - 5 = 0` in `ℕ`, which is why signed
sums in this world live in `ℤ`.

**Careful.** An involution must map $X$ into $X$, and a pair must really cancel. Check both; the
fixed points are where proofs usually go wrong.

## Try on paper

1. How many integers in $\{1, \ldots, 1000\}$ are divisible by none of $2$, $3$, $7$?
2. Prove that $\sum_{i=1}^{n} \frac{1}{i(i+1)} = \frac{n}{n+1}$ by telescoping.
3. Prove the union bound $|A_1 \cup \cdots \cup A_n| \le |A_1| + \cdots + |A_n|$ by induction on $n$.
4. A *derangement* of $[n]$ is a permutation with no fixed point. Use inclusion–exclusion to show there are $\sum_{k=0}^{n} (-1)^k \frac{n!}{k!}$ of them.
5. Prove $\sum_{k=0}^{n} (-1)^k \binom{n}{k} k = 0$ for $n \ge 2$, using $k\binom{n}{k} = n\binom{n-1}{k-1}$.
6. Find a sign-reversing involution that proves $\sum_{k=0}^{m} (-1)^k \binom{n}{k} = (-1)^m \binom{n-1}{m}$ for $n \ge 1$.
