## The idea

The previous world asked whether an object belongs to a set. This one builds new sets from old, and each construction is defined by what membership in it means. That meaning is always a logical connective or quantifier, so a set identity is a logical law in disguise, and its proof is the logical proof with "$x \in$" written in front.

## Intersection, union, difference

**Definition.** For sets $A$ and $B$ (Book, Notations 2.2.2 and 2.2.22, Definition 2.2.38):

- the *intersection* $A \cap B = \{x \mid x \in A \wedge x \in B\}$;
- the *union* $A \cup B = \{x \mid x \in A \vee x \in B\}$;
- the *relative complement* $A \setminus B = \{x \mid x \in A \wedge x \notin B\}$, read "$A$ minus $B$".

$A$ and $B$ are *disjoint* if $A \cap B = \varnothing$ (Definition 2.2.10).

**Example.** Let $A = \{1, 2, 3\}$ and $B = \{3, 4\}$. Then $A \cap B = \{3\}$, $A \cup B = \{1, 2, 3, 4\}$, $A \setminus B = \{1, 2\}$ and $B \setminus A = \{4\}$. So $\setminus$, unlike $\cap$ and $\cup$, depends on the order.

When the sets in question all live inside one fixed set $X$, the *complement* $A^c$ means $X \setminus A$, the elements of $X$ not in $A$. The book avoids an absolute complement ("everything not in $A$") because it would not be a set of the universe; in Lean every set has an ambient type, so `Aᶜ` is the complement within that type.

The dictionary between sets and logic (Book, §2.2), with $p$ standing for $x \in A$ and $q$ for $x \in B$:

| sets | logic |
|---|---|
| $x \notin A$ | $\neg p$ |
| $x \in A \cap B$ | $p \wedge q$ |
| $x \in A \cup B$ | $p \vee q$ |
| $x \in A \setminus B$ | $p \wedge \neg q$ |
| $A \subseteq B$ | $\forall x, (p \Rightarrow q)$ |
| $A = B$ | $\forall x, (p \Leftrightarrow q)$ |

## Proving set identities

Each identity is proved by double containment, or equivalently by showing $x \in \text{left} \Leftrightarrow x \in \text{right}$ for an arbitrary $x$. Facts about the operations become the logical rules for $\wedge$, $\vee$ and $\neg$:

- to use $x \in A \cap B$, take both $x \in A$ and $x \in B$; to prove it, prove both;
- to prove $x \in A \cup B$, prove one of $x \in A$, $x \in B$; to use it, split into the two cases.

**Theorem.** $A \cap B \subseteq A \subseteq A \cup B$. Moreover, if $A \subseteq C$ and $B \subseteq C$ then $A \cup B \subseteq C$, and if $C \subseteq A$ and $C \subseteq B$ then $C \subseteq A \cap B$.

So $A \cup B$ is the *smallest* set containing both $A$ and $B$, and $A \cap B$ the *largest* set contained in both.

**Example (distributivity; Book, Example 2.2.27).** $A \cap (B \cup C) = (A \cap B) \cup (A \cap C)$.

**Proof.** ($\subseteq$) Let $x \in A \cap (B \cup C)$, so $x \in A$, and $x \in B$ or $x \in C$. In the first case $x \in A \cap B$, in the second $x \in A \cap C$; either way $x$ is in the union. ($\supseteq$) If $x \in A \cap B$ or $x \in A \cap C$, then in both cases $x \in A$, and $x \in B \cup C$. So $x \in A \cap (B \cup C)$.

This is the law $p \wedge (q \vee r) \Leftrightarrow (p \wedge q) \vee (p \wedge r)$ of Chapter 1.

**Theorem (De Morgan's laws; Book, Theorem 2.2.44).** For sets $A, B \subseteq X$,
$$X \setminus (A \cup B) = (X \setminus A) \cap (X \setminus B), \qquad X \setminus (A \cap B) = (X \setminus A) \cup (X \setminus B).$$

**Proof (of the first).** For $x \in X$: $x \notin A \cup B$ means $\neg(p \vee q)$, which is equivalent to $\neg p \wedge \neg q$, that is, $x \notin A$ and $x \notin B$.

**Example.** Not every identity is a bare tautology. $A \subseteq B$ if and only if $A \cup B = B$ (compare Book, Proposition 2.2.8). If $A \subseteq B$, an element of $A \cup B$ is in $A$ or in $B$, and in both cases in $B$; and $B \subseteq A \cup B$ always. Conversely, if $A \cup B = B$, then any $x \in A$ lies in $A \cup B = B$.

## Indexed families

**Definition.** An *indexed family* of sets $\{A_i \mid i \in I\}$ assigns a set $A_i$ to each index $i$ in an *indexing set* $I$ (Book, Definition 2.2.16). Its intersection and union are
$$\bigcap_{i \in I} A_i = \{x \mid \forall i \in I, x \in A_i\}, \qquad \bigcup_{i \in I} A_i = \{x \mid \exists i \in I, x \in A_i\}.$$

So $\bigcap$ is a $\forall$ and $\bigcup$ is an $\exists$. To use $x \in \bigcup_i A_i$, take an index $i$ with $x \in A_i$; to prove it, *choose* an index. To use $x \in \bigcap_i A_i$, specialise to any index you like; to prove it, take an arbitrary index.

**Example.** For $n \ge 1$ let $A_n = [0, 1 + \frac{1}{n})$. Then $\bigcap_{n \ge 1} A_n = [0, 1]$: the point $1$ lies in every $A_n$, while any $x > 1$ is excluded from $A_n$ once $\frac{1}{n} \le x - 1$. And $\bigcup_{n \ge 1} A_n = A_1 = [0, 2)$, since the sets shrink as $n$ grows.

Distributivity and De Morgan's laws extend to families: $B \cap \bigcup_i A_i = \bigcup_i (B \cap A_i)$, which is $q \wedge \exists i, r(i) \Leftrightarrow \exists i, (q \wedge r(i))$; and $X \setminus \bigcup_i A_i = \bigcap_i (X \setminus A_i)$, which is $\neg \exists \Leftrightarrow \forall \neg$.

## Cartesian products

**Definition.** The *cartesian product* $A \times B$ is the set of ordered pairs $(a, b)$ with $a \in A$ and $b \in B$ (Book, Definition 2.2.49). Pairs are equal exactly when their components are: $(a, b) = (a', b')$ if and only if $a = a'$ and $b = b'$.

**Example.** $\{1, 2\} \times \{x, y\} = \{(1, x), (1, y), (2, x), (2, y)\}$, and $\mathbb{R} \times \mathbb{R}$ is the coordinate plane. In general $A \times B \ne B \times A$.

A pair $p$ lies in $A \times (B \cap C)$ when its first component is in $A$ and its second is in both $B$ and $C$, which is the same as $p \in (A \times B) \cap (A \times C)$.

## Common mistakes

**Careful.** Set operations are not arithmetic.

- From $A \cup C = B \cup C$ you cannot conclude $A = B$: take $A = \varnothing$, $B = C = \{1\}$. Similarly $A \setminus C = B \setminus C$ does not give $A = B$.
- $(A \cup B) \setminus B$ is $A \setminus B$, not $A$.
- In a proof about $x \in A \cup B$, you do not know which of the two holds; you must handle both cases.
- In $\bigcup_i A_i$ the index depends on $x$: different elements may come from different $A_i$.

## Try on paper

1. Prove that $A \cup (B \cap C) = (A \cup B) \cap (A \cup C)$.
2. Prove that $X \setminus (X \setminus A) = X \cap A$, and deduce that $A \subseteq X$ if and only if $X \setminus (X \setminus A) = A$.
3. Prove that $A \setminus B$ and $B$ are disjoint, and that $(A \setminus B) \cup (A \cap B) = A$.
4. Compute $\bigcup_{n \ge 1} [\frac{1}{n}, 1]$ and $\bigcap_{n \ge 1} (-\frac{1}{n}, \frac{1}{n})$, with proof.
5. Prove that $(A \times B) \cap (C \times D) = (A \cap C) \times (B \cap D)$. Is the same true with $\cup$ in place of $\cap$?
6. Prove that $X \setminus \bigcap_i A_i = \bigcup_i (X \setminus A_i)$. Which law of logic did you use, and does it need proof by contradiction?
