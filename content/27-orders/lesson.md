## The idea

Equivalence relations capture "is the same as". The other great family of relations captures "is at most": $\le$ on numbers, $\subseteq$ on sets, "divides" on natural numbers, "implies" on propositions. These look different, yet they share a handful of properties, and a surprising amount follows from those properties alone. This world studies the general theory (Book, Section 12.1): partial orders, the lattices in which any two elements have a best upper and lower bound, and the Boolean algebras that behave exactly like sets under $\cup$, $\cap$ and complement. A theorem proved once at this level of generality holds for sets, propositions and numbers simultaneously.

## Partial orders

**Definition.** A *partial order* on a set $X$ is a relation $\le$ on $X$ that is
- *reflexive*: $a \le a$ for all $a$;
- *antisymmetric*: if $a \le b$ and $b \le a$ then $a = b$;
- *transitive*: if $a \le b$ and $b \le c$ then $a \le c$.

A set with a partial order is a *partially ordered set*, or *poset*. It is *total* (a *linear order*) if moreover any two elements are *comparable*: $a \le b$ or $b \le a$.

**Example.** The usual $\le$ on $\mathbb{R}$ is a total order. The relation $\subseteq$ on the power set $\mathcal{P}(X)$ is a partial order but not total when $X$ has two or more elements: $\{1\}$ and $\{2\}$ are incomparable. Divisibility $\mid$ on $\mathbb{N}$ is a partial order; antisymmetry holds because $a \mid b$ and $b \mid a$ force $a = b$ for natural numbers.

**Careful.** Divisibility on $\mathbb{Z}$ is *not* a partial order: $2 \mid -2$ and $-2 \mid 2$ but $2 \ne -2$. Antisymmetry is not the opposite of symmetry; a relation can be neither, or (like equality) both.

Antisymmetry is the order-theoretic way of proving an equation: to show $a = b$, prove $a \le b$ and $b \le a$. This is double containment for sets, and it is how almost every equation in this world is proved.

## Suprema and infima

Let $a, b$ be elements of a poset. An *upper bound* of $a$ and $b$ is an element $c$ with $a \le c$ and $b \le c$. A *supremum* (least upper bound) is an upper bound that is below every other upper bound. Infima (greatest lower bounds) are defined dually.

A supremum, when it exists, is unique: if $s$ and $s'$ are both least upper bounds, each is below the other, so $s = s'$ by antisymmetry. That justifies a notation: $a ⊔ b$ ("join") for the supremum and $a ⊓ b$ ("meet") for the infimum.

**Definition.** A *lattice* is a poset in which every pair of elements has a supremum and an infimum.

Everything about $⊔$ comes from one equivalence, which says "is an upper bound, and is the least one":
$$a ⊔ b \le c \iff a \le c \text{ and } b \le c.$$
Dually, $c \le a ⊓ b$ if and only if $c \le a$ and $c \le b$. So to bound a join *from above*, bound each piece; to get *below* a meet, get below each piece.

**Example.** In $\mathcal{P}(X)$, $A ⊔ B = A \cup B$ and $A ⊓ B = A \cap B$. In $\mathbb{N}$ under divisibility, $a ⊔ b = \mathrm{lcm}(a, b)$ and $a ⊓ b = \gcd(a, b)$: a common multiple of $a$ and $b$ is exactly a multiple of their lcm. In a total order, $a ⊔ b = \max(a, b)$ and $a ⊓ b = \min(a, b)$.

## The lattice laws

From the characterisation above and antisymmetry one proves, in every lattice:
- commutativity: $a ⊔ b = b ⊔ a$;
- associativity: $a ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c$;
- idempotence: $a ⊔ a = a$;
- absorption: $a ⊔ (a ⊓ b) = a$;

and the same with $⊔$ and $⊓$ exchanged. Exchanging them, and reversing $\le$, turns any lattice theorem into another one; this is the *duality principle*, and it halves the work.

**Theorem.** In a lattice, $a \le b$ if and only if $a ⊔ b = b$.

**Proof.** If $a \le b$, then $b$ is an upper bound of $a$ and $b$, so $a ⊔ b \le b$; and $b \le a ⊔ b$ always, so they are equal. Conversely, $a \le a ⊔ b = b$.

So the order can be recovered from the operation $⊔$. For sets this says $A \subseteq B$ exactly when $A \cup B = B$.

## Distributive lattices and Boolean algebras

**Definition.** A lattice is *distributive* if $a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)$ for all $a, b, c$. (This law implies its dual, $a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)$.)

**Example.** Not every lattice is distributive. The *diamond* has five elements $0 < x, y, z < 1$ with $x, y, z$ pairwise incomparable. Then $x ⊓ (y ⊔ z) = x ⊓ 1 = x$, while $(x ⊓ y) ⊔ (x ⊓ z) = 0 ⊔ 0 = 0$. It also shows cancellation failing: $x ⊓ y = x ⊓ z$ and $x ⊔ y = x ⊔ z$, but $y \ne z$. In a distributive lattice those two equations do force $y = z$; the proof is a single chain of equalities using absorption and distributivity.

**Definition.** A *Boolean algebra* is a distributive lattice with a least element $\bot$, a greatest element $\top$, and for each $a$ a *complement* $a^c$ satisfying
$$a ⊓ a^c = \bot, \qquad a ⊔ a^c = \top.$$

Power sets are the model: $\bot = \emptyset$, $\top = X$, and $A^c = X \setminus A$. Propositions form another, with $\wedge$, $\vee$, false, true and $\neg$. The divisors of $30$ under divisibility form a third, with $d^c = 30/d$.

**Theorem.** (Uniqueness of complements.) If $a ⊓ b = \bot$ and $a ⊔ b = \top$, then $b = a^c$.

**Proof.** Using distributivity twice,
$$b = b ⊓ (a ⊔ a^c) = (b ⊓ a) ⊔ (b ⊓ a^c) = (a ⊓ a^c) ⊔ (b ⊓ a^c) = a^c ⊓ (a ⊔ b) = a^c,$$
where the third step uses $b ⊓ a = \bot = a ⊓ a^c$.

This turns every question "is $y$ the complement of $x$?" into checking two equations. Two consequences:

**Example.** $(a^c)^c = a$, because $a$ satisfies the two equations for being the complement of $a^c$.

**Example.** De Morgan's law $(a ⊔ b)^c = a^c ⊓ b^c$: check that $(a ⊔ b) ⊓ (a^c ⊓ b^c) = \bot$ and $(a ⊔ b) ⊔ (a^c ⊓ b^c) = \top$ by distributing. One proof gives De Morgan for sets and for logic at once.

## Common mistakes

**Careful.** The supremum of $a$ and $b$ need not be one of them. That only happens when they are comparable.

**Careful.** To show $s = a ⊔ b$ it is not enough to show $s$ is an upper bound; you must also show it is the *least* one. Usually it is easier to prove $s \le a ⊔ b$ and $a ⊔ b \le s$.

**Careful.** Not every lattice has complements, and complements in a non-distributive lattice need not be unique (in the diamond, $y$ and $z$ are both complements of $x$). The divisors of $12$ form a distributive lattice in which $2$ has no complement.

## Try on paper

1. Show that divisibility is a partial order on $\mathbb{N}$, and that it is not total.
2. Prove the dual absorption law $a ⊓ (a ⊔ b) = a$ in any lattice.
3. Prove that in any lattice, if $a \le b$ then $a ⊔ c \le b ⊔ c$.
4. Using $a ⊔ b = \mathrm{lcm}(a, b)$ and $a ⊓ b = \gcd(a, b)$ in $(\mathbb{N}, \mid)$, deduce $\gcd(a, \mathrm{lcm}(a, b)) = a$ without any number theory.
5. Show that the lattice of divisors of $12$ has no complement for $2$, and explain why the divisors of $30$ do form a Boolean algebra.
6. In a Boolean algebra, prove that $a \le b$ if and only if $a ⊓ b^c = \bot$.
