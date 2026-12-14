## The idea

Two statements can look very different and still say the same thing. "Not every student passed" and "some student failed" are interchangeable in any argument; so are "if it rains, the ground is wet" and "if the ground is dry, it did not rain". Section 1.3 of the book makes this precise with *logical equivalence*. Knowing a stock of equivalences lets you replace a statement you cannot easily prove by one you can, and, above all, lets you work out what the *negation* of a complicated statement says, which is the first step of every proof by contradiction and every counterexample.

## Biconditionals and logical equivalence

**Definition.** The *biconditional* $p \Leftrightarrow q$ ("$p$ if and only if $q$", often written "$p$ iff $q$") means $(p \Rightarrow q) \wedge (q \Rightarrow p)$. It is true exactly when $p$ and $q$ have the same truth value.

**To prove $p \Leftrightarrow q$:** prove both directions. The implication $p \Rightarrow q$ is the ($\Rightarrow$) or "only if" direction; $q \Rightarrow p$ is the ($\Leftarrow$) or "if" direction. **To use $p \Leftrightarrow q$:** use either implication, as needed.

**Definition.** Two formulae $\varphi$ and $\psi$ are *logically equivalent*, written $\varphi \equiv \psi$, if $\varphi \Leftrightarrow \psi$ is a tautology: they have the same truth value however their variables are interpreted.

The point of logical equivalence is *substitution*: if $\varphi \equiv \psi$, then replacing $\varphi$ by $\psi$ anywhere inside a larger formula gives a formula equivalent to the original. This is the logic behind rewriting, and the same holds for equations: if $a = b$, any statement about $a$ is a statement about $b$.

## A catalogue of equivalences

The following are all logical equivalences (Book, Section 1.3). Each can be checked by a truth table or proved with the strategies from the earlier worlds.

- *Commutativity and associativity*: $p \wedge q \equiv q \wedge p$, $p \vee q \equiv q \vee p$, and brackets in $p \wedge q \wedge r$ or $p \vee q \vee r$ do not matter.
- *Distributivity*: $p \wedge (q \vee r) \equiv (p \wedge q) \vee (p \wedge r)$ and $p \vee (q \wedge r) \equiv (p \vee q) \wedge (p \vee r)$.
- *Double negation*: $\neg\neg p \equiv p$.
- *De Morgan's laws*: $\neg(p \wedge q) \equiv \neg p \vee \neg q$ and $\neg(p \vee q) \equiv \neg p \wedge \neg q$.
- *Implication as disjunction*: $p \Rightarrow q \equiv \neg p \vee q$.
- *Negated implication*: $\neg(p \Rightarrow q) \equiv p \wedge \neg q$.
- *Contrapositive*: $p \Rightarrow q \equiv \neg q \Rightarrow \neg p$.
- *Quantifier negation*: $\neg \forall x, P(x) \equiv \exists x, \neg P(x)$ and $\neg \exists x, P(x) \equiv \forall x, \neg P(x)$.

**Theorem.** $p \Rightarrow q \equiv \neg p \vee q$.

**Proof.** ($\Rightarrow$) Assume $p \Rightarrow q$. By excluded middle, $p$ or $\neg p$. If $p$ then $q$, so $\neg p \vee q$; if $\neg p$ then $\neg p \vee q$ at once. ($\Leftarrow$) Assume $\neg p \vee q$ and $p$. The case $\neg p$ contradicts $p$, so $q$ follows by explosion; in the case $q$ we are done.

This theorem explains the truth table of $\Rightarrow$, including the vacuous rows: the implication is false only when $p$ is true and $q$ is false. Negating both sides with De Morgan's law and double negation gives the rule for negated implications: $\neg(p \Rightarrow q) \equiv p \wedge \neg q$.

## Negating statements

To negate a statement, push the $\neg$ inwards one step at a time using the catalogue, until every negation sits directly in front of a basic statement. Each $\neg$ that passes a quantifier flips it, and each one that passes $\wedge$ or $\vee$ swaps them.

**Example.** Negate "every even number greater than $2$ is the sum of two primes":
$$\forall n, \big((n > 2 \wedge n \text{ even}) \Rightarrow \exists p, \exists q, (p, q \text{ prime} \wedge n = p + q)\big).$$
Pushing $\neg$ inwards gives
$$\exists n, \big(n > 2 \wedge n \text{ even} \wedge \forall p, \forall q, \neg(p, q \text{ prime} \wedge n = p + q)\big).$$
In words: there is an even number greater than $2$ such that no two primes add up to it. A counterexample to Goldbach's conjecture would be exactly such an $n$.

## Contraposition

**Definition.** The *contrapositive* of $p \Rightarrow q$ is $\neg q \Rightarrow \neg p$. The *converse* is $q \Rightarrow p$.

**Theorem.** An implication is logically equivalent to its contrapositive.

**Proof.** Suppose $p \Rightarrow q$ and $\neg q$; if $p$ held we would get $q$, a contradiction, so $\neg p$. Conversely, suppose $\neg q \Rightarrow \neg p$ and $p$. If $\neg q$ held we would get $\neg p$, a contradiction; so $q$, by proof by contradiction.

**Proof by contraposition** therefore proves $p \Rightarrow q$ by assuming $\neg q$ and deriving $\neg p$. It pays when $\neg q$ is easier to work with than $p$.

**Example.** Let $n \in \mathbb{Z}$. If $n^2$ is even, then $n$ is even. A direct proof is awkward: knowing $n^2 = 2k$ tells us little about $n$. The contrapositive is "if $n$ is odd then $n^2$ is odd", which is easy: if $n = 2k + 1$, then $n^2 = 4k^2 + 4k + 1 = 2(2k^2 + 2k) + 1$.

**Careful.** The converse is *not* equivalent to the implication. "If $n$ is divisible by $4$ then $n$ is even" is true, its converse "if $n$ is even then $n$ is divisible by $4$" is false ($n = 2$), and its contrapositive "if $n$ is odd then $n$ is not divisible by $4$" is true.

## A surprising consequence

**Theorem (drinker paradox).** In a non-empty pub there is a person $x$ such that if $x$ drinks, then everyone drinks.

**Proof.** If everyone drinks, any person works, since the conclusion "everyone drinks" is true. Otherwise, by quantifier negation, some person $b$ does not drink; then "if $b$ drinks, everyone drinks" is vacuously true.

The paradox comes from reading $\Rightarrow$ as causation. Logically, the theorem is just $\exists x, (\neg P(x) \vee \forall y, P(y))$, by the implication-as-disjunction equivalence.

## Common mistakes

**Careful.** Negating "$\forall x, \exists y$" as "$\forall x, \neg\exists y$" or "$\neg\forall x, \exists y$": every quantifier the negation passes must flip. The negation of $\forall x, \exists y, R(x,y)$ is $\exists x, \forall y, \neg R(x, y)$.

**Careful.** Negating $p \Rightarrow q$ as $\neg p \Rightarrow \neg q$. The negation of an implication is not an implication: it is $p \wedge \neg q$.

**Careful.** Proving only one direction of an "if and only if". Both directions are needed, and they are often of different difficulty.

## Try on paper

1. Prove $\neg(p \Rightarrow q) \equiv p \wedge \neg q$ using the strategies, not a truth table.
2. Prove $(p \wedge q) \Rightarrow r \equiv p \Rightarrow (q \Rightarrow r)$.
3. Write the converse, contrapositive and negation of "if $x^2 = 1$ then $x = 1$" for $x \in \mathbb{R}$, and decide which are true.
4. Let $a_1, a_2, \dots$ be a sequence. Negate "$\exists M, \forall n, a_n \le M$" so that no $\neg$ stands before a quantifier. What does each statement say in words?
5. Prove that for $n \in \mathbb{Z}$, if $n^2 + 2n$ is odd then $n$ is odd.
6. Is $p \Rightarrow (q \vee r) \equiv (p \Rightarrow q) \vee (p \Rightarrow r)$? Is $(p \vee q) \Rightarrow r \equiv (p \Rightarrow r) \vee (q \Rightarrow r)$? Prove or give a counterexample.
