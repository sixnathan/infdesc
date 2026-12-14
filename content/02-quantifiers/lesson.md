## The idea

Propositional logic cannot express the statements mathematics is actually made of. "Every natural number has a successor", "some prime is even", "for every $\varepsilon > 0$ there is an $N$ such that…" all talk about *objects* and say that a property holds for *all* of them or for *some* of them. Section 1.2 of the book adds two ingredients: variables ranging over a collection of objects, and the quantifiers $\forall$ and $\exists$ that bind them.

## Predicates and quantifiers

**Definition.** A *predicate* $P(x)$ is a statement with a free variable $x$, which becomes a proposition once a specific object is substituted for $x$. For example, if $P(x)$ is "$x$ is even", then $P(4)$ is true and $P(7)$ is false. Predicates may have several variables: "$x < y$" is a predicate $R(x, y)$.

The variable ranges over some collection of objects, the *domain of discourse*: natural numbers, real numbers, people in a pub. When it matters we write it in, as in $\forall n \in \mathbb{N}, P(n)$.

**Definition.** The *universal quantification* $\forall x, P(x)$ ("for all $x$, $P(x)$") is true when $P(a)$ is true for every object $a$ in the domain. The *existential quantification* $\exists x, P(x)$ ("there exists $x$ such that $P(x)$") is true when $P(a)$ is true for at least one object $a$.

**Definition.** A variable attached to a quantifier is *bound*; one that is not is *free*. Bound variables are placeholders, so $\forall x, P(x)$ and $\forall y, P(y)$ say exactly the same thing. Only a formula with no free variables is a proposition.

## Proof strategies

As with the connectives, each quantifier has a rule for proving it and a rule for using it.

- **To prove $\forall x, P(x)$:** let $x$ be an *arbitrary* object and prove $P(x)$. "Arbitrary" means you assume nothing about $x$ except that it lies in the domain; then your argument works for every object at once.
- **To use $\forall x, P(x)$:** apply it to any object $a$ you have, obtaining $P(a)$. This is called *instantiating* or *specialising* the statement.
- **To prove $\exists x, P(x)$:** find a specific object $a$, the *witness*, and prove $P(a)$.
- **To use $\exists x, P(x)$:** introduce a new name, say $x$, for an object with $P(x)$. You may assume nothing else about it; in particular it need not be any object already in your proof.

**Careful.** The two "uses" are easy to confuse. A universal hypothesis is a machine you may feed any object, as often as you like. An existential hypothesis hands you *one* object about which you know only one thing.

## Order of quantifiers

Quantifiers of the same kind commute: $\forall x, \forall y, R(x, y)$ means the same as $\forall y, \forall x, R(x, y)$, and similarly for $\exists$. Mixed quantifiers do not.

**Example.** Let $R(x, y)$ be "$x < y$" on $\mathbb{N}$. The statement $\forall x, \exists y, x < y$ is true: given $x$, take $y = x + 1$. The statement $\exists y, \forall x, x < y$ is false: it claims a single number exceeding every number, itself included. In the first statement the witness $y$ is chosen *after* $x$ and may depend on it; in the second, one $y$ must serve for every $x$.

**Theorem.** $\exists x, \forall y, R(x, y)$ implies $\forall y, \exists x, R(x, y)$.

**Proof.** Fix $x$ with $R(x, y)$ for all $y$. Given any $y$, that same $x$ witnesses $\exists x, R(x, y)$.

The converse fails, as the example shows (with the roles of the variables renamed). Whenever you read a statement with alternating quantifiers, ask: what may depend on what?

## Negating quantifiers

**Theorem.** For every predicate $P$:
1. $\neg \exists x, P(x)$ holds if and only if $\forall x, \neg P(x)$.
2. $\neg \forall x, P(x)$ holds if and only if $\exists x, \neg P(x)$.

**Proof.** (1) If no $x$ satisfies $P$, then for an arbitrary $x$, assuming $P(x)$ would produce a witness, so $\neg P(x)$. Conversely if every $x$ fails $P$, then a witness $a$ with $P(a)$ would contradict $\neg P(a)$.

(2) If some $a$ has $\neg P(a)$, then $\forall x, P(x)$ would give $P(a)$, a contradiction. The other direction is the subtle one. Suppose $\neg \forall x, P(x)$, and suppose for contradiction that no $x$ satisfies $\neg P(x)$. Then for an arbitrary $x$, the assumption $\neg P(x)$ would give such an object; so $P(x)$. Hence $\forall x, P(x)$, contradicting the hypothesis.

Note that the last direction uses proof by contradiction twice and produces an object without ever saying which one. That is the boss level of this world.

**Proof by counterexample.** By part (2), to disprove $\forall x, P(x)$ it suffices to exhibit one $a$ with $\neg P(a)$. One counterexample refutes a universal claim, while no number of examples proves one.

## Unique existence

**Definition.** $\exists! x, P(x)$ ("there is a *unique* $x$ with $P(x)$") means
$$\exists x, \big(P(x) \wedge \forall y, (P(y) \Rightarrow y = x)\big).$$

So a uniqueness proof has two parts. *Existence*: find a witness $a$ with $P(a)$. *Uniqueness*: let $y$ be arbitrary with $P(y)$ and show $y = a$. Often the second part is phrased as "suppose $a$ and $b$ both satisfy $P$; we show $a = b$".

**Example.** There is a unique $x \in \mathbb{R}$ with $2x + 1 = 7$. Existence: $x = 3$ works. Uniqueness: if $2y + 1 = 7$ then $2y = 6$, so $y = 3$.

## Worked example

**Example.** Prove that for every $n \in \mathbb{N}$ there is an $m \in \mathbb{N}$ with $m > n$ and $m$ even.

Let $n \in \mathbb{N}$ be arbitrary. Take $m = 2n + 2$. Then $m = 2(n + 1)$ is even, and $m = n + (n + 2) > n$ because $n + 2 > 0$. Since $n$ was arbitrary, the statement holds. The structure of the proof, "let $n$… take $m = \dots$… verify", was read off the quantifiers $\forall n, \exists m$.

> In Lean the domain is a *type*: `∀ x : α, P x` quantifies over the objects of `α`.

## Common mistakes

**Careful.** Choosing the witness before the variable it may depend on. In $\forall n, \exists m$ you must not write "take $m = 5$" before knowing $n$ unless $5$ works for every $n$.

**Careful.** Treating an object obtained from $\exists$ as if it were one you chose. If $\exists x, P(x)$ and $\exists x, Q(x)$, you get two objects, which may differ: you cannot conclude $\exists x, P(x) \wedge Q(x)$.

**Careful.** Proving $\exists x, P(x)$ requires the domain to have an object to offer. Over an empty domain every universal statement is vacuously true and every existential statement is false.

## Try on paper

1. Prove that $\forall x, (P(x) \wedge Q(x))$ is equivalent to $(\forall x, P(x)) \wedge (\forall x, Q(x))$.
2. Prove that $(\exists x, P(x)) \vee (\exists x, Q(x))$ is equivalent to $\exists x, (P(x) \vee Q(x))$.
3. Show by a counterexample that $(\forall x, P(x) \vee Q(x))$ does not imply $(\forall x, P(x)) \vee (\forall x, Q(x))$.
4. Over the domain $\mathbb{Z}$, decide which are true: $\forall x, \exists y, x + y = 0$; $\exists y, \forall x, x + y = 0$; $\exists y, \forall x, xy = 0$.
5. Write out the negation of "for every $\varepsilon > 0$ there exists $N$ such that for all $n \ge N$, $|a_n| < \varepsilon$", with no $\neg$ in front of a quantifier.
6. Prove that there is a unique natural number $n$ such that $n \le m$ for every natural number $m$.
