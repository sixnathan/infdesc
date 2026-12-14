## The idea

What is a natural number? You have used $0, 1, 2, \ldots$ all your life, but to prove things about them we need a precise starting point. Peano's answer (Book, Section 4.1) is that we never need to say what a number *is*; it is enough to say how numbers *behave*. Everything about $\mathbb{N}$ follows from one starting element, one operation "add one", and a handful of rules. From those rules we can define addition and multiplication and prove their familiar laws, and in doing so we meet the most important proof technique for the natural numbers: induction.

## Peano's axioms

**Definition.** The natural numbers are a set $\mathbb{N}$ together with an element $0 \in \mathbb{N}$ and a function $s \colon \mathbb{N} \to \mathbb{N}$, called the *successor function*, such that:

1. $0$ is not a successor: $s(n) \ne 0$ for every $n \in \mathbb{N}$.
2. The successor function is injective: if $s(m) = s(n)$ then $m = n$.
3. *Induction*: if a set $A \subseteq \mathbb{N}$ contains $0$, and contains $s(n)$ whenever it contains $n$, then $A = \mathbb{N}$.

(Counting "$0$ is a natural number" and "every natural number has a successor", which are built into the phrase "an element $0 \in \mathbb{N}$ and a function $s \colon \mathbb{N} \to \mathbb{N}$", gives the five rules of the world's introduction.) We name $1 = s(0)$, $2 = s(1)$, $3 = s(2)$ and so on, and once addition is defined, $s(n) = n + 1$.

Induction is usually used in its *property* form: if $P(0)$ is true, and $P(k)$ implies $P(s(k))$ for every $k$, then $P(n)$ is true for every $n$. To see this follows from the set form, apply axiom 3 to $A = \{ n \in \mathbb{N} \mid P(n) \}$. The image to keep in mind is a line of dominoes: the first falls, and each knocks over the next, so all of them fall.

## Why each axiom is needed

A good way to understand axioms is to see what goes wrong without them. Each structure below has an element $0$ and a function $s$, and satisfies all the axioms but one.

- A clock: $\{0, 1, \ldots, 11\}$ with $s(n) = n + 1$ for $n < 11$ and $s(11) = 0$. The successor is injective and induction holds, but $0$ is a successor. Numbers loop back.
- A "$\rho$" shape: $\{0, 1, 2\}$ with $s(0) = 1$, $s(1) = 2$, $s(2) = 1$. Here $0$ is not a successor and induction holds, but $s(0) = s(2)$ with $0 \ne 2$. Two chains merge.
- Extra junk: $\mathbb{N}$ together with two extra points $a, b$, where $s(a) = b$ and $s(b) = a$. Axioms 1 and 2 hold, but the set $\mathbb{N}$ (without $a, b$) contains $0$ and is closed under $s$ without being everything. Induction is what says that every number is reached from $0$ by finitely many steps.

## First consequences

**Theorem.** Every natural number is either $0$ or a successor.

**Proof.** Let $A = \{0\} \cup \{ s(m) \mid m \in \mathbb{N} \}$. Then $0 \in A$, and for any $n$, $s(n) \in A$ by construction. By induction $A = \mathbb{N}$.

Combined with injectivity, each $n \ne 0$ has exactly one *predecessor* $m$ with $s(m) = n$. This is what justifies splitting a proof into the cases "$n = 0$" and "$n = s(m)$".

**Theorem.** $s(n) \ne n$ for every $n \in \mathbb{N}$.

**Proof.** By induction on $n$. Base case: $s(0) \ne 0$ since $0$ is not a successor. Induction step: suppose $s(k) \ne k$. If $s(s(k)) = s(k)$, injectivity would give $s(k) = k$, contradicting the induction hypothesis.

This short proof uses all three axioms, and the same pattern shows that any two different numerals are different, for example $1 \ne 2$: from $s(0) = s(1)$ injectivity gives $0 = 1 = s(0)$, and $0$ is not a successor.

## Defining arithmetic by recursion

**Definition.** *Addition* is defined by recursion on the second argument:
$$m + 0 = m, \qquad m + s(n) = s(m + n).$$
*Multiplication* is defined the same way, using addition:
$$m \cdot 0 = 0, \qquad m \cdot s(n) = m \cdot n + m.$$

These equations determine $m + n$ for every $n$, because every $n$ is reached from $0$ by repeated successors. (That a recursive definition like this really produces a unique function is the *recursion theorem*, which is proved from the axioms.) For example
$$2 + 2 = 2 + s(1) = s(2 + 1) = s(2 + s(0)) = s(s(2 + 0)) = s(s(2)) = 4.$$

Notice what we *don't* know yet: nothing in the definition says $0 + n = n$, or that $m + n = n + m$. These have to be proved, and induction is how.

## Proving the laws

**Theorem.** For all $m, n \in \mathbb{N}$:

1. $0 + n = n$;
2. $s(m) + n = s(m + n)$;
3. $m + n = n + m$;
4. if $m + n = m + k$ then $n = k$.

**Proof.** (1) By induction on $n$. $0 + 0 = 0$ by definition, and if $0 + k = k$ then $0 + s(k) = s(0 + k) = s(k)$.

(2) By induction on $n$. $s(m) + 0 = s(m) = s(m + 0)$. If $s(m) + k = s(m + k)$, then
$$s(m) + s(k) = s(s(m) + k) = s(s(m + k)) = s(m + s(k)).$$

(3) By induction on $n$. The base case $m + 0 = m = 0 + m$ is the definition and (1). If $m + k = k + m$, then
$$m + s(k) = s(m + k) = s(k + m) = s(k) + m,$$
using the definition, the induction hypothesis, and (2).

(4) By induction on $m$. If $0 + n = 0 + k$ then $n = k$ by (1). If the claim holds for $j$ and $s(j) + n = s(j) + k$, then by (2), $s(j + n) = s(j + k)$; injectivity gives $j + n = j + k$, and the induction hypothesis gives $n = k$.

Two lessons hide in these proofs. First, *induct on the variable the definition recurses on*: the definition of $+$ tells you about $m + s(k)$, so inducting on the second argument lets you unfold it. Second, *prove helper lemmas*: commutativity needs (1) and (2), which describe how $+$ treats its first argument, before the main induction goes through.

Associativity, the distributive law, commutativity of multiplication and the rest are proved in exactly the same style. Once they are, we are entitled to all the algebra we have been using, which is why later worlds let you use `ring` freely.

## Common mistakes

- Assuming a law while proving it, for example using $0 + n = n$ in the base case of a proof of $0 + n = n$. Every step must come from a definition, an axiom, or something already proved.
- Inducting on the wrong variable, and then finding that neither defining equation applies.
- Forgetting the base case. The step "$P(k) \Rightarrow P(s(k))$" alone proves nothing. It holds for the false statement "$n = s(n)$": if $k = s(k)$, applying $s$ to both sides gives $s(k) = s(s(k))$.
- Fixing a variable that the induction hypothesis needs to vary. Here cancellation works with $n$ and $k$ fixed, but some proofs need "for all $k$" inside the statement being proved.

## Try on paper

1. Prove that addition is associative: $(l + m) + n = l + (m + n)$, by induction on $n$.
2. Prove $m \cdot 1 = m$ and $0 \cdot n = 0$ for all $m, n$.
3. Prove that if $m + n = 0$ then $m = 0$ and $n = 0$.
4. Prove the distributive law $l \cdot (m + n) = l \cdot m + l \cdot n$.
5. Find a structure (a set, an element $0$, a function $s$) where $0$ is not a successor and induction holds, but $s$ is not injective, different from the one above.
6. Define exponentiation by $m^0 = 1$ and $m^{s(n)} = m^n \cdot m$. Compute $2^3$ from the definitions, then prove $m^{a + b} = m^a \cdot m^b$.
