## The idea

Every positive integer is built by multiplication from smaller pieces, and the pieces that cannot be broken further are the primes. Two facts make them the atoms of arithmetic: a prime that divides a product divides one of the factors (Euclid's lemma), and every integer greater than $1$ is a product of primes in exactly one way (the fundamental theorem of arithmetic). This section follows the book's Section 7.2, and ends with Euclid's proof that the supply of primes never runs out.

## Primes and composites

**Definition.** A natural number $p$ is *prime* if $p \ge 2$ and the only positive divisors of $p$ are $1$ and $p$. A natural number $n \ge 2$ that is not prime is *composite*: it can be written $n = ab$ with $1 < a, b < n$.

The number $1$ is neither prime nor composite. Excluding it is not fussiness: if $1$ were prime, factorisations would stop being unique ($6 = 2 \cdot 3 = 1 \cdot 2 \cdot 3$).

**Lemma.** Every $n \ge 2$ has a prime divisor. In fact its least divisor $m > 1$ is prime.

**Proof.** The set of divisors of $n$ greater than $1$ contains $n$, so it has a least element $m$. A divisor $d$ of $m$ with $1 < d < m$ would also divide $n$ and be smaller than $m$, which is impossible. So $m$ is prime.

**Theorem (trial division).** If $n \ge 2$ is composite, then $n$ has a prime divisor $p \le \sqrt{n}$.

**Proof.** Write $n = ab$ with $1 < a \le b$. Then $a^2 \le ab = n$, so $a \le \sqrt{n}$, and any prime divisor of $a$ divides $n$ and is at most $a$.

**Example.** To test $221$, try the primes up to $\sqrt{221} < 15$: $2, 3, 5, 7, 11, 13$. The last one works, $221 = 13 \cdot 17$. To show $97$ is prime, it is enough that none of $2, 3, 5, 7$ divides it, since $11^2 > 97$.

## Euclid's lemma

**Theorem (Euclid's lemma).** Let $p$ be prime and $a, b \in \mathbb{Z}$. If $p \mid ab$, then $p \mid a$ or $p \mid b$.

**Proof.** Suppose $p$ does not divide $a$. The positive divisors of $p$ are $1$ and $p$, and $p$ is not a common divisor, so $\gcd(p, a) = 1$. By Bézout's lemma $1 = px + ay$ for some integers $x, y$. Multiply by $b$: $b = p(bx) + (ab)y$. Both terms are multiples of $p$, so $p \mid b$.

The hypothesis that $p$ is prime is essential: $6 \mid 2 \cdot 3$ but $6$ divides neither factor. By induction on the number of factors, if $p \mid a_1 a_2 \cdots a_k$ then $p$ divides some $a_i$; in particular, if $p \mid a^n$ then $p \mid a$.

## Irreducible versus prime

The book distinguishes two properties of an integer $p$ that is not $0$ or $\pm 1$. It is *irreducible* if its only divisors are $\pm 1$ and $\pm p$ (our definition above), and *prime* if $p \mid ab$ always forces $p \mid a$ or $p \mid b$ (Euclid's property). Euclid's lemma says irreducible implies prime. The converse also holds: if $p = mk$ then $p \mid mk$, so $p$ divides $m$ or $k$; say $p \mid m$; since also $m \mid p$, $m = \pm p$ and $k = \pm 1$. So in $\mathbb{Z}$ the two notions coincide.

> In other number systems they can differ. Among numbers $a + b\sqrt{-5}$, $6 = 2 \cdot 3 = (1 + \sqrt{-5})(1 - \sqrt{-5})$, and $2$ is irreducible there but not prime.

## The fundamental theorem of arithmetic

**Theorem.** Every integer $n \ge 1$ can be written as a product of primes $n = p_1 p_2 \cdots p_k$ (with $k = 0$, the empty product, for $n = 1$). This expression is unique up to the order of the factors.

**Proof of existence.** Strong induction on $n$. For $n = 1$ use the empty product. For $n > 1$, take a prime divisor $p$ and write $n = pm$. Since $p \ge 2$, $1 \le m < n$, so $m$ is a product of primes by the induction hypothesis, and then so is $n = pm$.

**Proof of uniqueness.** Suppose $p_1 \cdots p_k = q_1 \cdots q_l$, all primes. Then $p_1$ divides the product of the $q_j$, so by Euclid's lemma it divides some $q_j$; as $q_j$ is prime and $p_1 \ne 1$, $p_1 = q_j$. Cancel it from both sides and repeat (formally, induct on $k$). When one side runs out, so does the other, since a product of primes equal to $1$ must be empty.

Collecting equal primes gives the *canonical form* $n = p_1^{e_1} \cdots p_r^{e_r}$ with $p_1 < \cdots < p_r$. It makes many questions transparent: $d \mid n$ exactly when every exponent of $d$ is at most the matching exponent of $n$, and the gcd takes the minimum of the exponents.

**Example.** $360 = 2^3 \cdot 3^2 \cdot 5$ and $84 = 2^2 \cdot 3 \cdot 7$, so $\gcd(360, 84) = 2^2 \cdot 3 = 12$, and $360$ has $(3 + 1)(2 + 1)(1 + 1) = 24$ positive divisors.

## There are infinitely many primes

**Theorem (Euclid).** For every $n \in \mathbb{N}$ there is a prime $p > n$.

**Proof.** The number $n! + 1$ is at least $2$, so it has a prime divisor $p$. Suppose for contradiction that $p \le n$. Then $p$ is one of the factors $1, 2, \ldots, n$ of $n!$, so $p \mid n!$. Since $p$ also divides $n! + 1$, it divides the difference, $1$. But no prime divides $1$. Hence $p > n$.

**Careful.** The proof does not claim that $n! + 1$ is prime, only that its prime factors are large. For example $5! + 1 = 121 = 11^2$, and $2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 + 1 = 30031 = 59 \cdot 509$.

The primes thin out, though: the prime number theorem says that roughly $\frac{n}{\ln n}$ of the numbers up to $n$ are prime.

## Common mistakes

**Careful.** $1$ is not prime, and neither is $0$. Statements such as "$p \ge 2$" are part of the definition, and proofs often need them (for instance to know that $p \nmid 1$).

**Careful.** In trial division you stop at $\sqrt{n}$, not at $\frac{n}{2}$; and you only need to try primes.

**Careful.** "Unique factorisation" means unique up to order. $12 = 2 \cdot 2 \cdot 3 = 3 \cdot 2 \cdot 2$ is the same factorisation.

**Careful.** Euclid's lemma needs a prime. For composite $n$, use the coprime version from the previous world: $n \mid ab$ and $\gcd(n, a) = 1$ give $n \mid b$.

In Lean, a factorisation is a list of primes whose product is $n$:

```lean
∃ l : List ℕ, (∀ p ∈ l, Nat.Prime p) ∧ l.prod = n
```

## Try on paper

1. Decide whether $391$ and $401$ are prime.
2. Prove that if $p$ is prime and $p \mid a^2$, then $p^2 \mid a^2$.
3. Use Euclid's lemma to prove that $\sqrt{2}$ is irrational.
4. Find $\gcd(360, 84)$ and $\operatorname{lcm}(360, 84)$ from the prime factorisations, and explain why the method works.
5. Show that for every $n \ge 1$ there are $n$ consecutive composite numbers. (Look at $(n+1)! + 2, \ldots, (n+1)! + (n+1)$.)
6. Prove that there are infinitely many primes that leave remainder $3$ on division by $4$.
