## The idea

On a clock, $9 + 5$ is $2$: we only care about remainders on division by $12$. Modular arithmetic makes this precise for any modulus $n$. Numbers with the same remainder are treated as equal, and they add and multiply consistently, so huge computations collapse into small ones. The payoff is a set of classical theorems about primes and powers (Fermat, Euler, Wilson) and the Chinese remainder theorem. This section follows the book's Section 7.3.

## Congruence

**Definition.** Let $n \in \mathbb{Z}$. Integers $a$ and $b$ are *congruent modulo $n$*, written $a \equiv b$ (mod $n$), if $n \mid a - b$.

For $n > 0$ this says exactly that $a$ and $b$ leave the same remainder on division by $n$. (Lean defines it that way, by equal remainders.) For example $38 \equiv 3$ (mod $7$), since $38 - 3 = 35 = 7 \cdot 5$, and $-1 \equiv 6$ (mod $7$).

**Theorem.** Congruence modulo $n$ is an equivalence relation on $\mathbb{Z}$.

**Proof.** Reflexive: $n \mid 0 = a - a$. Symmetric: if $a - b = nk$ then $b - a = n(-k)$. Transitive: if $a - b = nk$ and $b - c = nl$, then $a - c = n(k + l)$.

The equivalence classes are the *congruence classes* $[a] = \{\ldots, a - n, a, a + n, a + 2n, \ldots\}$. For $n > 0$ there are exactly $n$ of them, $[0], [1], \ldots, [n - 1]$, one per remainder. The set of classes is written $\mathbb{Z}/n\mathbb{Z}$.

## Arithmetic with congruences

**Theorem.** If $a \equiv b$ and $c \equiv d$ (mod $n$), then $a + c \equiv b + d$, $ac \equiv bd$, and $a^k \equiv b^k$ for every $k \in \mathbb{N}$ (all mod $n$).

**Proof.** Write $a - b = nk$ and $c - d = nl$. Then $(a + c) - (b + d) = n(k + l)$, and
$$ac - bd = a(c - d) + d(a - b) = n(al + dk).$$
Powers follow by induction on $k$, multiplying the congruence $a^k \equiv b^k$ by $a \equiv b$.

So inside any sum, product or power, a number may be replaced by anything congruent to it. This is also why $[a] + [c] = [a + c]$ and $[a][c] = [ac]$ are well defined on $\mathbb{Z}/n\mathbb{Z}$.

**Example.** The last digit of $7^{100}$ is its remainder mod $10$. Since $7^4 = 2401 \equiv 1$ (mod $10$), we get $7^{100} = (7^4)^{25} \equiv 1^{25} = 1$, so the last digit is $1$.

**Example.** Since $10 \equiv 1$ (mod $9$), every power of $10$ is $\equiv 1$, so a number is congruent to its digit sum mod $9$: $9 \mid 7731$ because $9 \mid 7 + 7 + 3 + 1 = 18$.

## Inverses and cancellation

**Definition.** An integer $u$ is an *inverse of $a$ modulo $n$* if $au \equiv 1$ (mod $n$).

**Theorem.** $a$ has an inverse modulo $n$ if and only if $\gcd(a, n) = 1$.

**Proof.** If $au \equiv 1$, then $au - 1 = nv$, so $au - nv = 1$ and any common divisor of $a$ and $n$ divides $1$. Conversely, Bézout gives $ua + vn = 1$, that is, $au \equiv 1$.

With an inverse you may cancel: if $ax \equiv ay$, multiply by $u$ to get $x \equiv y$. Without one you may not: $2 \cdot 1 \equiv 2 \cdot 4$ (mod $6$) but $1 \not\equiv 4$. If $p$ is prime, every $a$ with $p \nmid a$ has an inverse, so in $\mathbb{Z}/p\mathbb{Z}$ every nonzero class can be divided by, just as in $\mathbb{Q}$.

**Example.** Solve $7x \equiv 3$ (mod $26$). The Euclidean algorithm gives $1 = 3 \cdot 26 - 11 \cdot 7$, so $7 \cdot (-11) \equiv 1$ and $15 \equiv -11$ is an inverse of $7$. Multiply both sides by $15$: $x \equiv 45 \equiv 19$ (mod $26$).

## Fermat's little theorem

**Lemma.** If $p$ is prime and $0 < k < p$, then $p \mid \binom{p}{k}$.

**Proof.** $p! = \binom{p}{k} \cdot k! \cdot (p - k)!$, and $p \mid p!$. By Euclid's lemma $p$ divides one of the three factors. It cannot divide $k!$ or $(p - k)!$, which are products of numbers smaller than $p$. So $p \mid \binom{p}{k}$.

**Lemma (freshman's dream, Book, Lemma 7.3.21).** If $p$ is prime, $(a + b)^p \equiv a^p + b^p$ (mod $p$). By the binomial theorem every other term is a multiple of some $\binom{p}{k}$ with $0 < k < p$.

**Theorem (Fermat's little theorem, Book, Theorem 7.3.22).** If $p$ is prime then $a^p \equiv a$ (mod $p$) for every integer $a$. If moreover $p \nmid a$, then $a^{p-1} \equiv 1$ (mod $p$).

**Proof.** For $a \ge 0$, induct on $a$: $0^p = 0$, and $(a + 1)^p \equiv a^p + 1 \equiv a + 1$ by the freshman's dream and the induction hypothesis. A negative $a$ is congruent to its remainder, which is nonnegative. For the second form, take an inverse $u$ of $a$ and multiply $a^p \equiv a$ by $u$.

**Example.** $3^{100}$ mod $13$: $3^{12} \equiv 1$ and $100 = 8 \cdot 12 + 4$, so $3^{100} \equiv 3^4 = 81 \equiv 3$.

## Euler's theorem

**Definition (Book, Definition 7.3.26).** For $n \ge 1$, *Euler's totient* $\varphi(n)$ is the number of $k$ with $0 \le k < n$ and $\gcd(k, n) = 1$. For instance $\varphi(10) = 4$ (from $1, 3, 7, 9$), and $\varphi(p) = p - 1$ for a prime $p$.

The classes $[k]$ with $\gcd(k, n) = 1$ are exactly those with an inverse, the *units* modulo $n$. There are $\varphi(n)$ of them, and products and inverses of units are units.

**Theorem (Euler, Book, Theorem 7.3.32).** If $\gcd(a, n) = 1$ then $a^{\varphi(n)} \equiv 1$ (mod $n$).

**Proof.** Let $x_1, \ldots, x_m$ be the units, $m = \varphi(n)$, and let $u = [a]$, itself a unit. The map $x \mapsto ux$ sends units to units, and it is a bijection: its inverse is $x \mapsto u^{-1}x$. So $ux_1, \ldots, ux_m$ is the same list in another order, and
$$u^m x_1 \cdots x_m = (ux_1) \cdots (ux_m) = x_1 \cdots x_m.$$
The product $x_1 \cdots x_m$ is a unit, so cancel it: $u^m = 1$.

For prime $n = p$ this is Fermat again. Units mod $10$: $7 \cdot \{1, 3, 7, 9\} = \{7, 1, 9, 3\}$, and indeed $7^4 \equiv 1$ (mod $10$), the fact behind the earlier example.

## Wilson's theorem

**Theorem (Wilson).** An integer $n \ge 2$ is prime if and only if $(n - 1)! \equiv -1$ (mod $n$).

**Proof.** Let $p$ be prime. If $x^2 \equiv 1$ (mod $p$), then $p \mid (x - 1)(x + 1)$, so by Euclid's lemma $x \equiv 1$ or $x \equiv -1$: these are the only classes equal to their own inverse. The other factors among $1, 2, \ldots, p - 1$ split into pairs $\{x, x^{-1}\}$ with $x \ne x^{-1}$, each multiplying to $1$. So $(p - 1)! \equiv 1 \cdot (-1) \cdot 1 = -1$.

Conversely, if $n$ is composite, it has a divisor $m$ with $1 < m < n$. Then $m \mid (n - 1)!$, so $m \nmid (n - 1)! + 1$, so neither does $n$.

**Example.** Modulo $11$: $2 \cdot 6$, $3 \cdot 4$, $5 \cdot 9$ and $7 \cdot 8$ are all $\equiv 1$, so $10! \equiv 1 \cdot 10 \equiv -1$.

## The Chinese remainder theorem

**Theorem.** If $\gcd(m, n) = 1$, the system $x \equiv a$ (mod $m$), $x \equiv b$ (mod $n$) has a solution, and any two solutions are congruent modulo $mn$.

**Proof.** Take Bézout's $um + vn = 1$ and set $x = avn + bum$. Since $vn = 1 - um$, $x = a + m(bu - au) \equiv a$ (mod $m$), and symmetrically $x \equiv b$ (mod $n$). For uniqueness, if $m$ and $n$ both divide $d = y - x$, then $d = d(um + vn) = um \cdot d + vn \cdot d$, and $mn$ divides each term.

**Example.** $x \equiv 3$ (mod $4$), $x \equiv 5$ (mod $9$). From $(-2) \cdot 4 + 1 \cdot 9 = 1$: $x = 3 \cdot 9 + 5 \cdot (-8) = -13 \equiv 23$ (mod $36$). Check: $23 = 5 \cdot 4 + 3 = 2 \cdot 9 + 5$.

## Common mistakes

**Careful.** Do not cancel a factor that shares a divisor with $n$ (the mod $6$ example above).

**Careful.** Exponents do not reduce mod $n$: $10 \equiv 3$ (mod $7$), yet $2^{10} \equiv 2$ and $2^3 \equiv 1$. When $\gcd(a, n) = 1$, exponents reduce mod $\varphi(n)$ instead.

**Careful.** Fermat needs a prime: $5^5 \equiv 5$ (mod $6$), not $1$. The form $a^{p-1} \equiv 1$ also needs $p \nmid a$.

**Careful.** The CRT needs coprime moduli: $x \equiv 0$ (mod $2$) and $x \equiv 1$ (mod $4$) has no solution.

In Lean the book's $38 \equiv 3$ (mod $7$) is written

```lean
(38 : ℤ) ≡ 3 [ZMOD 7]
```

## Try on paper

1. Show that every square is $\equiv 0$ or $1$ (mod $4$), and deduce that no number $\equiv 3$ (mod $4$) is a sum of two squares.
2. Find the last two digits of $3^{2026}$.
3. Prove that if $p$ is prime and $a^p \equiv b^p$ (mod $p$), then $a \equiv b$ (mod $p$).
4. Find the smallest positive $x$ with $x \equiv 1$ (mod $3$), $x \equiv 2$ (mod $5$), $x \equiv 3$ (mod $7$).
5. Show that if $n > 4$ is composite then $n \mid (n - 1)!$.
6. Prove that $2730 \mid n^{13} - n$ for every integer $n$. ($2730 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 13$.)
