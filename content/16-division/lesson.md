## The idea

Number theory studies the integers through one relation: when does one integer go into another a whole number of times? Answering that question carefully leads to the division theorem, to greatest common divisors, to the Euclidean algorithm and finally to Bézout's lemma, which decides exactly which equations $ax + by = c$ have integer solutions. This section follows the book's Section 7.1.

## Divisibility

**Definition.** Let $a, b \in \mathbb{Z}$. We say $a$ *divides* $b$, and write $a \mid b$, if $b = ak$ for some integer $k$. We also say $a$ is a *divisor* (or factor) of $b$, and $b$ is a *multiple* of $a$.

So $a \mid b$ is an existence statement: to prove it you exhibit $k$; to use it you name $k$. Check for yourself: $1 \mid b$ and $b \mid b$; every integer divides $0$; and $0$ divides only $0$. Signs do not matter: $-3 \mid 6$, and $a \mid b$ exactly when $|a| \mid |b|$.

**Theorem.** Let $a, b, c, x, y \in \mathbb{Z}$.
1. If $a \mid b$ and $b \mid c$, then $a \mid c$.
2. If $a \mid b$ and $a \mid c$, then $a \mid bx + cy$.
3. If $a, b \in \mathbb{N}$, $a \mid b$ and $b > 0$, then $a \le b$. Hence two natural numbers that divide each other are equal.

**Proof.** For (2), write $b = ak$ and $c = al$. Then $bx + cy = a(kx + ly)$, a multiple of $a$. Part (1) is similar. For (3), write $b = ak$ with $k \in \mathbb{N}$; since $b > 0$ we have $k \ne 0$, so $k \ge 1$ and $a \le ak = b$.

Part (2) is the workhorse of the whole chapter: a common divisor of $b$ and $c$ divides every *integer linear combination* $bx + cy$, in particular $b + c$ and $b - c$.

## The division theorem

**Theorem (division theorem).** Let $a, b \in \mathbb{Z}$ with $b > 0$. There are unique integers $q$ and $r$ with $a = qb + r$ and $0 \le r < b$.

We call $q$ the *quotient* and $r$ the *remainder*. For $a \ge 0$, existence follows by induction on $a$: $0 = 0 \cdot b + 0$, and if $a = qb + r$ then $a + 1 = qb + (r + 1)$, which is fine unless $r + 1 = b$, in which case $a + 1 = (q + 1)b + 0$. Uniqueness: if $qb + r = q'b + r'$ with both remainders in $[0, b)$, then $b \mid r - r'$ while $|r - r'| < b$, which forces $r = r'$ and then $q = q'$.

Divisibility is then a remainder question: for $b > 0$, $b \mid a$ exactly when the remainder of $a$ on division by $b$ is $0$.

## Greatest common divisors

**Definition.** Let $a, b \in \mathbb{Z}$. A *greatest common divisor* of $a$ and $b$ is an integer $d \ge 0$ such that $d \mid a$, $d \mid b$, and every common divisor of $a$ and $b$ divides $d$. It exists and is unique; we write it $\gcd(a, b)$. When $a$ and $b$ are not both $0$, it is also the largest common divisor in the usual sense. If $\gcd(a, b) = 1$ we say $a$ and $b$ are *coprime*.

Notice the shape of the definition: "greatest" is measured by divisibility, not by size. That makes gcd facts easy to prove by antisymmetry: to show $d = e$, show $d \mid e$ and $e \mid d$.

**Lemma (Euclidean step).** For all integers $a, b, q$, $\gcd(a, b) = \gcd(a - qb, b)$.

**Proof.** If $d$ divides $a$ and $b$, then $d$ divides the combination $a - qb$. Conversely if $d$ divides $a - qb$ and $b$, it divides $(a - qb) + qb = a$. So both pairs have exactly the same common divisors, hence the same gcd.

The *Euclidean algorithm* applies this step with $q$ the quotient, replacing the larger number by its remainder until a remainder $0$ appears; since $\gcd(d, 0) = d$, the last nonzero remainder is the gcd.

**Example.** Find $\gcd(1071, 462)$.
$$1071 = 2 \cdot 462 + 147, \quad 462 = 3 \cdot 147 + 21, \quad 147 = 7 \cdot 21 + 0.$$
So $\gcd(1071, 462) = \gcd(462, 147) = \gcd(147, 21) = \gcd(21, 0) = 21$.

## Bézout's lemma

**Theorem (Bézout's lemma).** For all $a, b \in \mathbb{Z}$ there are integers $x, y$ with $\gcd(a, b) = ax + by$.

**Proof.** Run the Euclidean algorithm backwards. Formally, use strong induction on $a \ge 0$, for all $b$ at once. If $a = 0$, then $\gcd(0, b) = |b|$ is $0 \cdot a \pm b$. If $a > 0$, divide: $b = qa + r$ with $0 \le r < a$. By induction, $\gcd(r, a) = rx + ay$ for some $x, y$. The Euclidean step says $\gcd(a, b) = \gcd(r, a)$, and substituting $r = b - qa$ gives $\gcd(a, b) = a(y - qx) + bx$.

**Example.** Back-substituting the computation above:
$$21 = 462 - 3 \cdot 147 = 462 - 3(1071 - 2 \cdot 462) = 7 \cdot 462 - 3 \cdot 1071.$$

Three consequences are used constantly:
- A common divisor of $a$ and $b$ divides $\gcd(a, b)$, and $\gcd(a, b)$ is the least positive value of $ax + by$ (when $a, b$ are not both $0$).
- $a$ and $b$ are coprime if and only if $ax + by = 1$ for some integers $x, y$.
- If $a \mid bc$ and $\gcd(a, b) = 1$, then $a \mid c$. For $1 = ax + by$ gives $c = a(cx) + (bc)y$, and $a$ divides both terms.

The *least common multiple* $\operatorname{lcm}(a, b)$ mirrors the gcd: it is a common multiple that divides every common multiple. For $a, b > 0$, $\gcd(a, b) \cdot \operatorname{lcm}(a, b) = ab$.

## Linear Diophantine equations

**Theorem.** Let $a, b, c \in \mathbb{Z}$ and $d = \gcd(a, b)$. The equation $ax + by = c$ has an integer solution if and only if $d \mid c$. If $(x_0, y_0)$ is one solution and $a, b$ are not both $0$, all solutions are
$$x = x_0 + \frac{b}{d} t, \quad y = y_0 - \frac{a}{d} t \quad (t \in \mathbb{Z}).$$

**Proof of the first part.** If $ax + by = c$, then $d$ divides $a$ and $b$, hence $c$. Conversely if $c = dk$, take Bézout's $d = as + bt$ and multiply by $k$.

**Example.** $6x + 9y = 4$ has no solutions, because $\gcd(6, 9) = 3$ does not divide $4$: whatever $x$ and $y$ are, the left side is a multiple of $3$. But $6x + 9y = 12$ does: from $3 = 6 \cdot (-1) + 9 \cdot 1$ we get $x_0 = -4$, $y_0 = 4$, and the general solution $x = -4 + 3t$, $y = 4 - 2t$.

## Common mistakes

**Careful.** $a \mid b$ is a statement, $\frac{b}{a}$ is a number. Writing "$3 \mid 6 = 2$" mixes the two.

**Careful.** Remainders are never negative. Dividing $-7$ by $5$ gives $-7 = (-2) \cdot 5 + 3$, so the remainder is $3$, not $-2$.

**Careful.** Bézout coefficients are not unique ($21 = 58 \cdot 462 - 25 \cdot 1071$ too), and the combinations $ax + by$ are all the multiples of the gcd, not just the gcd.

**Careful.** "If $a \mid bc$ then $a \mid b$ or $a \mid c$" is false in general: $6 \mid 2 \cdot 3$. The coprime cancellation above, and Euclid's lemma for primes in the next world, are the correct versions.

> In Lean `a ∣ b` uses the symbol `∣` (typed `\mid`), not the keyboard bar.

## Try on paper

1. Prove that if $a \mid b$ and $b \mid c$ then $a \mid c$.
2. Show that $\gcd(2n + 1, 3n + 1) = 1$ for every integer $n$.
3. Use the Euclidean algorithm to find $\gcd(391, 299)$, and write it as $391x + 299y$.
4. Find all integer solutions of $14x + 35y = 91$.
5. Prove the uniqueness part of the division theorem in full.
6. Prove that $\gcd(a, b) \cdot \operatorname{lcm}(a, b) = ab$ for all positive integers $a$ and $b$.
