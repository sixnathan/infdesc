## The idea

Weak induction moves one step at a time: to prove $p(k+1)$ you may assume $p(k)$. Often the case
you need is further back. To show that $n \ge 2$ has a prime factor, you split $n = ab$ with
$a, b < n$, and you want to know that $a$ has a prime factor. Nothing tells you $a = n - 1$. To
pay $n$ cents with $4$- and $5$-cent stamps, you reduce to $n - 4$. For the Fibonacci numbers you
need both $n - 1$ and $n - 2$. *Strong induction* (Book, Section 4.3) lets the step use every
smaller case at once.

## The principle

**Theorem (strong induction).** Let $p(n)$ be a statement about natural numbers. Suppose that for
every $n \in \mathbb{N}$:
$$\text{if } p(m) \text{ holds for every } m < n, \text{ then } p(n) \text{ holds.}$$
Then $p(n)$ holds for every $n \in \mathbb{N}$.

The assumption "$p(m)$ for all $m < n$" is the (strong) induction hypothesis. There is no separate
base case in this form: for $n = 0$ there are no $m < 0$, so the hypothesis says nothing and you
must prove $p(0)$ outright. In practice, a proof splits into cases: small values of $n$ checked by
hand (the base cases), and large $n$ where you reduce to something smaller.

**Proof.** Apply weak induction to the stronger statement $q(n)$: "$p(m)$ holds for every $m < n$".
$q(0)$ is vacuously true. If $q(k)$ holds, then by assumption $p(k)$ holds, and together with $q(k)$
that gives $p(m)$ for every $m < k + 1$, which is $q(k+1)$. So $q(n)$ holds for all $n$, and
$p(n)$ follows from $q(n+1)$.

So strong induction is no stronger than weak induction; it only packages a more convenient
hypothesis.

**How many base cases?** If the step for $n$ reaches back to $n - d$, it only makes sense once
$n - d$ is in range. For stamps of $4$ and $5$ cents, starting at $12$, the step "$n$ from $n - 4$"
needs $n - 4 \ge 12$, so $12, 13, 14, 15$ each need a direct check. The rule of thumb: as many base
cases as the step reaches back.

## Worked examples

**Example.** Every amount $n \ge 12$ can be written as $n = 4a + 5b$ with $a, b \in \mathbb{N}$.

We use strong induction on $n$. If $12 \le n \le 15$: $12 = 4 \cdot 3$, $13 = 4 \cdot 2 + 5$,
$14 = 4 + 5 \cdot 2$, $15 = 5 \cdot 3$. If $n \ge 16$, then $12 \le n - 4 < n$, so by the induction
hypothesis $n - 4 = 4a + 5b$, and $n = 4(a+1) + 5b$.

**Example.** Every $n \ge 2$ is divisible by a prime.

Strong induction on $n$. If $n$ is prime, it divides itself. Otherwise $n$ has a divisor $m$ with
$2 \le m < n$. By the induction hypothesis some prime $p$ divides $m$, and since $m \mid n$,
also $p \mid n$. Notice that we have no idea how far back $m$ is; that is why weak induction would
not do.

**Example.** If $F_0 = 0$, $F_1 = 1$ and $F_{n+2} = F_n + F_{n+1}$, then $F_n < 2^n$ for all $n$.

Strong induction on $n$. For $n = 0, 1$: $0 < 1$ and $1 < 2$. For $n = m + 2$, the hypothesis gives
both $F_m < 2^m$ and $F_{m+1} < 2^{m+1}$, so
$$F_{m+2} = F_m + F_{m+1} < 2^m + 2^{m+1} < 2^{m+1} + 2^{m+1} = 2^{m+2}.$$
Two base cases, because the recursion looks back two steps.

## Well-ordering and infinite descent

**Theorem (well-ordering principle).** Every nonempty set $S \subseteq \mathbb{N}$ has a least
element.

**Proof.** Suppose $S$ has no least element. We show by strong induction that $n \notin S$ for every
$n$. Assume no $m < n$ lies in $S$. If $n \in S$, then $n$ would be the least element of $S$, since
nothing smaller is in $S$. So $n \notin S$. Hence $S$ is empty.

The property is special to $\mathbb{N}$: the integers have no least element, and neither does the
set of positive rationals. Well-ordering and strong induction are two faces of one fact, and each
can be proved from the other.

**Theorem (infinite descent).** Let $p(n)$ be a property such that whenever $p(n)$ holds, $p(m)$
holds for some $m < n$. Then $p(n)$ holds for no $n \in \mathbb{N}$.

**Proof.** If some number had property $p$, there would be a least one, $n$, by well-ordering. But
then some $m < n$ has property $p$, contradicting minimality.

The same idea shows there is no infinite strictly decreasing sequence $f(0) > f(1) > f(2) > \dots$
of natural numbers: the set of values of $f$ would be nonempty with no least element. This is
why a process that decreases a natural number at each step must stop, which is how one proves
that algorithms terminate.

**Example.** $\sqrt{2}$ is irrational.

If $\sqrt{2} = a/b$ with $b > 0$, then $a^2 = 2b^2$. We show this equation has no solution with
$b > 0$, by descent on $b$. If $a^2 = 2b^2$, then $a^2$ is even, so $a$ is even (an odd number
$2k+1$ has odd square $4(k^2+k)+1$). Write $a = 2c$. Then $4c^2 = 2b^2$, so $b^2 = 2c^2$. Now $c$ is a
smaller solution: $c > 0$ because $b > 0$, and $c < b$ because $b^2 = 2c^2 > c^2$. So every
solution gives a smaller one, and by descent there is none.

## Common mistakes

**Careful.** Too few base cases. If your step for $n$ uses $p(n-2)$, then it says nothing at
$n = 0$ or $n = 1$, which must be checked separately. A proof that misses them may "prove" a
false statement.

**Careful.** Using the hypothesis outside its range. The induction hypothesis covers $m < n$ and
only within the range where $p$ is claimed: in the stamps example, $p(n-4)$ is available only when
$n - 4 \ge 12$.

**Careful.** Descent needs natural numbers (or another well-ordered set). "Every positive rational
has a smaller positive rational" is true, and does not show that positive rationals do not exist.

> Proving the least counterexample has a smaller counterexample is a proof by strong induction in disguise.

## Try on paper

1. Prove that every amount $n \ge 8$ cents can be paid with $3$- and $5$-cent stamps.
2. Prove that every $n \ge 1$ can be written as a sum of distinct powers of $2$.
3. Prove that $F_n \ge \left(\frac{3}{2}\right)^{n-2}$ for all $n \ge 1$.
4. Prove that $\sqrt{3}$ is irrational, by descent. What goes wrong if you try the same proof for $\sqrt{4}$?
5. Use the well-ordering principle to prove that every $n \ge 2$ is a product of primes.
6. A bar of chocolate has $n$ squares. Each break splits one piece into two. Prove that every way
   of breaking it into single squares uses exactly $n - 1$ breaks.
