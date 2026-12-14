## Four number systems

Most of this book is about numbers, so it pays to be precise about which numbers we mean. There are four standard *number sets* (Book, Definition 0.19):

- $\mathbb{N}$, the *natural numbers* $0, 1, 2, 3, \ldots$ (the book counts $0$ as natural, Definition 0.6, and so does Lean);
- $\mathbb{Z}$, the *integers* $\ldots, -2, -1, 0, 1, 2, \ldots$ (Definition 0.8);
- $\mathbb{Q}$, the *rational numbers*;
- $\mathbb{R}$, the *real numbers*, all points of the number line.

Each sits inside the next: $\mathbb{N} \subseteq \mathbb{Z} \subseteq \mathbb{Q} \subseteq \mathbb{R}$. What distinguishes them is which equations you can solve. In $\mathbb{N}$ you cannot solve $x + 3 = 1$; in $\mathbb{Z}$ you can, but not $2x = 1$; in $\mathbb{Q}$ you can, but not $x^2 = 2$. So the same statement can be true in one system and false in another, and a proof must know where its variables live.

**Definition.** A real number $x$ is *rational* if $x = \frac{a}{b}$ for some integers $a, b$ with $b \ne 0$ (Book, Definition 0.15). A real number that is not rational is *irrational* (Definition 0.48).

A rational number has many representations: $\frac{1}{2} = \frac{2}{4} = \frac{-3}{-6}$. A proof that starts "let $x = \frac{a}{b}$" may choose any one of them, which is exactly the freedom the proof that $\sqrt 2$ is irrational exploits.

**Theorem (closure; Book, Theorem 0.16).** If $x$ and $y$ are rational, then so are $x + y$, $x - y$ and $xy$, and so is $\frac{x}{y}$ when $y \ne 0$.

**Proof.** Write $x = \frac{a}{b}$ and $y = \frac{c}{d}$ with $b, d \ne 0$. Then $x + y = \frac{ad + bc}{bd}$, a ratio of integers with $bd \ne 0$ because a product of non-zero integers is non-zero. The other cases are the same kind of calculation.

Closure has a useful consequence: if $x$ is irrational and $q$ is rational, then $x + q$ is irrational (Proposition 1.1.37). For if $x + q = r$ with $r$ rational, then $x = r - q$ would be rational.

## Divisibility

**Definition.** For integers $a$ and $b$, *$a$ divides $b$*, written $a \mid b$, if $b = ka$ for some integer $k$ (Book, Definition 0.36). We also say $b$ is a *multiple* of $a$, or $a$ is a *divisor* or *factor* of $b$.

Notice that the definition uses multiplication, not division. So $a \mid b$ makes sense even when $a = 0$: $0 \mid 0$ is true (take $k = 0$), while $0 \mid 5$ is false. And $a \mid 0$ for every $a$.

The definition is an existential statement, so every divisibility proof has the same two moves. To *use* $a \mid b$, name the $k$ with $b = ka$. To *prove* $a \mid c$, produce an integer $m$ and check $c = ma$.

**Theorem (transitivity; Book, Proposition 0.39).** If $a \mid b$ and $b \mid c$, then $a \mid c$.

**Proof.** Write $b = ka$ and $c = lb$. Then $c = l(ka) = (lk)a$, and $lk$ is an integer.

In the same way, if $d \mid a$ and $d \mid b$, then $d \mid au + bv$ for all integers $u, v$ (Exercise 0.40): write $a = kd$, $b = ld$, and $au + bv = (ku + lv)d$.

**Theorem (division theorem; Book, Theorem 0.42).** For integers $a$ and $b$ with $b \ne 0$ there are *unique* integers $q$ and $r$ with $a = qb + r$ and $0 \le r < |b|$.

The number $r$ is the *remainder* of $a$ on division by $b$, and $b \mid a$ exactly when $r = 0$. The uniqueness is what makes remainders useful: to show $3 \nmid 100$, note $100 = 33 \cdot 3 + 1$, so the remainder is $1$, not $0$. Remainders are never negative: $-7 = (-4) \cdot 2 + 1$, so $-7$ leaves remainder $1$ on division by $2$.

## Even and odd

The book defines an integer to be *even* if $2$ divides it, and *odd* otherwise (Definition 0.41). By the division theorem with $b = 2$, every integer is $2k$ or $2k + 1$, and not both, so $n$ is odd exactly when $n = 2k + 1$ for some integer $k$ (Proposition 1.1.40). The second form is the one you compute with.

**Example.** If $m$ and $n$ are odd, then $mn$ is odd. Write $m = 2k + 1$ and $n = 2l + 1$, with *different* letters, since $m$ and $n$ need not be equal. Then
$$mn = 4kl + 2k + 2l + 1 = 2(2kl + k + l) + 1.$$
The only creative step was spotting the bracket.

**Example.** For every integer $n$, $n^2 + n$ is even. Split into cases. If $n = 2k$, then $n^2 + n = 2(2k^2 + k)$. If $n = 2k + 1$, then $n^2 + n = (2k+1)(2k+2) = 2(2k+1)(k+1)$. Either way it is twice an integer.

**Example.** If $n^2$ is even, then $n$ is even. Proving this directly is awkward, but its contrapositive is the first example: if $n$ is odd, then $n^2 = n \cdot n$ is odd. This is the key step towards the irrationality of $\sqrt 2$: from $a^2 = 2b^2$ you get $a$ even, say $a = 2c$; then $4c^2 = 2b^2$, so $b^2 = 2c^2$ and $b$ is even too. A fraction $\frac{a}{b} = \sqrt 2$ could therefore always be halved, and positive integers cannot be halved forever. The book assumes this fact for now (Assumption 0.49) and proves it in Proposition 4.3.12.

## Inequalities

Inequalities between real numbers obey a few rules, and every manipulation should be justified by one of them:

- you may add the same number to both sides, and add two inequalities: $a < b$ and $c \le d$ give $a + c < b + d$;
- you may multiply both sides by a *positive* number; multiplying by a negative number *reverses* the inequality;
- inequalities chain: $a \le b$ and $b < c$ give $a < c$;
- every square is non-negative: $x^2 \ge 0$.

The last rule is the source of almost every non-obvious inequality. For instance $(x - y)^2 \ge 0$ expands to
$$x^2 + y^2 \ge 2xy,$$
and putting $x = \sqrt a$, $y = \sqrt b$ for $a, b \ge 0$ gives $\frac{a + b}{2} \ge \sqrt{ab}$: the arithmetic mean is at least the geometric mean.

**Example.** If $0 < a < b$, then $a^2 < b^2$. Multiply $a < b$ by the positive number $a$ to get $a^2 < ab$, and by the positive number $b$ to get $ab < b^2$; then chain.

**Careful.** Several tempting moves are not allowed.

- You may not subtract or divide inequalities: $1 < 3$ and $0 < 3$, but $1 - 0 < 3 - 3$ is false.
- Multiplying by a variable needs its sign. From $x < 1$ you cannot conclude $x^2 < x$ unless you know $x > 0$.
- Checking examples proves nothing about all $n$; one counterexample disproves a "for all".
- $a \mid b$ is a statement (true or false), while $\frac{b}{a}$ is a number. Write "$3 \mid 12$", never "$3 \mid 12 = 4$".
- In $\mathbb{N}$ there are no negative numbers. Lean makes subtraction on $\mathbb{N}$ stop at zero, so

```lean
example : (3 : ℕ) - 5 = 0 := rfl
```

> When a statement involves subtraction, work in $\mathbb{Z}$ or $\mathbb{R}$ unless you mean this.

## Try on paper

1. Show that $3 \nmid 100$ directly from the definition, without the division theorem: suppose $100 = 3k$ and find a contradiction.
2. Prove that if $a \mid b$ and $a \mid c$, then $a \mid 5b - 2c$.
3. Prove that every perfect square leaves remainder $0$ or $1$ on division by $4$. Deduce that no integer of the form $4n + 3$ is a sum of two squares.
4. Prove that $n^3 - n$ is divisible by $3$ for every integer $n$. (Use the three possible remainders.)
5. Prove that $x + \frac{1}{x} \ge 2$ for every real $x > 0$. When does equality hold?
6. Let $r \ne 0$ be rational and $a$ irrational. Prove that $ra$ is irrational. Is the same true when $r = 0$?
