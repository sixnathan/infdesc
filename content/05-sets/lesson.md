## The idea

A *set* is a collection of objects, its *elements*, and we write $x \in X$ for "$x$ is an element of $X$". Everything about a set is determined by one question: which objects are in it? A set has no order and no repetitions, so $\{1, 2\}$, $\{2, 1\}$ and $\{1, 1, 2\}$ are the same set.

The important shift in this chapter is that $x \in X$ is a *proposition*: it is true or false. So every statement about sets unpacks into a statement of logic about membership, and the proof strategies of Chapter 1 do all the work. Each definition below is worth reading as "what does membership mean here?".

## Universes and set-builder notation

Letting *any* collection be a set leads to trouble. Russell's paradox (Book, Exercise 2.1.1) considers $R = \{X \mid X \notin X\}$, the set of all sets that are not elements of themselves, and asks whether $R \in R$: each answer implies the other. The book's fix is to take sets to be collections of elements of a fixed *universe of discourse* $\mathcal{U}$ (Definition 2.1.2), which is not itself an element of $\mathcal{U}$.

**Definition.** For a property $p(x)$, the set $\{x \mid p(x)\}$ is the set of objects $x$ with $p(x)$, so that $a \in \{x \mid p(x)\}$ exactly when $p(a)$ holds; and $\{x \in X \mid p(x)\}$ means $\{x \mid x \in X \wedge p(x)\}$ (Definition 2.1.4).

For instance $\{n \in \mathbb{Z} \mid 2 \mid n\}$ is the set of even integers, and $5 \in \{x \in \mathbb{R} \mid x^2 > 20\}$ because $25 > 20$.

> In Lean every set has a *type* of possible elements, `Set α`; the type $\alpha$ plays the role of the universe.

## Subsets and equality

**Definition.** $A$ is a *subset* of $B$, written $A \subseteq B$, if every element of $A$ is an element of $B$: $\forall x, (x \in A \Rightarrow x \in B)$ (Book, Definition 2.1.6).

Since this is a universally quantified implication, there is one way to prove it (Strategy 2.1.7): *let $x \in A$ be arbitrary, and prove $x \in B$.* And one way to use it: if $A \subseteq B$ and you know $a \in A$, conclude $a \in B$.

**Theorem.** For all sets $A$, $B$, $C$: $A \subseteq A$, and if $A \subseteq B$ and $B \subseteq C$ then $A \subseteq C$ (Proposition 2.1.12).

**Proof.** For the first, an element of $A$ is an element of $A$. For the second, let $x \in A$. Then $x \in B$ because $A \subseteq B$, and so $x \in C$ because $B \subseteq C$.

For sets given by properties, subsets are implications: $\{x \mid p(x)\} \subseteq \{x \mid q(x)\}$ holds exactly when $p(x) \Rightarrow q(x)$ for every $x$. So $\{x \mid p(x) \wedge q(x)\} \subseteq \{x \mid p(x)\}$, because $p \wedge q$ implies $p$.

When are two sets equal? Exactly when they have the same elements.

**Theorem (extensionality; Book, Axiom 2.1.14).** $A = B$ if and only if $\forall x, (x \in A \Leftrightarrow x \in B)$; equivalently, $A \subseteq B$ and $B \subseteq A$.

This gives the standard method for proving sets equal, *proof by double containment* (Strategy 2.1.15): prove $A \subseteq B$ by taking an arbitrary element of $A$, then prove $B \subseteq A$ by taking an arbitrary element of $B$. Two separate arguments, each usually short.

**Example.** $\{x \in \mathbb{R} \mid x^2 \le 1\} = [-1, 1]$. ($\subseteq$) If $x^2 \le 1$ and $x > 1$, then multiplying $x > 1$ by the positive $x$ gives $x^2 > x > 1$, a contradiction; similarly $x < -1$ gives $x^2 = (-x)^2 > 1$; so $-1 \le x \le 1$. ($\supseteq$) If $-1 \le x \le 1$, then $|x| \le 1$, so $x^2 = |x| \cdot |x| \le 1$.

## The empty set

**Definition.** A set is *inhabited* if it has an element, and *empty* otherwise (Book, Definition 2.1.19).

To prove a set inhabited, exhibit an element. To prove it empty, suppose it has an element and derive a contradiction (Strategy 2.1.20). By extensionality any two empty sets are equal, since each is vacuously a subset of the other (Theorem 2.1.25), so we may speak of *the* empty set $\varnothing$.

**Example.** $\varnothing \subseteq A$ for every set $A$. We must show: for all $x$, if $x \in \varnothing$ then $x \in A$. The hypothesis $x \in \varnothing$ is never true, so the implication holds *vacuously*. There is nothing to check.

**Example.** $\{x \mid p(x) \wedge \neg p(x)\} = \varnothing$: an element would satisfy both $p(x)$ and $\neg p(x)$.

The book prefers "inhabited" to "non-empty" because "not empty" is a double negative, $\neg\neg\exists x, x \in A$, and proving it suggests an unnecessary proof by contradiction. "Inhabited" asks for a witness.

## Power sets

**Definition.** The *power set* $\mathcal{P}(X)$ of a set $X$ is the set of all subsets of $X$ (Book, Definition 2.1.29). So $U \in \mathcal{P}(X)$ if and only if $U \subseteq X$.

**Example.** $\mathcal{P}(\{1, 2\}) = \{\varnothing, \{1\}, \{2\}, \{1, 2\}\}$. A set with $n$ elements has $2^n$ subsets: each element is either in or out.

Since $\varnothing \subseteq X$ and $X \subseteq X$, both $\varnothing$ and $X$ are always elements of $\mathcal{P}(X)$. That observation proves that $\mathcal{P}(A) = \mathcal{P}(B)$ forces $A = B$: since $A \in \mathcal{P}(A) = \mathcal{P}(B)$, we get $A \subseteq B$, and symmetrically $B \subseteq A$.

## Common mistakes

**Careful.** $\in$ and $\subseteq$ are different relations.

- $1 \in \{1, 2\}$ and $\{1\} \subseteq \{1, 2\}$, but $\{1\} \notin \{1, 2\}$: the elements of $\{1, 2\}$ are numbers, not sets.
- $\varnothing \subseteq X$ always, but $\varnothing \in X$ only if $X$ happens to contain the empty set as an element. $\varnothing$, $\{\varnothing\}$ and $\{\{\varnothing\}\}$ are three different sets: the first has no elements, the others have one each.
- To prove $A \subseteq B$, start with an arbitrary element of $A$, not a particular one. Checking $1, 2, 3$ proves nothing about the rest.
- Double containment needs both directions. Showing $A \subseteq B$ alone does not give $A = B$.

## Try on paper

1. Prove that $\{n \in \mathbb{Z} \mid 6 \mid n\} \subseteq \{n \in \mathbb{Z} \mid 2 \mid n\}$, and show the containment is strict.
2. Prove that $\{x \in \mathbb{R} \mid x^2 - 3x + 2 = 0\} = \{1, 2\}$ by double containment.
3. Write out $\mathcal{P}(\{1, 2, 3\})$, and then $\mathcal{P}(\varnothing)$ and $\mathcal{P}(\mathcal{P}(\varnothing))$.
4. Decide which are true: $\varnothing \in \varnothing$, $\varnothing \subseteq \varnothing$, $\varnothing \in \{\varnothing\}$, $\{\varnothing\} \subseteq \{\{\varnothing\}\}$.
5. Prove that $A \subseteq B$ if and only if $\mathcal{P}(A) \subseteq \mathcal{P}(B)$.
6. Prove that $\{x \in \mathbb{Q} \mid x^2 = 2\}$ is empty, assuming $\sqrt 2$ is irrational.
