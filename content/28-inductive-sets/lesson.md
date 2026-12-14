## The idea

The natural numbers can be described as follows: $0$ is a natural number; if $n$ is a natural number, so is $n + 1$; and nothing else is. Ordinary induction is exactly the statement that "nothing else": a property that holds at $0$ and survives the step $n \mapsto n + 1$ reaches every natural number.

That description is a template. Replace "$0$" by any collection of starting elements and "$n \mapsto n + 1$" by any collection of building rules, and you get an *inductively defined set* (Book, Section 12.2). Binary trees, lists, formulas of logic, arithmetic expressions and programs are all of this kind. For each one you get, for free, a way to define functions (*structural recursion*) and a way to prove theorems (*structural induction*). This world makes both routine.

## Inductive definitions

**Definition.** An *inductively defined set* $S$ is given by a list of *constructors*: rules, each taking some number of elements of $S$ (and possibly other data) and producing an element of $S$. Then $S$ is the smallest set closed under the constructors: every element of $S$ is built by finitely many applications of them.

**Example.** The set $\mathbb{T}$ of *binary trees* has two constructors: $\mathrm{leaf} \in \mathbb{T}$, and if $l, r \in \mathbb{T}$ then $\mathrm{node}(l, r) \in \mathbb{T}$. So $\mathrm{node}(\mathrm{leaf}, \mathrm{node}(\mathrm{leaf}, \mathrm{leaf}))$ is a tree: a root whose left child is a leaf and whose right child is a node with two leaves.

**Example.** For a set $A$, the set of *lists* over $A$ has constructors $\mathrm{nil}$ (the empty list) and $\mathrm{cons}(x, u)$ for $x \in A$ and a list $u$ (the list with first entry $x$ followed by $u$). The list $1, 2, 3$ is $\mathrm{cons}(1, \mathrm{cons}(2, \mathrm{cons}(3, \mathrm{nil})))$.

The constructions we use are *free*: different constructors never produce the same element, and each constructor is injective. So $\mathrm{node}(l, r) \ne \mathrm{leaf}$, and $\mathrm{node}(l, r) = \mathrm{node}(l', r')$ only if $l = l'$ and $r = r'$. Every element is therefore built in exactly one way, which is what makes the definitions below unambiguous. In Lean, an inductive type is exactly this:

```
inductive BTree where
  | leaf : BTree
  | node : BTree → BTree → BTree
```

## Structural recursion

To define a function on an inductive set, give one equation per constructor. The right-hand side may use the function's values on the *arguments* of the constructor, which are smaller pieces of the same element.

**Example.** On trees:
$$\mathrm{leaves}(\mathrm{leaf}) = 1, \qquad \mathrm{leaves}(\mathrm{node}(l, r)) = \mathrm{leaves}(l) + \mathrm{leaves}(r),$$
$$\mathrm{nodes}(\mathrm{leaf}) = 0, \qquad \mathrm{nodes}(\mathrm{node}(l, r)) = \mathrm{nodes}(l) + \mathrm{nodes}(r) + 1,$$
$$\mathrm{height}(\mathrm{leaf}) = 0, \qquad \mathrm{height}(\mathrm{node}(l, r)) = \max(\mathrm{height}(l), \mathrm{height}(r)) + 1.$$
On lists, writing $u ⧺ v$ for $u$ followed by $v$ and $[x]$ for $\mathrm{cons}(x, \mathrm{nil})$:
$$\mathrm{nil} ⧺ v = v, \qquad \mathrm{cons}(x, u) ⧺ v = \mathrm{cons}(x, u ⧺ v),$$
$$\mathrm{rev}(\mathrm{nil}) = \mathrm{nil}, \qquad \mathrm{rev}(\mathrm{cons}(x, u)) = \mathrm{rev}(u) ⧺ [x].$$

Such a definition determines a unique function: since each element is built in exactly one way, there is exactly one equation to apply, and the recursion is on strictly smaller pieces, so it terminates. Computing with it is just unfolding: $\mathrm{leaves}(\mathrm{node}(\mathrm{leaf}, \mathrm{leaf})) = 1 + 1 = 2$.

## Structural induction

**Theorem.** (Structural induction for trees.) Let $P(t)$ be a property of trees. Suppose $P(\mathrm{leaf})$ holds, and that for all trees $l, r$, if $P(l)$ and $P(r)$ then $P(\mathrm{node}(l, r))$. Then $P(t)$ holds for every tree $t$.

**Proof.** The set $\{t \in \mathbb{T} : P(t)\}$ contains $\mathrm{leaf}$ and is closed under $\mathrm{node}$. Since $\mathbb{T}$ is the smallest such set, it is contained in this one.

The same holds for any inductive set: one case per constructor, with one induction hypothesis for each argument that belongs to the set being defined. For lists, $\mathrm{cons}(x, u)$ gets a hypothesis about $u$ but none about $x$, which is just an element of $A$. For $\mathbb{N}$, with constructors $0$ and $n \mapsto n + 1$, structural induction is ordinary induction.

**Example.** Every tree has one more leaf than node. A leaf has $1 = 0 + 1$. If $l$ and $r$ satisfy the claim, then
$$\mathrm{leaves}(\mathrm{node}(l, r)) = (\mathrm{nodes}(l) + 1) + (\mathrm{nodes}(r) + 1) = \mathrm{nodes}(\mathrm{node}(l, r)) + 1.$$

**Example.** A tree of height $h$ has fewer than $2^h$ nodes: $\mathrm{nodes}(t) + 1 \le 2^{\mathrm{height}(t)}$. For a node with $m = \max(\mathrm{height}(l), \mathrm{height}(r))$, the two hypotheses give $\mathrm{nodes}(t) + 1 \le 2^{\mathrm{height}(l)} + 2^{\mathrm{height}(r)} \le 2^m + 2^m = 2^{m+1}$. This is why a balanced tree holding $n$ items has height only about $\log_2 n$.

**Example.** $\mathrm{rev}(\mathrm{rev}(u)) = u$. In the $\mathrm{cons}(x, w)$ case we must simplify $\mathrm{rev}(\mathrm{rev}(w) ⧺ [x])$, and the induction hypothesis says nothing about reversing an append. So first prove a lemma, $\mathrm{rev}(u ⧺ v) = \mathrm{rev}(v) ⧺ \mathrm{rev}(u)$, itself by induction on $u$, which needs $u ⧺ \mathrm{nil} = u$ and associativity of $⧺$. Then
$$\mathrm{rev}(\mathrm{rev}(w) ⧺ [x]) = \mathrm{rev}([x]) ⧺ \mathrm{rev}(\mathrm{rev}(w)) = [x] ⧺ w = \mathrm{cons}(x, w).$$
Building a chain of lemmas like this is the normal shape of structural induction.

## Choosing the induction

Induct on the variable the functions recurse on. Append recurses on its *first* argument, so the defining equations simplify $\mathrm{cons}(x, u) ⧺ v$ but not $u ⧺ \mathrm{cons}(x, v)$. To prove $(u ⧺ v) ⧺ w = u ⧺ (v ⧺ w)$, induct on $u$ and the equations do the rest; induct on $v$ and you get stuck. When the inductive step needs the hypothesis for a *different* value of another variable, state the claim for all values of that variable before inducting.

## Common mistakes

**Careful.** In the node case there are *two* induction hypotheses, one for each subtree, and you may use both. You may not assume the claim for $\mathrm{node}(l, r)$ itself, nor for trees that are not among its immediate subtrees.

**Careful.** Not every set of equations defines a function. $f(\mathrm{node}(l, r)) = f(\mathrm{node}(r, l))$ refers to an element that is no smaller, and determines nothing.

**Careful.** $\mathrm{cons}(x, u)$ puts $x$ at the *front* of $u$. Putting $x$ at the back is $u ⧺ [x]$, which is not a constructor, so no defining equation simplifies $\mathrm{rev}(u ⧺ [x])$; that is why the lemma about reversing an append is needed.

## Try on paper

1. Draw the tree $t = \mathrm{node}(\mathrm{node}(\mathrm{leaf}, \mathrm{leaf}), \mathrm{leaf})$ and compute $\mathrm{leaves}(t)$, $\mathrm{nodes}(t)$, $\mathrm{height}(t)$ and $\mathrm{mirror}(t)$.
2. Prove $\mathrm{height}(\mathrm{mirror}(t)) = \mathrm{height}(t)$ for every tree $t$.
3. Prove $\mathrm{leaves}(t) \le 2^{\mathrm{height}(t)}$ for every tree $t$.
4. Define $\mathrm{map}_f$ on lists by $\mathrm{map}_f(\mathrm{nil}) = \mathrm{nil}$ and $\mathrm{map}_f(\mathrm{cons}(x, u)) = \mathrm{cons}(f(x), \mathrm{map}_f(u))$. Prove $\mathrm{map}_f(u ⧺ v) = \mathrm{map}_f(u) ⧺ \mathrm{map}_f(v)$.
5. Let $S \subseteq \mathbb{Z}$ be the smallest set with $0 \in S$ that is closed under $n \mapsto n + 2$ and $n \mapsto n - 2$. Prove that $S$ is the set of even integers.
6. Define $\mathrm{ra}(\mathrm{nil}, a) = a$ and $\mathrm{ra}(\mathrm{cons}(x, u), a) = \mathrm{ra}(u, \mathrm{cons}(x, a))$. Prove $\mathrm{ra}(u, a) = \mathrm{rev}(u) ⧺ a$ for all lists $u$ and $a$. Why must the claim be stated for all $a$ before inducting on $u$?
