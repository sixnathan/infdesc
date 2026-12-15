// What the gym can be filtered by: the story's topics in book order. A problem belongs to every topic
// that has one of its tags. `worlds` are the story worlds that teach the topic. Plain data: also read by
// tools/extract.mjs, which rejects a gym problem that belongs to no topic.
export const TOPICS = [
	{ id: 'logic', title: 'Logic', worlds: 'propositional quantifiers equivalence', tags: 'logic quantifiers negation contradiction cases equivalence' },
	{ id: 'sets', title: 'Sets', worlds: 'sets set-operations', tags: 'sets powerset indexed-families' },
	{ id: 'functions', title: 'Functions', worlds: 'functions', tags: 'functions images preimages composition functional-equations fixed-points iteration' },
	{ id: 'injections', title: 'Injections & bijections', worlds: 'injections', tags: 'injective surjective bijective injections bijection bijections inverses' },
	{ id: 'induction', title: 'Induction', worlds: 'peano induction strong-induction', tags: 'induction strong-induction descent well-ordering sums' },
	{ id: 'recurrences', title: 'Recurrences', worlds: '', tags: 'recurrences recursion fibonacci' },
	{ id: 'relations', title: 'Relations', worlds: 'relations equivalence-relations', tags: 'relations equivalence-relations partitions' },
	{ id: 'finite-sets', title: 'Finite sets', worlds: 'finite-sets', tags: 'finite-sets' },
	{ id: 'pigeonhole', title: 'Pigeonhole', worlds: '', tags: 'pigeonhole ramsey' },
	{ id: 'countability', title: 'Countability', worlds: 'countable', tags: 'countability diagonal diagonalization infinite-sets' },
	{ id: 'divisibility', title: 'Divisibility & gcd', worlds: 'division', tags: 'divisibility division gcd lcm diophantine equations frobenius' },
	{ id: 'primes', title: 'Primes', worlds: 'primes', tags: 'primes' },
	{ id: 'modular', title: 'Modular arithmetic', worlds: 'modular', tags: 'modular congruence congruences fermat wilson totient units digits' },
	{ id: 'counting', title: 'Counting', worlds: 'counting alternating-sums', tags: 'combinatorics counting binomial double-counting inclusion-exclusion alternating-sums involutions' },
	{ id: 'inequalities', title: 'Inequalities', worlds: 'inequalities', tags: 'inequalities asymptotics' },
	{ id: 'sequences', title: 'Sequences & series', worlds: 'convergence series', tags: 'sequences convergence series limits completeness' },
	{ id: 'cardinality', title: 'Cardinality', worlds: 'cardinality cardinal-arithmetic', tags: 'cardinality cardinal-arithmetic' },
	{ id: 'probability', title: 'Probability', worlds: 'probability', tags: 'probability' },
	{ id: 'orders', title: 'Orders', worlds: 'orders', tags: 'orders lattices suprema' },
	{ id: 'inductive-sets', title: 'Inductive sets & strings', worlds: 'inductive-sets', tags: 'inductive-sets strings words lists' },
	{ id: 'invariants', title: 'Invariants', worlds: '', tags: 'invariants monovariants processes termination games' }
].map((x) => ({ ...x, worlds: x.worlds.split(' ').filter(Boolean), tags: x.tags.split(' ') }));

export const topicsOf = (tags) => TOPICS.filter((x) => x.tags.some((tag) => tags.includes(tag)));
