#!/usr/bin/env node
// Generates the gym set content/95-gym-drills/ (id `gym-drills`): world.yaml plus 40 drill
// problems from 8 parametrised templates (powers mod m, divisibility of a^n ± b^n, closed forms of
// sums, exponential-vs-quadratic inequalities, linear congruences, Bézout, set identities,
// propositional tautologies). Every statement is true by construction: residues, witnesses,
// thresholds and closed forms are computed here, set identities and tautologies are checked by
// truth table. Each problem gets a sample solution, hidden hints and an `# On paper` proof.
//
// The committed drills were edited by hand after generating (restated for a general `a`, reviewed
// Dec 2026): regenerating would lose those edits, so edit content/95-gym-drills directly. The review
// file tools/gym-drills-review.json keeps the drops and the review's tags, difficulty and needs.
//
// Regenerate (deterministic for a given seed; the default seed is 127):
//   node tools/gen-gym-drills.mjs [--seed N]
// The output directory is wiped and rewritten. Check the result with
//   node tools/check-content.mjs -j 4 gym-drills
// (compiles every level natively and checks the solutions and hints).

import { mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
const OUT = join(ROOT, 'content', '95-gym-drills');

let seed = 127;
const argv = process.argv.slice(2);
for (let i = 0; i < argv.length; i++) {
	if (argv[i] === '--seed') seed = Number(argv[++i]);
	else if (argv[i].startsWith('--seed=')) seed = Number(argv[i].slice(7));
}
if (!Number.isInteger(seed)) throw new Error('--seed needs an integer');

// mulberry32
let state = seed >>> 0;
function rand() {
	state = (state + 0x6d2b79f5) >>> 0;
	let t = state;
	t = Math.imul(t ^ (t >>> 15), t | 1);
	t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
	return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
const int = (lo, hi) => lo + Math.floor(rand() * (hi - lo + 1));
const pick = (xs) => xs[Math.floor(rand() * xs.length)];

const gcd = (a, b) => (b === 0 ? Math.abs(a) : gcd(b, a % b));
const mod = (a, m) => ((a % m) + m) % m;
function powmod(a, k, m) {
	let r = 1n, b = BigInt(a) % BigInt(m), e = BigInt(k);
	const M = BigInt(m);
	while (e > 0n) {
		if (e & 1n) r = (r * b) % M;
		b = (b * b) % M;
		e >>= 1n;
	}
	return Number(r);
}
function inverse(a, m) {
	for (let x = 1; x < m; x++) if ((a * x) % m === 1) return x;
	throw new Error(`no inverse of ${a} mod ${m}`);
}
/** Extended Euclid with the division steps: returns { g, x, y, steps } with a*x + b*y = g. */
function euclid(a, b) {
	const steps = [];
	let [r0, r1] = [a, b];
	while (r1 !== 0) {
		steps.push([r0, Math.floor(r0 / r1), r1, r0 % r1]);
		[r0, r1] = [r1, r0 % r1];
	}
	let [x0, x1, y0, y1] = [1, 0, 0, 1];
	let [s0, s1] = [a, b];
	while (s1 !== 0) {
		const q = Math.floor(s0 / s1);
		[s0, s1] = [s1, s0 - q * s1];
		[x0, x1] = [x1, x0 - q * x1];
		[y0, y1] = [y1, y0 - q * y1];
	}
	return { g: s0, x: x0, y: y0, steps };
}
const lean = (n) => (n < 0 ? `(${n})` : `${n}`);
const tex = (n) => (n < 0 ? `(${n})` : `${n}`);

// ---------------------------------------------------------------- templates
// Each returns { slug, title, difficulty, tags, statement, signature, body: [lines], paper }.

const PRIMES_SMALL = [5, 7];
const PRIMES_MID = [11, 13, 17, 19, 23];
const COMPOSITE = [15, 21, 26, 33, 35];

function tPowMod(d) {
	const m = d === 1 ? pick(PRIMES_SMALL) : d === 2 ? pick(PRIMES_MID) : pick(COMPOSITE);
	let a;
	do a = int(2, d === 3 ? 40 : 3 * m); while (gcd(a, m) !== 1 || a % m === 1 || a % m === m - 1);
	// Lean refuses to evaluate powers with exponents above 256 (exponentiation.threshold).
	const k = d === 1 ? int(12, 40) : int(100, 256);
	const r = powmod(a, k, m);
	let o = 1;
	while (powmod(a, o, m) !== 1) o++;
	if (d === 3) return tPowModFamily(a, m, o);
	const q = Math.floor(k / o), s = k % o;
	const ab = a % m;
	const paper =
		`Work modulo $${m}$. ` +
		(ab !== a ? `First $${a} \\equiv ${ab}$. ` : '') +
		`Computing successive powers, the first power of $${ab}$ that is $\\equiv 1$ is $${ab}^{${o}}$` +
		(m === 5 || m === 7 || PRIMES_MID.includes(m) ? ` (it divides $${m - 1}$, as Fermat's little theorem predicts)` : '') +
		`. Since $${k} = ${o} \\cdot ${q} + ${s}$, we get $${a}^{${k}} = (${a}^{${o}})^{${q}} \\cdot ${a}^{${s}} \\equiv 1^{${q}} \\cdot ${ab}^{${s}} \\equiv ${r} \\pmod{${m}}$` +
		(s === 0 ? ' (the remainder is $0$, so the power is $1$).' : `, where $${ab}^{${s}} \\equiv ${r}$ is a short computation.`);
	return {
		slug: `pow-${a}-${k}-mod-${m}`,
		title: `${a} to the power ${k} modulo ${m}`,
		difficulty: d,
		tags: 'number-theory congruences',
		statement: `$${a}^{${k}} \\equiv ${r} \\pmod{${m}}$.`,
		signature: `: ${a} ^ ${k} ≡ ${r} [MOD ${m}]`,
		body: [
			`hint (hidden := true) "Find the first power of ${ab} that is 1 modulo ${m}, then split the exponent."`,
			`hint (hidden := true) "Lean can evaluate the remainder of a concrete power directly."`,
			`hint (hidden := true) "Try \`decide\`."`,
			`decide`
		],
		paper
	};
}

/** a^(o n + s) ≡ r (mod m) for every n, where o is the order of a modulo m. */
function tPowModFamily(a, m, o) {
	const s = int(1, o - 1), r = powmod(a, s, m), ab = a % m;
	return {
		slug: `pow-${a}-family-mod-${m}`,
		title: `${a} to the power ${o}n + ${s} modulo ${m}`,
		difficulty: 3,
		tags: 'number-theory congruences',
		statement: `For every natural number $n$, $${a}^{${o}n + ${s}} \\equiv ${r} \\pmod{${m}}$.`,
		signature: `(n : ℕ) : ${a} ^ (${o} * n + ${s}) ≡ ${r} [MOD ${m}]`,
		body: [
			`hint (hidden := true) "First check $${a}^{${o}} \\\\equiv 1 \\\\pmod{${m}}$; then $${a}^{${o}n + ${s}} = (${a}^{${o}})^n \\\\cdot ${a}^{${s}}$."`,
			`hint (hidden := true) "Prove \`h : ${a} ^ ${o} ≡ 1 [MOD ${m}]\` by \`decide\`, raise it to the power \`n\` with \`Nat.ModEq.pow\` and multiply by \`${a} ^ ${s}\` with \`Nat.ModEq.mul_right\`, in a \`calc\`."`,
			`hint (hidden := true) "Try \`rw [pow_add, pow_mul]\`."`,
			`rw [pow_add, pow_mul]`,
			`have h : ${a} ^ ${o} ≡ 1 [MOD ${m}] := by decide`,
			`calc (${a} ^ ${o}) ^ n * ${a} ^ ${s} ≡ 1 ^ n * ${a} ^ ${s} [MOD ${m}] := (h.pow n).mul_right _`,
			`  _ = ${a} ^ ${s} := by rw [one_pow, one_mul]`,
			`  _ ≡ ${r} [MOD ${m}] := by decide`
		],
		paper: `Work modulo $${m}$. ` +
			(ab !== a ? `First $${a} \\equiv ${ab}$. ` : '') +
			`Computing successive powers of $${ab}$ shows $${a}^{${o}} \\equiv 1$ (the first such power; Euler's theorem guarantees one dividing $\\varphi(${m})$ since $\\gcd(${a}, ${m}) = 1$). Hence for every $n$, $${a}^{${o}n + ${s}} = (${a}^{${o}})^n \\cdot ${a}^{${s}} \\equiv 1^n \\cdot ${a}^{${s}} = ${a}^{${s}} \\equiv ${r} \\pmod{${m}}$, using that congruences can be raised to powers and multiplied, and a direct computation of $${a}^{${s}} \\bmod ${m}$.`
	};
}

function tDivisibility(d, variant) {
	if (d === 1) {
		// concrete: d | a^k - b^k
		let a, b, k, dv, why;
		if (variant % 2 === 0) {
			b = int(2, 9); a = b + int(3, 12); k = int(10, 40);
			const divs = [];
			for (let t = 2; t <= a - b; t++) if ((a - b) % t === 0) divs.push(t);
			dv = pick(divs);
			why = `Since $${dv} \\mid ${a} - ${b} = ${a - b}$, we have $${a} \\equiv ${b} \\pmod{${dv}}$, hence $${a}^{${k}} \\equiv ${b}^{${k}} \\pmod{${dv}}$ (congruences may be multiplied, so they may be raised to powers). So $${dv}$ divides $${a}^{${k}} - ${b}^{${k}}$, which is a natural number because $${a} > ${b}$.`;
		} else {
			b = int(2, 9); a = b + int(1, 10); k = 2 * int(5, 20);
			dv = a + b;
			why = `We have $${a} \\equiv -${b} \\pmod{${dv}}$ since $${dv} = ${a} + ${b}$. The exponent $${k}$ is even, so $${a}^{${k}} \\equiv (-${b})^{${k}} = ${b}^{${k}} \\pmod{${dv}}$. Hence $${dv}$ divides $${a}^{${k}} - ${b}^{${k}}$, a natural number since $${a} > ${b}$.`;
		}
		return {
			slug: `divides-${a}-pow-${k}-minus-${b}-pow-${k}`,
			title: `${dv} divides ${a}^${k} - ${b}^${k}`,
			difficulty: 1,
			tags: 'number-theory divisibility',
			statement: `$${dv} \\mid ${a}^{${k}} - ${b}^{${k}}$.`,
			signature: `: ${dv} ∣ ${a} ^ ${k} - ${b} ^ ${k}`,
			body: [
				`hint (hidden := true) "Reduce ${a} modulo ${dv}: it is congruent to something simple."`,
				`hint (hidden := true) "Both sides are concrete numbers, so Lean can check the divisibility by computation."`,
				`hint (hidden := true) "Try \`decide\`."`,
				`decide`
			],
			paper: why
		};
	}
	if (d === 2) {
		const b = int(2, 9), a = b + int(2, 11), dv = a - b;
		return {
			slug: `divides-${a}-pow-n-minus-${b}-pow-n`,
			title: `${dv} divides ${a}^n - ${b}^n`,
			difficulty: 2,
			tags: 'number-theory induction divisibility',
			statement: `For every natural number $n$, $${dv} \\mid ${a}^n - ${b}^n$ (in $\\mathbb{Z}$).`,
			signature: `(n : ℕ) : (${dv} : ℤ) ∣ ${a} ^ n - ${b} ^ n`,
			body: [
				`hint (hidden := true) "Induct on $n$. In the step, write $${a}^{k+1} - ${b}^{k+1} = ${a}(${a}^k - ${b}^k) + ${dv} \\\\cdot ${b}^k$."`,
				`hint (hidden := true) "From \`ih\` get \`c\` with $${a}^k - ${b}^k = ${dv} c$; the new witness is $${a} c + ${b}^k$."`,
				`hint (hidden := true) "Try \`induction n with | zero => norm_num | succ k ih => ...\`."`,
				`induction n with`,
				`| zero => norm_num`,
				`| succ k ih =>`,
				`  obtain ⟨c, hc⟩ := ih`,
				`  use ${a} * c + ${b} ^ k`,
				`  rw [pow_succ, pow_succ]`,
				`  linarith`
			],
			paper: `Induction on $n$. For $n = 0$: $${a}^0 - ${b}^0 = 0 = ${dv} \\cdot 0$. Suppose $${a}^k - ${b}^k = ${dv} c$ for an integer $c$. Then $${a}^{k+1} - ${b}^{k+1} = ${a}(${a}^k - ${b}^k) + (${a} - ${b})${b}^k = ${dv}(${a} c + ${b}^k)$, so $${dv}$ divides it. This completes the induction.`
		};
	}
	const b = int(2, 7), a = b + int(1, 6), s = a + b, a2 = a * a, b2 = b * b, dab = a - b;
	return {
		slug: `divides-${a}-odd-pow-plus-${b}-odd-pow`,
		title: `${s} divides ${a}^(2n+1) + ${b}^(2n+1)`,
		difficulty: 3,
		tags: 'number-theory induction divisibility',
		statement: `For every natural number $n$, $${s} \\mid ${a}^{2n+1} + ${b}^{2n+1}$.`,
		signature: `(n : ℕ) : (${s} : ℤ) ∣ ${a} ^ (2 * n + 1) + ${b} ^ (2 * n + 1)`,
		body: [
			`hint (hidden := true) "Induct on $n$. Multiply the sum for $k$ by $${a2}$ and correct the error term $${b}^{2k+1}(${a2} - ${b2})$; note $${a2} - ${b2} = ${dab} \\\\cdot ${s}$."`,
			`hint (hidden := true) "In the step, rewrite $${a}^{2(k+1)+1}$ as $${a}^{2k+1} \\\\cdot ${a2}$ (a \`have\` proved by \`ring\`), likewise for $${b}$, and use the witness $${a2} c - ${dab} \\\\cdot ${b}^{2k+1}$."`,
			`hint (hidden := true) "Try \`induction n with | zero => norm_num | succ k ih => ...\`."`,
			`induction n with`,
			`| zero => norm_num`,
			`| succ k ih =>`,
			`  obtain ⟨c, hc⟩ := ih`,
			`  use ${a2} * c - ${dab} * ${b} ^ (2 * k + 1)`,
			`  have ea : (${a} : ℤ) ^ (2 * (k + 1) + 1) = ${a} ^ (2 * k + 1) * ${a2} := by ring`,
			`  have eb : (${b} : ℤ) ^ (2 * (k + 1) + 1) = ${b} ^ (2 * k + 1) * ${b2} := by ring`,
			`  rw [ea, eb]`,
			`  linarith`
		],
		paper: `Induction on $n$. For $n = 0$ the number is $${a} + ${b} = ${s}$. Suppose $${a}^{2k+1} + ${b}^{2k+1} = ${s} c$ with $c \\in \\mathbb{Z}$. Then $${a}^{2k+3} + ${b}^{2k+3} = ${a2}(${a}^{2k+1} + ${b}^{2k+1}) - ${b}^{2k+1}(${a2} - ${b2})$. The first term is $${a2} \\cdot ${s} c$ and $${a2} - ${b2} = ${dab} \\cdot ${s}$, so the whole equals $${s}(${a2} c - ${dab} \\cdot ${b}^{2k+1})$, a multiple of $${s}$. This completes the induction.`
	};
}

/** Polynomial in n with integer coefficients [c0, c1, c2, c3] → Lean/TeX sides with negatives moved. */
function polyTerms(coeffs, fmt) {
	const pos = [], neg = [];
	for (let e = coeffs.length - 1; e >= 1; e--) {
		const c = coeffs[e];
		if (c === 0) continue;
		const t = fmt(Math.abs(c), e);
		(c > 0 ? pos : neg).push(t);
	}
	return { pos, neg };
}
const leanMono = (c, e) => `${c === 1 ? '' : c + ' * '}n${e === 1 ? '' : ' ^ ' + e}`;
const texMono = (c, e) => `${c === 1 ? '' : c}n${e === 1 ? '' : '^' + e}`;

function tSum(d, variant) {
	let summandLean, summandTex, K, coeffs, desc;
	if (d < 3) {
		let c, dd;
		do {
			c = d === 1 ? int(2, 6) : int(5, 13);
			dd = d === 1 ? int(c, 12) : int(0, Math.floor((c - 1) / 2));
		} while (d === 2 && 2 * dd >= c);
		K = 2;
		coeffs = [0, 2 * dd - c, c];
		summandLean = dd === 0 ? `${c} * i` : `(${c} * i + ${dd})`;
		summandTex = dd === 0 ? `${c}i` : `(${c}i + ${dd})`;
		desc = [c, dd];
	} else {
		const a = int(1, 4), b = int(0, 5), dd = int(0, 6);
		K = 6;
		coeffs = [0, a - 3 * b + 6 * dd, 3 * b - 3 * a, 2 * a];
		const parts = [`${a === 1 ? '' : a + ' * '}i ^ 2`];
		const tparts = [`${a === 1 ? '' : a}i^2`];
		if (b) parts.push(`${b === 1 ? '' : b + ' * '}i`), tparts.push(`${b === 1 ? '' : b}i`);
		if (dd) parts.push(`${dd}`), tparts.push(`${dd}`);
		summandLean = `(${parts.join(' + ')})`;
		summandTex = `(${tparts.join(' + ')})`;
		desc = [a, b, dd];
	}
	const L = polyTerms(coeffs, leanMono), T = polyTerms(coeffs, texMono);
	const lhsLean = [`${K} * ∑ i ∈ Finset.range n, ${summandLean}`, ...L.neg].join(' + ');
	const rhsLean = L.pos.join(' + ');
	const lhsTex = [`${K}\\sum_{i<n} ${summandTex}`, ...T.neg].join(' + ');
	const rhsTex = T.pos.join(' + ');
	// identity check over the first values
	const f = (i) => (d < 3 ? desc[0] * i + desc[1] : desc[0] * i * i + desc[1] * i + desc[2]);
	let S = 0;
	for (let n = 0; n < 30; n++) {
		const P = coeffs.reduce((acc, c, e) => acc + c * n ** e, 0);
		if (K * S !== P) throw new Error('sum template: wrong closed form');
		S += f(n);
	}
	const step = (() => {
		// K f(n) = P(n+1) - P(n), as a polynomial in n
		const diff = [0, 0, 0, 0];
		for (let e = 1; e < coeffs.length; e++) {
			// (n+1)^e - n^e
			for (let j = 0; j < e; j++) diff[j] += coeffs[e] * binom(e, j);
		}
		return diff;
	})();
	const stepTex = step
		.map((c, e) => [c, e])
		.filter(([c]) => c !== 0)
		.reverse()
		.map(([c, e]) => (e === 0 ? `${c}` : `${c === 1 ? '' : c === -1 ? '-' : c}n${e === 1 ? '' : '^' + e}`))
		.join(' + ')
		.replace(/\+ -/g, '- ');
	const slugBits = desc.join('-');
	const polyTex = coeffs
		.map((c, e) => [c, e])
		.filter(([c, e]) => c !== 0 && e > 0)
		.reverse()
		.map(([c, e]) => `${c === 1 ? '' : c === -1 ? '-' : c}n${e === 1 ? '' : '^' + e}`)
		.join(' + ')
		.replace(/\+ -/g, '- ');
	return {
		slug: `sum-closed-form-${d === 3 ? 'quadratic' : 'linear'}-${slugBits}`,
		title: `The sum of ${summandTex.replace(/[()]/g, '')} for i below n`,
		difficulty: d,
		tags: 'induction sums',
		statement: `For every natural number $n$, $${lhsTex} = ${rhsTex}$.`,
		signature: `(n : ℕ) : ${lhsLean} = ${rhsLean}`,
		body: [
			`hint (hidden := true) "Induct on $n$. In the step, split off the last term of the sum."`,
			`hint (hidden := true) "After \`rw [Finset.sum_range_succ]\` the goal is linear in the sum, so ${d === 3 ? '`linarith` with `ih`' : '`linarith`'} can finish it."`,
			`hint (hidden := true) "Try \`induction n with | zero => simp | succ k ih => ...\`."`,
			`induction n with`,
			`| zero => simp`,
			`| succ k ih =>`,
			`  rw [Finset.sum_range_succ]`,
			`  linarith`
		],
		paper: `Write $S_n = \\sum_{i<n} ${summandTex}$; the claim says $${K}S_n = P(n)$ with $P(n) = ${polyTex}$. Induction on $n$. For $n = 0$: $S_0 = 0$ (empty sum) and $P(0) = 0$. Step: assume $${K}S_n = P(n)$. Then $${K}S_{n+1} = ${K}S_n + ${K}${summandTex.replace(/i/g, 'n')} = P(n) + ${K}${summandTex.replace(/i/g, 'n')}$. Expanding, $P(n+1) - P(n) = ${stepTex}$, which is exactly $${K}${summandTex.replace(/i/g, 'n')}$. Hence $${K}S_{n+1} = P(n+1)$, completing the induction.`
	};
}
function binom(n, k) {
	let r = 1;
	for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
	return r;
}

function tIneq(d) {
	let a, c, N;
	for (;;) {
		c = d === 2 ? pick([2, 2, 3]) : pick([2, 3]);
		a = d === 2 ? int(1, c === 2 ? 3 : 12) : int(c === 2 ? 4 : 15, c === 2 ? 12 : 60);
		let last = -1;
		for (let n = 0; n < 200; n++) if (BigInt(a) * BigInt(n * n) > BigInt(c) ** BigInt(n)) last = n;
		N = last + 1;
		if (N >= 3) break;
	}
	const cN = c ** N;
	return {
		slug: `pow-${c}-beats-${a}-n-squared`,
		title: `${c}^n is at least ${a === 1 ? '' : a}n^2 from ${N} on`,
		difficulty: d,
		tags: 'induction inequalities',
		statement: `For every natural number $n \\ge ${N}$, $${a === 1 ? '' : a}n^2 \\le ${c}^n$.`,
		signature: `(n : ℕ) (hn : ${N} ≤ n) : ${a === 1 ? '' : a + ' * '}n ^ 2 ≤ ${c} ^ n`,
		body: [
			`hint (hidden := true) "Induct from $${N}$. In the step, $${c}^{k+1} = ${c} \\\\cdot ${c}^k \\\\ge ${c} \\\\cdot ${a === 1 ? '' : a}k^2$, and $${c === 2 ? '' : c - 1}k^2 \\\\ge 2k + 1$ because $k \\\\ge 3$."`,
			`hint (hidden := true) "After \`rw [pow_succ (${c} : ℕ) k]\`, \`nlinarith\` needs \`ih\`, \`hk\` and the product \`Nat.mul_le_mul hk hk\`."`,
			`hint (hidden := true) "Try \`induction n, hn using Nat.le_induction with | base => norm_num | succ k hk ih => ...\`."`,
			`induction n, hn using Nat.le_induction with`,
			`| base => norm_num`,
			`| succ k hk ih =>`,
			`  rw [pow_succ (${c} : ℕ) k]`,
			`  nlinarith [ih, hk, Nat.mul_le_mul hk hk]`
		],
		paper: `Induction on $n \\ge ${N}$. Base: $${a === 1 ? '' : a + ' \\cdot '}${N}^2 = ${a * N * N} \\le ${cN} = ${c}^{${N}}$. Step: suppose $${a === 1 ? '' : a}k^2 \\le ${c}^k$ with $k \\ge ${N}$. Since $k \\ge 3$, $${c === 2 ? '' : c - 1}k^2 \\ge 3k \\ge 2k + 1$, so $(k+1)^2 = k^2 + 2k + 1 \\le ${c}k^2$. Therefore $${a === 1 ? '' : a}(k+1)^2 \\le ${c} \\cdot ${a === 1 ? '' : a}k^2 \\le ${c} \\cdot ${c}^k = ${c}^{k+1}$. (The bound $${N}$ is sharp: $${a === 1 ? '' : a + ' \\cdot '}${N - 1}^2 = ${a * (N - 1) ** 2} > ${c ** (N - 1)} = ${c}^{${N - 1}}$.)`
	};
}

function tLinCong(d) {
	if (d < 3) {
		const m = d === 1 ? pick([7, 11, 13]) : pick([17, 19, 23, 29, 31]);
		let a;
		do a = int(2, m - 2); while (gcd(a, m) !== 1);
		// b = a would make x = 1 the answer: too easy, and `use 1` closes the goal by itself.
		let b;
		do b = int(1, m - 1); while (b === a);
		const inv = inverse(a, m), x0 = (inv * b) % m;
		const paperCore = `Since $${a} \\cdot ${inv} = ${a * inv} \\equiv 1 \\pmod{${m}}$, $${inv}$ is an inverse of $${a}$ modulo $${m}$.`;
		if (d === 1)
			return {
				slug: `solve-${a}x-${b}-mod-${m}`,
				title: `Solve ${a}x = ${b} modulo ${m}`,
				difficulty: 1,
				tags: 'number-theory congruences',
				statement: `There is a natural number $x$ with $${a}x \\equiv ${b} \\pmod{${m}}$.`,
				signature: `: ∃ x : ℕ, ${a} * x ≡ ${b} [MOD ${m}]`,
				body: [
					`hint (hidden := true) "Find an inverse of ${a} modulo ${m} and multiply ${b} by it."`,
					`hint (hidden := true) "Once \`x\` is concrete, the congruence is a computation: \`decide\`."`,
					`hint (hidden := true) "Try \`use ${x0}\`."`,
					`use ${x0}`,
					`decide`
				],
				paper: `${paperCore} Take $x = ${inv} \\cdot ${b} \\bmod ${m} = ${x0}$. Indeed $${a} \\cdot ${x0} = ${a * x0} = ${Math.floor((a * x0) / m)} \\cdot ${m} + ${b}$, so $${a}x \\equiv ${b} \\pmod{${m}}$.`
			};
		return {
			slug: `only-solution-${a}x-${b}-mod-${m}`,
			title: `The only solution of ${a}x = ${b} modulo ${m}`,
			difficulty: 2,
			tags: 'number-theory congruences',
			statement: `If $${a}x \\equiv ${b} \\pmod{${m}}$ then $x \\equiv ${x0} \\pmod{${m}}$.`,
			signature: `(x : ℕ) (h : ${a} * x ≡ ${b} [MOD ${m}]) : x ≡ ${x0} [MOD ${m}]`,
			body: [
				`hint (hidden := true) "Multiply the hypothesis by an inverse of ${a} modulo ${m}."`,
				`hint (hidden := true) "A congruence is an equation of remainders; \`omega\` handles remainders by constants."`,
				`hint (hidden := true) "Try \`unfold Nat.ModEq at *\`."`,
				`unfold Nat.ModEq at *`,
				`omega`
			],
			paper: `${paperCore} Multiplying $${a}x \\equiv ${b}$ by $${inv}$ gives $x \\equiv ${a * inv}x \\equiv ${inv} \\cdot ${b} = ${inv * b} \\equiv ${x0} \\pmod{${m}}$, using $${a * inv} \\equiv 1$.`
		};
	}
	// gcd > 1: a x ≡ b (mod m) ↔ x ≡ x0 (mod m/g)
	let a, m, g, b;
	do {
		g = pick([2, 3, 4, 5]);
		m = g * pick([7, 9, 11, 13]);
		a = int(2, m - 1);
		b = g * int(1, m / g - 1);
	} while (gcd(a, m) !== g);
	const m1 = m / g, a1 = a / g, b1 = b / g, inv = inverse(a1 % m1, m1), x0 = (inv * b1) % m1;
	for (let x = 0; x < 3 * m; x++) if (((a * x) % m === b % m) !== (x % m1 === x0)) throw new Error('lincong3');
	return {
		slug: `all-solutions-${a}x-${b}-mod-${m}`,
		title: `All solutions of ${a}x = ${b} modulo ${m}`,
		difficulty: 3,
		tags: 'number-theory congruences',
		statement: `For every natural number $x$: $${a}x \\equiv ${b} \\pmod{${m}}$ if and only if $x \\equiv ${x0} \\pmod{${m1}}$.`,
		signature: `(x : ℕ) : ${a} * x ≡ ${b} [MOD ${m}] ↔ x ≡ ${x0} [MOD ${m1}]`,
		body: [
			`hint (hidden := true) "$\\\\gcd(${a}, ${m}) = ${g}$ divides ${b}: divide the congruence through by ${g} and solve modulo ${m1}."`,
			`hint (hidden := true) "Both sides are statements about remainders by constants, which \`omega\` decides."`,
			`hint (hidden := true) "Try \`unfold Nat.ModEq\`."`,
			`unfold Nat.ModEq`,
			`omega`
		],
		paper: `$${a}x \\equiv ${b} \\pmod{${m}}$ means $${m} \\mid ${a}x - ${b}$, i.e. $${g} \\cdot ${m1} \\mid ${g}(${a1}x - ${b1})$, i.e. $${m1} \\mid ${a1}x - ${b1}$: so it is equivalent to $${a1}x \\equiv ${b1} \\pmod{${m1}}$. As $\\gcd(${a1}, ${m1}) = 1$ and $${a1} \\cdot ${inv} \\equiv 1 \\pmod{${m1}}$, multiplying by $${inv}$ (and back by $${a1}$) shows this is equivalent to $x \\equiv ${inv} \\cdot ${b1} \\equiv ${x0} \\pmod{${m1}}$.`
	};
}

function tBezout(d, variant) {
	let a, b, E;
	const range = d === 1 ? [20, 90] : [150, 900];
	do {
		a = int(...range);
		b = int(Math.floor(range[0] / 2), a - 1);
		E = euclid(a, b);
	} while (E.steps.length < (d === 1 ? 2 : 4) || (d === 3 && E.g < 3) || (d < 3 && E.g === b));
	const { g, x, y, steps } = E;
	const euclidTex = steps.map(([r0, q, r1, r]) => `$${r0} = ${q} \\cdot ${r1} + ${r}$`).join(', ');
	if (d === 3) {
		let c;
		do c = int(g + 1, 6 * g); while (c % g === 0);
		const a1 = a / g, b1 = b / g;
		return {
			slug: `no-solution-${a}x-${b}y-${c}`,
			title: `${a}x + ${b}y never equals ${c}`,
			difficulty: 3,
			tags: 'number-theory gcd',
			statement: `There are no integers $x, y$ with $${a}x + ${b}y = ${c}$.`,
			signature: `(x y : ℤ) : ${a} * x + ${b} * y ≠ ${c}`,
			body: [
				`hint (hidden := true) "Compute $\\\\gcd(${a}, ${b})$: it divides the left side for all $x, y$. Does it divide ${c}?"`,
				`hint (hidden := true) "After \`intro h\`, prove \`(${g} : ℤ) ∣ ${a} * x + ${b} * y\` with the witness \`${a1} * x + ${b1} * y\`, rewrite with \`h\` and let \`norm_num\` see the contradiction."`,
				`hint (hidden := true) "Try \`intro h\`."`,
				`intro h`,
				`have hg : (${g} : ℤ) ∣ ${a} * x + ${b} * y := ⟨${a1} * x + ${b1} * y, by ring⟩`,
				`rw [h] at hg`,
				`norm_num at hg`
			],
			paper: `By Euclid's algorithm (${euclidTex}), $\\gcd(${a}, ${b}) = ${g}$; indeed $${a} = ${g} \\cdot ${a1}$ and $${b} = ${g} \\cdot ${b1}$. So for all integers $x, y$, $${a}x + ${b}y = ${g}(${a1}x + ${b1}y)$ is a multiple of $${g}$. But $${c} = ${g} \\cdot ${Math.floor(c / g)} + ${c % g}$ is not a multiple of $${g}$, so $${a}x + ${b}y \\ne ${c}$.`
		};
	}
	const t = variant % 2 === 1 && d === 2 ? int(2, 7) : 1;
	const c = g * t, X = x * t, Y = y * t;
	if (a * X + b * Y !== c) throw new Error('bezout');
	return {
		slug: `bezout-${a}-${b}${t > 1 ? '-' + c : ''}`,
		title: `${a}x + ${b}y = ${c}`,
		difficulty: d,
		tags: 'number-theory gcd',
		statement: `There are integers $x, y$ with $${a}x + ${b}y = ${c}$.`,
		signature: `: ∃ x y : ℤ, ${a} * x + ${b} * y = ${c}`,
		body: [
			`hint (hidden := true) "Run Euclid's algorithm on ${a} and ${b} and substitute back${t > 1 ? `; then scale by ${t}` : ''}."`,
			`hint (hidden := true) "With concrete \`x\` and \`y\`, \`norm_num\` checks the equation."`,
			`hint (hidden := true) "Try \`use ${X}, ${Y}\`."`,
			`use ${X}, ${Y}`,
			`norm_num`
		],
		paper: `Euclid's algorithm: ${euclidTex}, so $\\gcd(${a}, ${b}) = ${g}$. Substituting the remainders back from the last nontrivial step gives $${a} \\cdot ${tex(x)} + ${b} \\cdot ${tex(y)} = ${g}$${t > 1 ? `; multiplying by $${t}$, $${a} \\cdot ${tex(X)} + ${b} \\cdot ${tex(Y)} = ${c}$` : ''}. So $x = ${X}$, $y = ${Y}$ work.`
	};
}

// ---------------------------------------------------------------- boolean expressions
// Expression: { v: index } | { op: 'not', a } | { op: 'and'|'or'|'diff'|'imp'|'iff', a, b }

function randExpr(nvars, nops, ops, notProb) {
	if (nops === 0) {
		const leaf = { v: int(0, nvars - 1) };
		return rand() < notProb ? { op: 'not', a: leaf } : leaf;
	}
	const left = int(0, nops - 1);
	const e = { op: pick(ops), a: randExpr(nvars, left, ops, notProb), b: randExpr(nvars, nops - 1 - left, ops, notProb) };
	return rand() < notProb / 2 ? { op: 'not', a: e } : e;
}
function evalE(e, bits) {
	if ('v' in e) return (bits >> e.v) & 1;
	const a = evalE(e.a, bits);
	if (e.op === 'not') return 1 - a;
	const b = evalE(e.b, bits);
	return { and: a & b, or: a | b, diff: a & (1 - b), imp: (1 - a) | b, iff: a === b ? 1 : 0 }[e.op];
}
function table(e, n) {
	let t = 0;
	for (let bits = 0; bits < 1 << n; bits++) if (evalE(e, bits)) t |= 1 << bits;
	return t;
}
function varsOf(e, s = new Set()) {
	if ('v' in e) s.add(e.v);
	else {
		varsOf(e.a, s);
		if (e.b) varsOf(e.b, s);
	}
	return s;
}
function canon(e) {
	if ('v' in e) return `v${e.v}`;
	if (e.op === 'not') return `~${canon(e.a)}`;
	let [x, y] = [canon(e.a), canon(e.b)];
	if (['and', 'or', 'iff'].includes(e.op) && x > y) [x, y] = [y, x];
	return `(${x} ${e.op} ${y})`;
}
function size(e) {
	return 'v' in e ? 0 : e.op === 'not' ? size(e.a) : 1 + size(e.a) + size(e.b);
}

const SETV = ['A', 'B', 'C'];
function setLean(e, top = true) {
	if ('v' in e) return SETV[e.v];
	if (e.op === 'not') return 'v' in e.a ? `${SETV[e.a.v]}ᶜ` : `${setLean(e.a, false)}ᶜ`;
	const s = `${setLean(e.a, false)} ${{ and: '∩', or: '∪', diff: '\\' }[e.op]} ${setLean(e.b, false)}`;
	return top ? s : `(${s})`;
}
function setTex(e, top = true) {
	if ('v' in e) return SETV[e.v];
	if (e.op === 'not') return 'v' in e.a ? `${SETV[e.a.v]}^c` : `${setTex(e.a, false)}^c`;
	const s = `${setTex(e.a, false)} ${{ and: '\\cap', or: '\\cup', diff: '\\setminus' }[e.op]} ${setTex(e.b, false)}`;
	return top ? s : `(${s})`;
}
const PROPV = ['p', 'q', 'r', 's'];
function propLean(e, top = true) {
	if ('v' in e) return PROPV[e.v];
	if (e.op === 'not') return `¬${propLean(e.a, false)}`;
	const s = `${propLean(e.a, false)} ${{ and: '∧', or: '∨', imp: '→', iff: '↔' }[e.op]} ${propLean(e.b, false)}`;
	return top ? s : `(${s})`;
}
function propTex(e, top = true) {
	if ('v' in e) return PROPV[e.v];
	if (e.op === 'not') return `\\neg ${propTex(e.a, false)}`;
	const s = `${propTex(e.a, false)} ${{ and: '\\land', or: '\\lor', imp: '\\to', iff: '\\leftrightarrow' }[e.op]} ${propTex(e.b, false)}`;
	return top ? s : `(${s})`;
}
function rowsTex(t, n, names) {
	const rows = [];
	for (let bits = 0; bits < 1 << n; bits++)
		if ((t >> bits) & 1) rows.push(names.map((v, i) => `${v}${(bits >> i) & 1 ? '' : "'"}`).join(''));
	return rows;
}

const usedCanon = new Set();
function equalPair(nvars, ops1, ops2, ops, notProb) {
	const full = (1 << (1 << nvars)) - 1;
	for (;;) {
		const e1 = randExpr(nvars, ops1, ops, notProb);
		const t = table(e1, nvars);
		if (t === 0 || t === full || varsOf(e1).size !== nvars) continue;
		for (let tries = 0; tries < 4000; tries++) {
			const e2 = randExpr(nvars, ops2, ops, notProb);
			if (table(e2, nvars) !== t || canon(e2) === canon(e1)) continue;
			const key = [canon(e1), canon(e2)].sort().join('|');
			if (usedCanon.has(key)) continue;
			usedCanon.add(key);
			return [e1, e2, t];
		}
	}
}

function tSets(d, variant) {
	const nvars = d === 1 ? 2 : 3;
	const [o1, o2] = d === 1 ? [2, 1] : d === 2 ? [2, 3] : [4, 3];
	const [e1, e2, t] = equalPair(nvars, o1, o2, ['and', 'or', 'diff'], d === 1 ? 0.2 : 0.3);
	const lhsL = setLean(e1), rhsL = setLean(e2), lhsT = setTex(e1), rhsT = setTex(e2);
	const names = SETV.slice(0, nvars).map((v) => v.toLowerCase());
	const rows = rowsTex(t, nvars, names);
	return {
		slug: `set-identity-${d}-${variant + 1}`,
		title: `A set identity in ${nvars} sets (${variant + 1})`,
		difficulty: d,
		tags: 'sets',
		statement: `For all sets $${SETV.slice(0, nvars).join(', ')}$ (of natural numbers): $${lhsT} = ${rhsT}$.`,
		signature: `(${SETV.slice(0, nvars).join(' ')} : Set ℕ) : ${lhsL} = ${rhsL}`,
		body: [
			`hint (hidden := true) "Fix an element $x$ and compare the two memberships: each is a statement of logic about $x$ being in ${SETV.slice(0, nvars).join(', ')}."`,
			`hint (hidden := true) "After \`ext x\`, unfold the memberships with \`simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]\`; \`tauto\` finishes."`,
			`hint (hidden := true) "Try \`ext x\`."`,
			`ext x`,
			`simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]`,
			`tauto`
		],
		paper: `Let $x$ be arbitrary, and write ${names.map((v, i) => `$${v}$ for "$x \\in ${SETV[i]}$"`).join(', ')}, with $${names[0]}'$ for its negation. Unfolding union as "or", intersection as "and", difference as "and not" and complement as "not", membership in either side is a propositional formula in ${names.map((v) => `$${v}$`).join(', ')}. Going through the ${1 << nvars} cases, each formula is true exactly in the case${rows.length > 1 ? 's' : ''} ${rows.map((r) => `$${r}$`).join(', ')}. So $x$ lies in the left side iff it lies in the right side, and by extensionality the sets are equal.`
	};
}

function tTaut(d, variant) {
	const nvars = d === 3 ? 4 : 3;
	const ops = ['and', 'or', 'imp'];
	if (variant % 2 === 0 || d === 1) {
		// H1 → H2 with table(H1) ⊂ table(H2), neither trivial
		const full = (1 << (1 << nvars)) - 1;
		const [n1, n2] = d === 1 ? [2, 1] : d === 2 ? [2, 2] : [3, 3];
		let h1, h2, t1, t2;
		for (;;) {
			h1 = randExpr(nvars, n1, ops, 0.3);
			h2 = randExpr(nvars, n2, ops, 0.3);
			t1 = table(h1, nvars);
			t2 = table(h2, nvars);
			if (t1 === 0 || t2 === full || (t1 & ~t2) !== 0 || t1 === t2) continue;
			if (new Set([...varsOf(h1), ...varsOf(h2)]).size !== nvars) continue;
			const key = canon(h1) + '|' + canon(h2);
			if (usedCanon.has(key)) continue;
			usedCanon.add(key);
			break;
		}
		const names = PROPV.slice(0, nvars);
		const rows = rowsTex(t1, nvars, names);
		return {
			slug: `implication-${d}-${variant + 1}`,
			title: `An implication in ${nvars} propositions (${variant + 1})`,
			difficulty: d,
			tags: 'logic',
			statement: `For all propositions $${names.join(', ')}$: $(${propTex(h1)}) \\to (${propTex(h2)})$.`,
			signature: `(${names.join(' ')} : Prop) : (${propLean(h1)}) → (${propLean(h2)})`,
			body: [
				`hint (hidden := true) "Find all assignments of truth values that make the hypothesis true, and check the conclusion in each."`,
				`hint (hidden := true) "This is a propositional tautology; \`tauto\` proves those."`,
				`hint (hidden := true) "Try \`tauto\`."`,
				`tauto`
			],
			paper: `Write $x'$ for "$x$ is false". Assume the hypothesis $${propTex(h1)}$. Checking the ${1 << nvars} assignments of truth values, it holds only in the case${rows.length > 1 ? 's' : ''} ${rows.map((r) => `$${r}$`).join(', ')}. In each of these the conclusion $${propTex(h2)}$ is true (evaluate it directly), so the implication holds in every case.`
		};
	}
	const [e1, e2, t] = equalPair(nvars, d === 2 ? 2 : 3, d === 2 ? 2 : 3, ['and', 'or', 'imp', 'iff'], 0.3);
	const names = PROPV.slice(0, nvars);
	const rows = rowsTex(t, nvars, names);
	return {
		slug: `equivalence-${d}-${variant + 1}`,
		title: `An equivalence in ${nvars} propositions (${variant + 1})`,
		difficulty: d,
		tags: 'logic',
		statement: `For all propositions $${names.join(', ')}$: $(${propTex(e1)}) \\leftrightarrow (${propTex(e2)})$.`,
		signature: `(${names.join(' ')} : Prop) : (${propLean(e1)}) ↔ (${propLean(e2)})`,
		body: [
			`hint (hidden := true) "Compare truth tables: find the assignments where each side is true."`,
			`hint (hidden := true) "This is a propositional tautology; \`tauto\` proves those."`,
			`hint (hidden := true) "Try \`tauto\`."`,
			`tauto`
		],
		paper: `Write $x'$ for "$x$ is false". Evaluating both sides in all ${1 << nvars} assignments of truth values, each side is true exactly in the case${rows.length > 1 ? 's' : ''} ${rows.map((r) => `$${r}$`).join(', ')}. So the two sides always have the same truth value, which is what $\\leftrightarrow$ asserts.`
	};
}

// ---------------------------------------------------------------- plan and output

const PLAN = [
	[tPowMod, [1, 1, 2, 2, 3]],
	[tDivisibility, [1, 1, 2, 2, 3]],
	[tSum, [1, 1, 2, 2, 3]],
	[tIneq, [2, 2, 2, 3, 3]],
	[tLinCong, [1, 1, 2, 2, 3]],
	[tBezout, [1, 1, 2, 2, 3]],
	[tSets, [1, 2, 2, 3, 3]],
	[tTaut, [1, 2, 2, 3, 3]]
];

const IMPORTS = [
	'Mathlib.Tactic.Use', 'Mathlib.Tactic.Push', 'Mathlib.Tactic.ByContra', 'Mathlib.Tactic.Contrapose',
	'Mathlib.Tactic.Tauto', 'Mathlib.Tactic.ByCases', 'Mathlib.Tactic.Ring', 'Mathlib.Tactic.Linarith',
	'Mathlib.Tactic.NormNum', 'Mathlib.Tactic.Positivity', 'Mathlib.Tactic.IntervalCases',
	'Mathlib.Tactic.FieldSimp', 'Mathlib.Tactic.GCongr', 'Mathlib.Data.Set.Function',
	'Mathlib.Logic.Function.Basic', 'Mathlib.Order.Basic', 'Mathlib.Data.Nat.Factorial.Basic',
	'Mathlib.Data.Nat.Choose.Sum', 'Mathlib.Data.Nat.Prime.Basic', 'Mathlib.Data.Int.GCD',
	'Mathlib.Data.ZMod.Basic', 'Mathlib.SetTheory.Cardinal.Basic', 'Mathlib.Data.Set.Countable',
	'Mathlib.Order.Filter.Basic', 'Mathlib.Analysis.SpecificLimits.Basic', 'Mathlib.Order.Lattice',
	'Mathlib.Data.Fintype.Card', 'Mathlib.Algebra.BigOperators.Group.Finset.Basic',
	'Mathlib.Data.Nat.Choose.Dvd', 'Mathlib.Data.Nat.Totient', 'Mathlib.Algebra.Field.ZMod'
];

const problems = [];
for (const [tmpl, diffs] of PLAN) diffs.forEach((d, v) => problems.push(tmpl(d, v)));
// The review (tools/gym-drills-review.json): drills it dropped, and its topic, difficulty and needs.
const review = JSON.parse(readFileSync(new URL('./gym-drills-review.json', import.meta.url), 'utf8'));
for (let i = problems.length - 1; i >= 0; i--) if (review.dropped.includes(problems[i].slug)) problems.splice(i, 1);
for (const p of problems) Object.assign(p, review.levels[p.slug] ?? {});

// Order by difficulty, keeping the template order within a difficulty.
const ordered = problems.map((p, i) => [p, i]).sort((x, y) => x[0].difficulty - y[0].difficulty || x[1] - y[1]).map((x) => x[0]);
const slugs = new Set();
for (const p of ordered) {
	if (slugs.has(p.slug)) throw new Error(`duplicate slug ${p.slug}`);
	slugs.add(p.slug);
}

rmSync(OUT, { recursive: true, force: true });
mkdirSync(OUT, { recursive: true });
writeFileSync(
	join(OUT, 'world.yaml'),
	`id: gym-drills
title: Drills
chapter: "Gym"
kind: gym
group: drills
courses: [21-127, 21-128, 15-251]
imports: [${IMPORTS.join(', ')}]
intro: |
  Generated drills (tools/gen-gym-drills.mjs, seed ${seed}): congruences, divisibility, sums,
  inequalities, gcds, set identities and tautologies with concrete numbers.
`
);
const header = ['import GameKit', ...IMPORTS.map((m) => `import ${m}`)].join('\n');
ordered.forEach((p, i) => {
	const nn = String(i + 1).padStart(2, '0');
	const name = `drill_${p.slug.replace(/-/g, '_')}`;
	const text = `${header}

/-!
---
id: gym-drills.${p.slug}
title: ${p.title}
difficulty: ${p.difficulty}
tags: ${p.tags}${p.needs ? `\nneeds: ${p.needs}` : ''}
---
-/

/-- ${p.statement} -/
theorem ${name} ${p.signature} := by
${p.body.map((l) => '  ' + l).join('\n')}

/-!
# On paper
${p.paper}
-/
`;
	writeFileSync(join(OUT, `${nn}-${p.slug}.lean`), text);
});
const counts = [1, 2, 3].map((d) => ordered.filter((p) => p.difficulty === d).length);
console.log(`wrote ${ordered.length} problems to ${OUT} (difficulty 1/2/3: ${counts.join('/')}), seed ${seed}`);
