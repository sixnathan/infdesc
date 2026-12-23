// A small picture for each world, shown on its sign on the map: the object of its banner scene
// (banner-scenes.js), so the sign and the banner tell the same story. 10x10, one character per pixel,
// colours from banner-scenes COLOURS ('.' is transparent).
import { COLOURS } from './banner-scenes.js';

const SPRITES = {
	tutorial: ['....Y.....', '..Y...Y...', '.....Y....', 'SSSSSSSSS.', '.SllllllSS', '...SSSS...', '....SS....', '...SSSS...', '..SSSSSS..', '..........'],
	propositional: ['...kk.....', '..kYYkYYY.', '..kkkk....', '...LL.....', '...rr.....', '...LL.....', '..rrrr....', '..LLLL....', '.rrrrrr...', 'SSSSSSSSSS'],
	quantifiers: ['..........', '......SSS.', '.....SSSSk', '.llll.SSSk', 'LLLLLkkSS.', 'LLLLLLk...', 'LLLLLLk...', '.LLLL.....', '.k..k.....', '..........'],
	equivalence: ['....g.....', '...ggg....', '..ggGgg...', '.ggggggg..', '....W.....', 'cccccccccc', '.bbbBbbb..', '..bbBbb...', '...bbb....', '....b.....'],
	numbers: ['.WWW..W...', '.W.W.WW...', '.W.W..W...', '.W.W..W...', '.WWW.WWW..', '..........', '.w....w...', 'WWWWWWWWWW', '.w....w...', '.w....w...'],
	sets: ['..........', '..WWWWWW..', '.W......W.', 'W.g..mm..W', 'Wrrr.mm.yW', 'W.r..ll..W', '.W......W.', '..WWWWWW..', '..........', '..........'],
	'set-operations': ['..........', '..........', '.bbb..BBB.', 'bbbbhhBBBB', 'bbbbhhBBBB', 'bbbbhhBBBB', 'bbbbhhBBBB', '.bbb..BBB.', '..........', '..........'],
	functions: ['w.......w.', '.w..R..w..', '..wRRRw...', '...wLw....', '..wLLLw...', '.w.LLL.w..', 'w..LkL..w.', '...LkL....', '...LLL....', '..........'],
	injections: ['.kk.......', 'kkyk......', '.kk.......', 'tTTt.tTTt.', '.tt...tt..', '..w....w..', '..w....w..', '..w....w..', '..w....w..', '..........'],
	peano: ['..........', '..........', '.G.G......', 'GGhGG.....', 'GGGGG.....', 'sllls.slls', 'bbbbbbbbbb', 'bcbbbbbcbb', 'bbbbcbbbbb', '..........'],
	induction: ['......kkk.', '.kk...kLk.', 'kLkk..kkk.', 'kkLkk.kLk.', '.kkLkkkLk.', '..kkLkkkk.', '...kkkkLk.', '......kLk.', '......kkk.', 'GGGGGGGGGG'],
	'strong-induction': ['.......W..', '.......Wrr', '.......Wrr', '.......W..', '......ssss', '....ssssss', '....ssssss', '..ssssssss', 'ssssssssss', 'SSSSSSSSSS'],
	relations: ['.R........', 'RrR.....R.', 'LLL....RrR', 'LkL....LLL', '.TT....LkL', '...TT..TT.', '.....TT...', '..........', '..........', '..........'],
	'equivalence-relations': ['W..W...W..', 'WyyWGGGWmm', 'WyyWGGGWmm', 'WyyWGGGWmm', 'WWWWWWWWWW', 'W.ww.W.mmW', 'WwwwwWmmmW', 'W.ww.W.mmW', 'WWWWWWWWWW', '..........'],
	'finite-sets': ['..........', '.WWWWWWWW.', 'WttttttttW', 'WWWWWWWWWW', 'WyyPyypyrW', 'WtttyytttW', 'WttttttttW', 'WWWWWWWWWW', '..........', '..........'],
	countable: ['WWW.......', '..W.WWW...', '.W....W.W.', '.W...W..W.', 'WWW.WW..W.', 'w...w...w.', 'w...w...w.', 'w...w...w.', 'w...w...w.', '..........'],
	division: ['..........', '.rr.rr.r..', 'rrrrrrrrr.', 'WWWWWWWWWW', '.wTwTwTwT.', '.wwwwwwww.', '..wTwTww..', '...wwww...', '..........', '..........'],
	primes: ['....P.....', '...PpP....', '...PLp..P.', '.P.Ppp.PpP', 'PpPPpp.PLp', 'PLpPppPPpp', 'SSSSSSSSSS', '.SSSSSSSS.', '..........', '..........'],
	modular: ['....r.....', '...rrr....', '..rrrrr...', '.sssssss..', '.sLLkLLs..', '.sLLkLLs..', '.sLLkkLs..', '.sLLLLLs..', '.sssssss..', '.sssSsss..'],
	counting: ['.GhG..GhG.', 'GGrGGGGrGG', '.GGG..GGG.', '..W....W..', '.GhG..GhG.', 'GrGGGGGrGG', '.GGG..GGG.', '..W....W..', '..........', '..........'],
	'alternating-sums': ['w........w', 'wWWWWWWWWw', 'wrrr.LLL.w', 'w.r...L..w', 'w.........', 'w........w', 'w........w', 'w........w', 'w........w', '..........'],
	inequalities: ['........SS', '.......SSS', 'ww.....ttt', '.wwww.....', '..SSwwww..', '.SSSS.Ww..', 'tttttt.W..', '.......W..', '.....WWWW.', '..........'],
	convergence: ['..........', '....YY....', '...YYYY...', '..........', '....TT....', '...TTTT...', '..TTTLTT..', '.TTTTTTTT.', 'TTTTTLTTTT', '..........'],
	series: ['....S.....', '...sls....', '..sslss...', '..sssss...', '.sllllls..', '.sssssss..', 'slllllllls', 'ssssssssss', 'SSSSSSSSSS', '..........'],
	cardinality: ['.RRRRRRRR.', '.RYRYRYRR.', '.RRRRRRRR.', '.RYRyRYRR.', '.RRRRRRRR.', '.RyRYRyRR.', '.RRRRRRRR.', '.RYRRRYRR.', '.RRRkkRRR.', '.RRRkkRRR.'],
	'cardinal-arithmetic': ['..........', '..tttttttt', '..tWtWtWtW', '..tttttttt', '..tWtWtWtW', '..tttttttt', 'tt.tWtWtWt', 'Wt.ttttttt', 'tt........', '..........'],
	probability: ['..........', 'LLLLL.....', 'LkLLL.....', 'LLkLLLLLLL', 'LLLkLkLLLL', 'lllllLLLLL', '.....LLkLL', '.....LkLkL', '.....lllll', '..........'],
	orders: ['w.T...T..w', 'wT.T.T.T.w', 'w...T...Tw', 'wT.Tp.T.Tw', 'w.T.ppTG.w', 'wT.T.T.T.w', 'w...T...Tw', 'wT.T.T.T.w', 'w.T...T..w', '..........'],
	// Gym topics without a world of their own.
	recurrences: ['..........', '...TTTT...', '..T....T..', '.T..TT..T.', '.T.T..T.T.', '.T.T.TT.T.', '.T..T...T.', '..T....T..', 'GGGTTTTGGG', '..........'],
	pigeonhole: ['WWWWWWWWWW', 'W.kk.W.kkW', 'WkkykWkkyW', 'WWWWWWWWWW', 'W....W.kkW', 'W....WkkyW', 'WWWWWWWWWW', '..........', '..........', '..........'],
	invariants: ['....WW....', '.wwwwwwww.', '.w..WW..w.', 'ss..WW..ss', 'ss..WW..ss', 'tt..WW..tt', '....WW....', '..WWWWWW..', '..........', '..........'],
	gym: ['..........', '..........', 'SS......SS', 'SS......SS', 'SSwwwwwwSS', 'SS......SS', 'SS......SS', '..........', '..........', '..........'],
	'inductive-sets': ['GG..GG..GG', 'Gw..wG..wG', '.w..w...w.', '..ww....w.', '...w...w..', '....w.w...', '.....w....', '.....W....', '.....W....', '.....W....']
};

/** For each world, one path per colour in a 10x10 box: [{ fill, d }]. */
export const WORLD_ICONS = Object.fromEntries(
	Object.entries(SPRITES).map(([id, rows]) => {
		const by = {};
		rows.forEach((row, y) => [...row].forEach((c, x) => c !== '.' && (by[c] = (by[c] ?? '') + `M${x} ${y}h1v1h-1z`)));
		return [id, Object.entries(by).map(([c, d]) => ({ key: c, fill: COLOURS[c], d }))];
	})
);
