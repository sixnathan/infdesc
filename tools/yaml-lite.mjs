// A small YAML reader for the subset used by content/*/world.yaml and level front matter:
//   key: value                      plain, 'single' or "double" quoted scalars
//   key: [a, b, {id: x, reason: "y"}]   flow sequences / mappings (nestable)
//   key: |  (or >)                  block scalars, indented continuation lines
//   key:                            followed by an indented block sequence (`- item`) or mapping
//   # comments
// Scalars stay strings except true/false/null and plain integers. Throws on anything else.

export function parseYaml(text, where = 'yaml') {
	const lines = text.replace(/\r\n?/g, '\n').split('\n');
	const p = { lines, i: 0, where };
	const value = parseBlock(p, 0);
	skipBlank(p);
	if (p.i < lines.length) fail(p, 'unexpected content');
	return value ?? {};
}

function fail(p, msg) {
	throw new Error(`${p.where}:${p.i + 1}: ${msg}`);
}

const indentOf = (line) => line.match(/^ */)[0].length;
const isBlank = (line) => /^\s*(#.*)?$/.test(line);

function skipBlank(p) {
	while (p.i < p.lines.length && isBlank(p.lines[p.i])) p.i++;
}

// Parses the block (mapping or sequence) whose lines are indented by at least `min`.
function parseBlock(p, min) {
	skipBlank(p);
	if (p.i >= p.lines.length) return null;
	const indent = indentOf(p.lines[p.i]);
	if (indent < min) return null;
	if (p.lines[p.i].slice(indent).startsWith('- ') || p.lines[p.i].trim() === '-') return parseSeq(p, indent);
	return parseMap(p, indent);
}

function parseSeq(p, indent) {
	const out = [];
	for (;;) {
		skipBlank(p);
		if (p.i >= p.lines.length) break;
		const line = p.lines[p.i];
		const ind = indentOf(line);
		if (ind < indent) break;
		if (ind > indent) fail(p, 'bad indentation in sequence');
		const rest = line.slice(ind);
		if (!(rest.startsWith('- ') || rest === '-')) break;
		const item = rest.slice(2);
		if (item.trim() === '') {
			p.i++;
			out.push(parseBlock(p, indent + 1));
		} else if (/^[A-Za-z_][\w.-]*\s*:(\s|$)/.test(item)) {
			// A mapping starting on the dash line: re-read it as a block indented past the dash.
			p.lines[p.i] = ' '.repeat(ind + 2) + item;
			out.push(parseMap(p, ind + 2));
		} else {
			p.i++;
			out.push(parseInline(p, item));
		}
	}
	return out;
}

function parseMap(p, indent) {
	const out = {};
	for (;;) {
		skipBlank(p);
		if (p.i >= p.lines.length) break;
		const line = p.lines[p.i];
		const ind = indentOf(line);
		if (ind < indent) break;
		if (ind > indent) fail(p, 'bad indentation');
		const m = line.slice(ind).match(/^([A-Za-z_][\w.-]*)\s*:(?:\s+(.*))?$/);
		if (!m) fail(p, `expected "key: value", got ${JSON.stringify(line.trim())}`);
		const [, key, raw = ''] = m;
		if (key in out) fail(p, `duplicate key ${key}`);
		p.i++;
		const v = stripComment(raw).trim();
		if (v === '') out[key] = parseBlock(p, indent + 1);
		else if (/^[|>][+-]?$/.test(v)) out[key] = blockScalar(p, indent, v);
		else out[key] = parseInline(p, raw);
	}
	return out;
}

function blockScalar(p, indent, style) {
	const body = [];
	let blockIndent = null;
	while (p.i < p.lines.length) {
		const line = p.lines[p.i];
		if (line.trim() === '') {
			body.push('');
			p.i++;
			continue;
		}
		const ind = indentOf(line);
		if (ind <= indent) break;
		blockIndent ??= ind;
		if (ind < blockIndent) fail(p, 'bad indentation in block scalar');
		body.push(line.slice(blockIndent));
		p.i++;
	}
	while (body.length && body[body.length - 1] === '') body.pop();
	let text = style[0] === '|' ? body.join('\n') : foldLines(body);
	if (!style.endsWith('-')) text += '\n';
	return text;
}

function foldLines(lines) {
	let out = '';
	for (const l of lines) out += l === '' ? '\n' : (out && !out.endsWith('\n') ? ' ' : '') + l;
	return out;
}

function stripComment(s) {
	let q = null;
	for (let i = 0; i < s.length; i++) {
		const c = s[i];
		if (q) {
			if (c === '\\' && q === '"') i++;
			else if (c === q) q = null;
		} else if (c === '"' || c === "'") q = c;
		else if (c === '#' && (i === 0 || /\s/.test(s[i - 1]))) return s.slice(0, i);
	}
	return s;
}

function parseInline(p, raw) {
	const s = stripComment(raw).trim();
	const st = { s, i: 0 };
	const v = flowValue(p, st, false);
	ws(st);
	if (st.i < s.length) fail(p, `unexpected ${JSON.stringify(s.slice(st.i))}`);
	return v;
}

function ws(st) {
	while (st.i < st.s.length && /\s/.test(st.s[st.i])) st.i++;
}

function flowValue(p, st, inFlow) {
	ws(st);
	const c = st.s[st.i];
	if (c === '[') {
		st.i++;
		const out = [];
		ws(st);
		if (st.s[st.i] === ']') {
			st.i++;
			return out;
		}
		for (;;) {
			out.push(flowValue(p, st, true));
			ws(st);
			if (st.s[st.i] === ',') st.i++;
			else if (st.s[st.i] === ']') {
				st.i++;
				return out;
			} else fail(p, 'expected , or ] in flow sequence');
		}
	}
	if (c === '{') {
		st.i++;
		const out = {};
		ws(st);
		if (st.s[st.i] === '}') {
			st.i++;
			return out;
		}
		for (;;) {
			ws(st);
			const km = st.s.slice(st.i).match(/^([A-Za-z_][\w.-]*)\s*:\s*/);
			if (!km) fail(p, 'expected key: in flow mapping');
			st.i += km[0].length;
			out[km[1]] = flowValue(p, st, true);
			ws(st);
			if (st.s[st.i] === ',') st.i++;
			else if (st.s[st.i] === '}') {
				st.i++;
				return out;
			} else fail(p, 'expected , or } in flow mapping');
		}
	}
	if (c === '"') {
		let j = st.i + 1;
		let out = '';
		while (j < st.s.length && st.s[j] !== '"') {
			if (st.s[j] === '\\') {
				const e = st.s[++j];
				out += { n: '\n', t: '\t', '"': '"', '\\': '\\' }[e] ?? e;
			} else out += st.s[j];
			j++;
		}
		if (j >= st.s.length) fail(p, 'unterminated string');
		st.i = j + 1;
		return out;
	}
	if (c === "'") {
		let j = st.i + 1;
		let out = '';
		for (;;) {
			if (j >= st.s.length) fail(p, 'unterminated string');
			if (st.s[j] === "'") {
				if (st.s[j + 1] === "'") {
					out += "'";
					j += 2;
					continue;
				}
				break;
			}
			out += st.s[j++];
		}
		st.i = j + 1;
		return out;
	}
	const stop = inFlow ? /[,\]}]/ : /$^/;
	let j = st.i;
	while (j < st.s.length && !stop.test(st.s[j])) j++;
	const word = st.s.slice(st.i, j).trim();
	st.i = j;
	if (word === 'true') return true;
	if (word === 'false') return false;
	if (word === 'null' || word === '~' || word === '') return null;
	if (/^-?\d+$/.test(word)) return Number(word);
	return word;
}
