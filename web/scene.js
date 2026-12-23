// The pixel landscape behind the pages, one place per kind of page (setPlace): a valley (home), pine
// hills (map), mountains (gym), a lake (lessons); under a day sky (light theme) or a night sky (dark).
// Small things live in it: a cottage with a smoking chimney in the valley, birds by day, fireflies and
// the odd shooting star by night, wildflowers, a boat on the lake.
//
// The look comes from three things. The scene is drawn small, a few screen pixels per art pixel, and
// scaled up without smoothing (image-rendering: pixelated); every art pixel is a whole number of
// device pixels, so the grid stays even. Each material has a ramp of eight colours, and the shader
// works out only how light a pixel is, then picks between two neighbouring colours of the ramp with
// an 8x8 Bayer pattern (ordered dithering). Soft things, like a glow or a cloud's edge, dither
// between two materials the same way.
//
// It moves slowly and draws ten frames a second at most; it stops while the tab is hidden, while
// the page covers it (setLive(false)), and with reduced motion, where it draws one still frame.

const ART_PIXEL = 3; // CSS pixels per art pixel (rounded to whole device pixels)
const FPS = 10;

// Ramps, dark to light: sky, land, light (sun, moon, stars, clouds, smoke), wood, and warm
// (roofs, flowers, lit windows, fireflies).
export const DAY = [
	['#3d6ea6', '#4a7db5', '#5a8cc2', '#6e9ecf', '#86b1da', '#a2c4e4', '#c2d8ec', '#e2ecf3'],
	['#24402f', '#2f4f39', '#3d6045', '#4f7352', '#668863', '#7f9e78', '#9eb594', '#bfccb2'],
	['#d9b46e', '#e5c584', '#eed49c', '#f4e1b4', '#f8eacb', '#fbf2de', '#fdf8ee', '#ffffff'],
	['#2e1d12', '#3f2817', '#55361e', '#6d4626', '#875a32', '#a3713f', '#bf8c55', '#d9aa73'],
	['#4a1f2a', '#7a2c33', '#a83d39', '#cf5e3c', '#e58a45', '#f0b052', '#f6d066', '#fcee9a']
];
export const NIGHT = [
	['#04060d', '#080c18', '#0e1527', '#151f37', '#1d2a47', '#273757', '#334567', '#415577'],
	['#03050b', '#070b16', '#0c1222', '#121a2f', '#19243d', '#212e4c', '#2a395b', '#34466b'],
	['#30406a', '#4a5d8a', '#6a7fab', '#8ea2c8', '#b0c1e0', '#cfdbf0', '#e7eefa', '#ffffff'],
	['#06050a', '#0e0b10', '#171218', '#211a20', '#2c2329', '#382d33', '#463840', '#55444c'],
	['#2a1420', '#4a1f2a', '#7a2c33', '#b4553a', '#e58a45', '#f0b052', '#f6d066', '#fcee9a']
];

const VERT = `#version 300 es
in vec2 pos;
void main() { gl_Position = vec4(pos, 0.0, 1.0); }`;

const FRAG = `#version 300 es
precision highp float;
uniform vec2 uRes;      // art pixels
uniform float uTime;
uniform float uNight;   // 0 day, 1 night
uniform int uPlace;     // 0 valley, 1 forest, 2 mountains, 3 lake
uniform vec3 uPal[40];  // five ramps of eight
out vec4 color;

float hash(vec2 p) { return fract(sin(dot(p, vec2(127.1, 311.7))) * 43758.5453); }
float noise(vec2 p) {
	vec2 i = floor(p), f = fract(p);
	vec2 u = f * f * (3.0 - 2.0 * f);
	return mix(mix(hash(i), hash(i + vec2(1, 0)), u.x), mix(hash(i + vec2(0, 1)), hash(i + vec2(1, 1)), u.x), u.y);
}
float fbm(vec2 p) {
	float v = 0.0, a = 0.5;
	for (int i = 0; i < 5; i++) { v += a * noise(p); p *= 2.03; a *= 0.5; }
	return v;
}
// Ordered dithering threshold in [0, 1): the 8x8 Bayer matrix, built from the bits of x and x^y.
float bayer(ivec2 p) {
	int x = p.x & 7, y = p.y & 7, v = x ^ y;
	int b = ((v & 1) << 5) | ((x & 1) << 4) | ((v & 2) << 2) | ((x & 2) << 1) | ((v & 4) >> 1) | ((x & 4) >> 2);
	return (float(b) + 0.5) / 64.0;
}
// A ridge's height at x (0..1 across, in screen heights), by place; below 0, no ridge.
float ridge(float x, float k, float aspect) {
	float n = fbm(vec2(x * aspect * (1.3 + k * 0.8) + k * 7.31 + float(uPlace) * 19.0, k * 3.7));
	if (uPlace == 1) return 0.46 - 0.07 * k + 0.10 * n;
	if (uPlace == 2) {
		float m = 1.0 - abs(2.0 * fbm(vec2(x * aspect * (0.9 + k * 0.5) + k * 5.1, k * 2.3 + 40.0)) - 1.0);
		return 0.40 - 0.07 * k + (0.34 - 0.06 * k) * m * m;
	}
	if (uPlace == 3) {
		if (k == 2.0) return -1.0;
		if (k > 2.0) return 0.11 - 0.05 * (k - 3.0) + 0.05 * n;
	}
	float valley = (0.09 + 0.035 * k) * exp(-pow((x - 0.5) / (0.13 + 0.05 * k), 2.0));
	return 0.50 - 0.075 * k + 0.13 * n - valley;
}
// A pine on ridge k, if this pixel is in one: 0 outside, else 1 + 0.5 on its lit side.
float pine(vec2 px, float k, float aspect) {
	float w = 7.0 + k;
	float cell = floor((px.x + k * 37.0) / w);
	float hc = hash(vec2(cell, k * 13.0));
	if (hc < 0.3) return 0.0;
	float cx = cell * w - k * 37.0 + w * 0.5 + floor((hash(vec2(cell, k)) - 0.5) * 3.0);
	float ground = floor(ridge(cx / uRes.x, k, aspect) * uRes.y);
	float top = ground + 8.0 + floor(hc * (6.0 + 4.0 * k));
	float y = px.y;
	if (y < ground - 2.0 || y > top) return 0.0;
	float dx = px.x - cx;
	if (y < ground + 2.0) return abs(dx) < 1.0 ? 1.0 : 0.0; // trunk
	float u = top - y; // tiers: each widens, then steps back in
	float hw = floor(mod(u, 5.0) * 0.55 + u * 0.22) + 0.5;
	if (abs(dx) > hw) return 0.0;
	return dx < 0.0 ? 1.5 : 1.0;
}

void main() {
	ivec2 ip = ivec2(gl_FragCoord.xy);
	vec2 uv = gl_FragCoord.xy / uRes;           // 0..1, y up
	float aspect = uRes.x / uRes.y;
	float t = uTime;
	float d = bayer(ip);

	// Sky: lighter towards the horizon.
	int mat = 0;
	float lum = mix(mix(0.95, 0.55, uNight), mix(0.18, 0.02, uNight), smoothstep(0.2, 1.0, uv.y));

	// Clouds (thin at night): where they are dense enough for this pixel's threshold.
	vec2 cq = vec2(uv.x * aspect * 2.4 + t * 0.006, uv.y * 7.0);
	// Clouds are the sky's own lightest colours, shaded lighter on top.
	float cloud = smoothstep(0.55, 0.68, fbm(cq)) * smoothstep(0.45, 0.7, uv.y) * mix(1.0, 0.5, uNight);
	if (cloud > d) lum = mix(0.80, 0.62, uNight) + 0.2 * smoothstep(0.55, 0.75, fbm(cq + vec2(0.0, -0.15)));

	// Sun by day, a crescent moon by night, with a dithered glow.
	// Upper left, in the margin beside a page's card; on a narrow screen, near the edge.
	vec2 c = vec2(max(0.09 * aspect, 0.07), 0.8);
	float r = length(vec2(uv.x * aspect, uv.y) - c);
	float rad = 0.055;
	// The glow stays close: pale dots thinning out to two radii.
	float glow = smoothstep(rad * 2.2, rad, r) * mix(0.55, 0.4, uNight);
	if (r > rad && glow > d) { mat = 2; lum = mix(0.72, 0.35, uNight); }
	if (r < rad) {
		float bite = length(vec2(uv.x * aspect, uv.y) - c - vec2(0.022, 0.012));
		if (uNight < 0.5 || bite > rad * 0.92) { mat = 2; lum = mix(0.5 + 0.35 * (1.0 - r / rad), 0.9 + 0.1 * (1.0 - r / rad), uNight); }
	}

	// Stars: single pixels, twinkling slowly; a few bright ones.
	if (uNight > 0.5 && uv.y > 0.3 && mat == 0) {
		float h = hash(vec2(ip));
		if (h > 0.993) {
			float tw = 0.55 + 0.45 * sin(t * (0.6 + h * 2.0) + h * 40.0);
			mat = 2; lum = 0.45 + 0.55 * tw * (h > 0.9992 ? 1.0 : 0.7);
		}
	}

	vec2 px = floor(gl_FragCoord.xy);
	// Birds by day: three, crossing slowly, wings up and down.
	if (uNight < 0.5) for (int i = 0; i < 3; i++) {
		float fi = float(i);
		float bx = floor(mod(t * 2.5 + fi * 97.0, uRes.x + 40.0) - 20.0);
		float by = floor(uRes.y * (0.64 + 0.06 * fi) + 3.0 * sin(t * 0.35 + fi * 2.0));
		vec2 q = px - vec2(bx + (fi == 1.0 ? 5.0 : 0.0), by);
		float up = mod(floor(t * 3.0 + fi), 2.0) > 0.5 ? 1.0 : -1.0;
		if ((q.y == 0.0 && abs(q.x) == 1.0) || (abs(q.x) == 2.0 && q.y == up) || (q.x == 0.0 && q.y == -1.0)) { mat = 1; lum = 0.06; }
	}
	// A shooting star now and then by night: a short streak with a fading tail.
	if (uNight > 0.5 && mat == 0) {
		float n = floor(t / 11.0), s = t - n * 11.0;
		if (s < 1.0) {
			vec2 a = vec2(0.15 + 0.7 * hash(vec2(n, 5.0)), 0.72 + 0.22 * hash(vec2(n, 6.0))) * uRes;
			vec2 dir = normalize(vec2(-1.0, -0.5));
			vec2 rel = px + 0.5 - (a + dir * s * 70.0);
			float along = -dot(rel, dir), off = abs(rel.x * dir.y - rel.y * dir.x);
			if (off < 0.6 && along >= 0.0 && along < 16.0 && 1.0 - along / 16.0 > d) { mat = 2; lum = 0.95; }
		}
	}

	// The lake: the sky again, upside down and in streaks, rippling slowly.
	if (uPlace == 3 && uv.y < 0.37) {
		mat = 0;
		float my = 0.74 - uv.y;
		lum = mix(mix(0.95, 0.55, uNight), mix(0.18, 0.02, uNight), smoothstep(0.2, 1.0, my)) - 0.08;
		float row = floor(gl_FragCoord.y);
		float streak = hash(vec2(floor(gl_FragCoord.x / 9.0 + t * 0.4 * (hash(vec2(row, 3.0)) - 0.5)), row));
		if (streak > 0.86) lum += 0.12;
		if (streak < 0.08) lum -= 0.10;
		if (uNight > 0.5 && hash(vec2(ip)) > 0.995) { mat = 2; lum = 0.35; }
	}

	// Where the cottage stands: the middle of the valley, on the middle hills.
	float hx = floor(uRes.x * 0.5);
	float hg = floor(ridge(hx / uRes.x, 2.0, aspect) * uRes.y);

	// Ridges, far to near: each nearer one darker; a lit rim on top, a little texture.
	for (int i = 0; i < 5; i++) {
		float k = float(i);
		float h = ridge(uv.x, k, aspect);
		// By the lake the far hills stand on its far shore.
		if (uv.y < h && !(uPlace == 3 && k < 2.0 && uv.y < 0.37)) {
			mat = 1;
			float near = k / 4.0;
			lum = mix(mix(0.85, 0.80, uNight), mix(0.18, 0.06, uNight), near);
			float rim = 1.0 - smoothstep(0.0, 3.0 / uRes.y, h - uv.y);
			lum += 0.14 * rim;
			lum += 0.06 * (fbm(gl_FragCoord.xy * vec2(0.08, 0.2) + k * 11.0) - 0.5);
			// Snow on the far peaks.
			if (uPlace == 2 && k < 2.0 && uv.y > 0.52 - 0.05 * k + 0.04 * fbm(gl_FragCoord.xy * 0.15)) lum = mix(0.97, 0.75, uNight) - 0.12 * k;
		}
		// Pines along the nearer ridges of the forest and the lakeside.
		if ((uPlace == 1 && k > 0.0) || (uPlace == 3 && k > 2.0) || (uPlace == 2 && k > 2.0)) {
			float p = pine(gl_FragCoord.xy, k, aspect);
			if (p > 0.0) {
				mat = 1;
				lum = mix(mix(0.70, 0.66, uNight), mix(0.10, 0.03, uNight), k / 4.0) - 0.08 + 0.07 * (p - 1.0);
			}
		}
		// Wildflowers in the nearest meadow: single warm pixels.
		if (i == 4 && (uPlace == 0 || uPlace == 3) && uNight < 0.5 && uv.y < h - 2.0 / uRes.y) {
			float fh = hash(px * 1.3 + 7.0);
			if (fh > 0.991) {
				float f = fract(fh * 91.0);
				if (f < 0.3) { mat = 2; lum = 1.0; } else { mat = 4; lum = 0.45 + 0.55 * f; }
			}
		}
		// A cottage in the valley, between the middle hills and the nearer ones.
		if (i == 2 && uPlace == 0) {
			vec2 q = px - vec2(hx, hg);
			float dim = mix(1.0, 0.45, uNight);
			if (abs(q.x) <= 6.0 && q.y >= -1.0 && q.y <= 6.0) {
				mat = 3; lum = (q.x < 0.0 ? 0.72 : 0.55) * dim;
				if (q.y == 6.0) lum = 0.3 * dim;
				if (abs(q.x) <= 1.0 && q.y <= 3.0) lum = 0.12;
				if (abs(abs(q.x) - 3.5) <= 0.5 && q.y >= 3.0 && q.y <= 4.0) { mat = uNight > 0.5 ? 4 : 0; lum = uNight > 0.5 ? 0.9 : 0.12; }
			}
			float ry = q.y - 7.0;
			if (ry >= 0.0 && ry <= 7.0 && abs(q.x) <= 8.0 - ry) { mat = 4; lum = ((q.x < 0.0 ? 0.36 : 0.24) - (ry == 0.0 ? 0.1 : 0.0)) * dim; }
			if (q.x >= 3.0 && q.x <= 4.0 && q.y >= 10.0 && q.y <= 14.0) { mat = 3; lum = 0.28 * dim; }
		}
	}

	// Smoke from the cottage's chimney: puffs that rise, drift and thin out.
	if (uPlace == 0) for (int i = 0; i < 6; i++) {
		float p = fract(t * 0.06 + float(i) / 6.0);
		vec2 c = vec2(hx + 4.0 + p * 8.0 + 1.2 * sin(t * 0.5 + float(i) * 2.0), hg + 15.0 + p * 22.0);
		if (length(px + 0.5 - c) < 0.8 + p * 2.4 && (1.0 - p) * 0.85 > d) { mat = 2; lum = mix(0.62, 0.32, uNight) - 0.1 * p; }
	}
	// A boat on the lake, drifting, with its reflection.
	if (uPlace == 3) {
		vec2 q = px - vec2(floor(uRes.x * (0.12 + 0.025 * sin(t * 0.04))), floor(uRes.y * 0.2));
		float dim = mix(1.0, 0.5, uNight);
		if (q.y >= 0.0 && q.y <= 1.0 && abs(q.x) <= 4.0 + q.y) { mat = 3; lum = (0.3 + 0.25 * q.y) * dim; }
		if (q.x == 0.0 && q.y >= 2.0 && q.y <= 11.0) { mat = 3; lum = 0.25 * dim; }
		if (q.x >= 1.0 && q.y >= 3.0 && q.y <= 11.0 && q.x <= (11.0 - q.y) * 0.6) { mat = 2; lum = mix(0.92, 0.5, uNight); }
		if (q.y < 0.0 && q.y >= -3.0 && abs(q.x) <= 4.0 + q.y && mod(q.x + q.y, 2.0) == 0.0) { mat = 3; lum = 0.22 * dim; }
	}
	// Fireflies by night, low over the grass, blinking.
	if (uNight > 0.5 && uPlace != 2) for (int i = 0; i < 18; i++) {
		float fi = float(i);
		vec2 c = floor(vec2(hash(vec2(fi, 1.0)), 0.04 + 0.26 * hash(vec2(fi, 2.0))) * uRes + vec2(6.0 * sin(t * 0.3 + fi), 3.0 * sin(t * 0.23 + fi * 1.7)));
		float on = sin(t * (0.8 + hash(vec2(fi, 3.0))) + fi * 5.0);
		if (on > 0.3 && px == c) { mat = 4; lum = 0.7 + 0.3 * on; }
	}

	// Lightness to one of eight colours, dithered between neighbours.
	float level = clamp(lum, 0.0, 1.0) * 7.0 + (d - 0.5) * 0.92;
	int idx = clamp(int(floor(level + 0.5)), 0, 7);
	color = vec4(uPal[mat * 8 + idx], 1.0);
}`;

const rgb = (hex) => [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16) / 255);

export function createScene() {
	const canvas = document.createElement('canvas');
	canvas.className = 'scene';
	canvas.setAttribute('aria-hidden', 'true');
	const gl = canvas.getContext('webgl2', { antialias: false, alpha: false, preserveDrawingBuffer: false, powerPreference: 'low-power' });
	if (!gl) return { canvas: null, setLive() {}, setPlace() {} };

	const shader = (type, src) => {
		const s = gl.createShader(type);
		gl.shaderSource(s, src);
		gl.compileShader(s);
		if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s));
		return s;
	};
	const prog = gl.createProgram();
	gl.attachShader(prog, shader(gl.VERTEX_SHADER, VERT));
	gl.attachShader(prog, shader(gl.FRAGMENT_SHADER, FRAG));
	gl.linkProgram(prog);
	gl.useProgram(prog);
	gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
	gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
	const pos = gl.getAttribLocation(prog, 'pos');
	gl.enableVertexAttribArray(pos);
	gl.vertexAttribPointer(pos, 2, gl.FLOAT, false, 0, 0);
	const u = Object.fromEntries(['uRes', 'uTime', 'uNight', 'uPal', 'uPlace'].map((n) => [n, gl.getUniformLocation(prog, n)]));

	const root = document.documentElement;
	const night = () => root.classList.contains('dark');
	const still = () => root.classList.contains('reduce-motion') || matchMedia('(prefers-reduced-motion: reduce)').matches;
	let live = true;
	let frame = 0;
	let last = 0;
	const start = performance.now() - 60000 * Math.random(); // not the same sky every visit

	function size() {
		const dpr = devicePixelRatio || 1;
		const scale = Math.max(1, Math.round(ART_PIXEL * dpr)); // device pixels per art pixel
		const w = Math.ceil((innerWidth * dpr) / scale);
		const h = Math.ceil((innerHeight * dpr) / scale);
		if (canvas.width !== w || canvas.height !== h) {
			canvas.width = w;
			canvas.height = h;
			canvas.style.width = `${(w * scale) / dpr}px`;
			canvas.style.height = `${(h * scale) / dpr}px`;
			gl.viewport(0, 0, w, h);
		}
	}
	function palette() {
		const isNight = night();
		gl.uniform1f(u.uNight, isNight ? 1 : 0);
		gl.uniform3fv(u.uPal, (isNight ? NIGHT : DAY).flat().flatMap(rgb));
	}
	function draw(now) {
		size();
		gl.uniform2f(u.uRes, canvas.width, canvas.height);
		gl.uniform1f(u.uTime, (now - start) / 1000);
		gl.drawArrays(gl.TRIANGLES, 0, 3);
	}
	function tick(now) {
		frame = 0;
		if (!live || document.hidden || still()) return;
		frame = requestAnimationFrame(tick);
		if (now - last < 1000 / FPS) return;
		last = now;
		draw(now);
	}
	function wake() {
		draw(performance.now());
		if (!frame) frame = requestAnimationFrame(tick);
	}

	palette();
	new MutationObserver(() => (palette(), wake())).observe(root, { attributes: true, attributeFilter: ['class'] });
	addEventListener('resize', wake);
	document.addEventListener('visibilitychange', wake);
	requestAnimationFrame(wake);

	return {
		canvas,
		/** Whether the scene is in view and should move (false: one still frame stays). */
		setLive(on) {
			live = on;
			wake();
		},
		/** Which landscape: 0 valley, 1 pine hills, 2 mountains, 3 lake. */
		setPlace(n) {
			gl.uniform1i(u.uPlace, n);
			wake();
		}
	};
}
