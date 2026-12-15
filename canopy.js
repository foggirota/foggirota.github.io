// A small canopy of flexible filaments, swaying in a gusty wind, leaning on each other and
// parting around the pointer. Someone lives behind them.
// Each stem is a chain of beads, and every disc on screen is one of them. The beads are overdamped,
//   dX/dt = F - K D4 X,   with D4 the discrete fourth derivative of a clamped-free beam,
// so stems lag and relax but cannot vibrate. Bending is solved implicitly over the whole chain at
// once, which gives a smooth deflection from root to tip; then the bead spacing is restored.
(() => {
  const dialog = document.getElementById("meadow");
  const canvas = dialog.querySelector("canvas");
  const ctx = canvas.getContext("2d");
  const calm = matchMedia("(prefers-reduced-motion: reduce)");

  const ROWS = 5, BEADS = 26, LEVELS = 64, DT = 1 / 120;
  const RATE = 1.4;            // how quickly a bent stem relaxes (1/s); sets the stiffness K
  const SPEED = 14;          // fastest bead motion, in radii per second
  const GAP = 3.3;           // distance between stems in a row, in radii
  const TOUCH = 2.2;         // distance at which neighbours start to push, in radii
  const REACH = 4.4;         // size of the pointer, in radii
  // Colours by height, root to tip.
  const STOPS = [[0, 12, 52, 38], [.18, 18, 80, 46], [.36, 34, 114, 52], [.54, 66, 150, 58],
                 [.72, 112, 184, 70], [.88, 164, 212, 92], [1, 212, 236, 138]];

  // One implicit step of bending, X -> (I + DT K D4)^-1 X, as a small matrix shared by all stems.
  const n = BEADS - 1, BEND = (() => {
    const K = RATE * n ** 4 / 12.36;                              // 12.36: slowest mode of a clamped-free beam
    const B = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => j === i ? 1 : j === i - 1 ? -2 : j === i - 2 ? 1 : 0));
    const A = B.map((_, i) => [...B.map((_, j) => (i === j ? 1 : 0) + DT * K * B.reduce((t, row) => t + row[i] * row[j], 0)),
                               ...B.map((_, j) => i === j ? 1 : 0)]);
    for (let c = 0; c < n; c++) {
      const v = A[c][c];
      for (let j = 0; j < 2 * n; j++) A[c][j] /= v;
      for (let i = 0; i < n; i++) if (i !== c) { const m = A[i][c]; for (let j = 0; j < 2 * n; j++) A[i][j] -= m * A[c][j]; }
    }
    return Float64Array.from(A.flatMap(row => row.slice(n)));
  })();
  const ux = new Float64Array(n), uy = new Float64Array(n), vx = new Float64Array(n), vy = new Float64Array(n);

  let W, H, dpr, R, L, seg, nF, N, perRow, x, y, fx, fy, rootX, rootY, sprites, half;
  let quality = 1, slow = 16, frames = 0;
  let time = 0, last = 0, acc = 0, raf = 0;
  const ptr = { on: false, push: 0, moved: 0, rise: 7, x: 0, y: 0, tx: 0, ty: 0 };
  const ant = { x: 0, dir: -1, leg: 0, rest: 0 };

  function colour(s) {
    let k = 1;
    while (k < STOPS.length - 1 && s > STOPS[k][0]) k++;
    const a = STOPS[k - 1], b = STOPS[k], f = (s - a[0]) / (b[0] - a[0]);
    return [1, 2, 3].map(i => a[i] + (b[i] - a[i]) * f);
  }

  // All discs sit in one image, one per colour level: browsers draw from a single source much faster.
  function makeSprites() {
    half = Math.ceil(R * dpr) + 1;
    sprites = document.createElement("canvas");
    sprites.width = 2 * half * LEVELS; sprites.height = 2 * half;
    const g = sprites.getContext("2d");
    for (let i = 0; i < LEVELS; i++) {
      const col = colour(i / (LEVELS - 1)), X = (2 * i + 1) * half;
      const tone = m => `rgb(${col.map(v => Math.min(255, v * m) | 0)})`;
      const grad = g.createRadialGradient(X - half * .2, half * .65, 0, X, half, R * dpr);
      grad.addColorStop(0, tone(1.08)); grad.addColorStop(.7, tone(1)); grad.addColorStop(1, tone(.8));
      g.fillStyle = grad;
      g.beginPath(); g.arc(X, half, R * dpr, 0, 7); g.fill();
    }
  }

  function build() {
    W = dialog.clientWidth; H = dialog.clientHeight;
    L = Math.min(H * .56, 430, Math.max(W * .85, 260));
    R = L / 21;
    perRow = Math.ceil(W / (GAP * R)) + 8;                        // a few stems beyond each edge
    nF = perRow * ROWS; N = nF * BEADS;
    x = new Float32Array(N); y = new Float32Array(N); fx = new Float32Array(N); fy = new Float32Array(N);
    rootX = new Float32Array(nF); rootY = new Float32Array(nF); seg = new Float32Array(nF);
    for (let f = 0; f < nF; f++) {
      const r = Math.floor(f / perRow), c = f % perRow;          // row 0 is the farthest
      rootX[f] = (c - 4 + r * .4 % 1) * GAP * R + (Math.random() - .5) * .6 * R;
      rootY[f] = H - (ROWS - 1 - r) * R * 1.1;
      seg[f] = L * (.9 + .2 * Math.random()) / (BEADS - 1);
      for (let b = 0, i = f * BEADS; b < BEADS; b++, i++) { x[i] = rootX[f]; y[i] = rootY[f] - b * seg[f]; }
    }
    ant.x = antHome(); ant.dir = -1; ant.rest = 0;
    resolution(Math.min(devicePixelRatio || 1, 1.5) * quality);
  }

  function resolution(d) {
    dpr = d; canvas.width = W * dpr; canvas.height = H * dpr;
    makeSprites();
  }

  // Wind load: a mean breeze plus slow gusts travelling over the canopy.
  function wind(X, t) {
    const k = 1 / L, g = .5 * Math.sin(1.5 * X * k - 1.1 * t) + .25 * Math.sin(2.7 * X * k - 1.7 * t + 1.3)
      + .25 * Math.sin(.6 * X * k - .5 * t + 4);
    return L * (calm.matches ? .3 + .05 * g : .32 + .44 * g);
  }

  // Neighbours in a row push each other sideways, softly, where they get close at the same height.
  function contacts() {
    const reach = TOUCH * R, gain = 14;
    for (let f = 0; f < nF - 1; f++) {
      if ((f + 1) % perRow === 0) continue;
      const a = f * BEADS, b = a + BEADS;
      let k = 0;
      for (let i = 1; i < BEADS; i++) {
        const Y = y[a + i];
        while (k < BEADS - 2 && y[b + k + 1] > Y) k++;
        const w = (y[b + k] - Y) / Math.max(y[b + k] - y[b + k + 1], 1e-3);
        if (w < 0 || w > 1.5) continue;
        const u = Math.min(w, 1), pen = reach - (x[b + k] + (x[b + k + 1] - x[b + k]) * u - x[a + i]);
        if (pen <= 0) continue;
        const F = gain * Math.min(pen, 2 * R);
        fx[a + i] -= F; fx[b + k] += F * (1 - u); fx[b + k + 1] += F * u;
      }
    }
  }

  // The ant strolls to and fro along the ground behind the stems, with an occasional pause.
  // On the right on wide screens; nearer the middle on an upright phone, well clear of the edge.
  const antHome = () => Math.min(W * (W < H ? .6 : .8), W - 6 * R);
  function walk() {
    if (ant.rest > 0) { ant.rest -= DT; return; }
    ant.x += ant.dir * .6 * R * DT; ant.leg += 9 * DT;
    const home = antHome();
    if (Math.abs(ant.x - home) > 3 * R && (ant.x - home) * ant.dir > 0) { ant.dir *= -1; ant.rest = .5 + Math.random(); }
    else if (Math.random() < .15 * DT) ant.rest = .4 + 1.2 * Math.random();
  }

  function step() {
    time += DT;
    walk();
    for (let f = 0; f < nF; f++) {
      const u = wind(rootX[f], time);
      for (let b = 0, i = f * BEADS; b < BEADS; b++, i++) { fx[i] = u * b / (BEADS - 1); fy[i] = 0; }
    }
    contacts();

    // The pointer's push builds up gently and fades once it leaves or rests, so the grass always stands up again.
    const still = !ptr.on || time - ptr.moved > 1.2;
    ptr.push += ((still ? 0 : 1) - ptr.push) * (still ? 1.2 : ptr.rise) * DT;
    ptr.x += (ptr.tx - ptr.x) * 10 * DT; ptr.y += (ptr.ty - ptr.y) * 10 * DT;
    if (ptr.push > .01) {
      const A = REACH * R, P = 75 * ptr.push;
      for (let i = 0; i < N; i++) {
        const dx = x[i] - ptr.x, dy = y[i] - ptr.y, d2 = dx * dx + dy * dy;
        if (d2 >= A * A) continue;
        const d = Math.sqrt(d2) + .25 * R, q = P * (A - Math.sqrt(d2)) / d;
        fx[i] += q * dx; fy[i] += q * dy;
      }
    }

    // Move the beads: loads, then implicit bending, a speed limit for the stem, and the bead spacing.
    for (let f = 0; f < nF; f++) {
      const o = f * BEADS + 1, l = seg[f];
      for (let i = 0; i < n; i++) {                               // displacements from the upright stem
        ux[i] = x[o + i] - rootX[f] + fx[o + i] * DT;
        uy[i] = y[o + i] - rootY[f] + (i + 1) * l + fy[o + i] * DT;
      }
      let top = 0;
      for (let i = 0; i < n; i++) {
        let X = 0, Y = 0;
        for (let j = 0, m = i * n; j < n; j++, m++) { X += BEND[m] * ux[j]; Y += BEND[m] * uy[j]; }
        vx[i] = X + rootX[f] - x[o + i]; vy[i] = Y + rootY[f] - (i + 1) * l - y[o + i];
        top = Math.max(top, Math.hypot(vx[i], vy[i]));
      }
      const lim = SPEED * R * DT, c = lim * Math.tanh(top / lim) / (top || 1);
      let px = x[o - 1], py = y[o - 1];
      for (let i = 0; i < n; i++) {
        const dx = x[o + i] + vx[i] * c - px, dy = y[o + i] + vy[i] * c - py, d = l / (Math.hypot(dx, dy) || 1);
        px = x[o + i] = px + dx * d; py = y[o + i] = py + dy * d;
      }
    }
  }

  function draw() {
    const D = 2 * half, soil = ROWS * 1.5 * R;                   // the ground line, just behind the last row
    ctx.clearRect(0, 0, canvas.width, canvas.height);
    ctx.fillStyle = `rgb(${STOPS[0].slice(1)})`;
    ctx.fillRect(0, (H - soil) * dpr, canvas.width, soil * dpr);
    drawAnt(H - soil);
    for (let i = 0; i < N; i++) {
      const h = Math.max(0, Math.min(1, (H - y[i]) / (L * 1.1)));
      ctx.drawImage(sprites, (h * (LEVELS - 1) | 0) * D, 0, D, D, x[i] * dpr - half, y[i] * dpr - half, D, D);
    }
  }

  // A small black ant seen from the side, feet on the ground line: gaster, waist, thorax, head, six legs.
  function drawAnt(ground) {
    const s = R * dpr * .5;
    ctx.save();
    ctx.translate(ant.x * dpr, ground * dpr - .8 * s); ctx.scale(-ant.dir, 1);     // drawn facing left
    ctx.fillStyle = ctx.strokeStyle = "#141414"; ctx.lineCap = ctx.lineJoin = "round";
    ctx.lineWidth = Math.max(1, .11 * s);
    for (let k = 0; k < 6; k++) {                                 // alternating tripods; far legs paler
      const j = k % 3, far = k > 2, ph = ant.leg + (j === 1 ? Math.PI : 0) + (far ? Math.PI : 0);
      const hip = (j - 1) * .28 * s, foot = [-1.05, -.05, 1.0][j] * s + Math.sin(ph) * .2 * s + (far ? .12 * s : 0);
      const lift = Math.max(0, Math.cos(ph)) * .12 * s, knee = hip + (foot - hip) * .45;
      ctx.globalAlpha = far ? .55 : 1;
      ctx.beginPath(); ctx.moveTo(hip, .1 * s); ctx.lineTo(knee, -.32 * s); ctx.lineTo(foot, .8 * s - lift); ctx.stroke();
    }
    ctx.globalAlpha = 1;
    ctx.beginPath(); ctx.ellipse(1.25 * s, .02 * s, .62 * s, .42 * s, -.2, 0, 7); ctx.fill();   // gaster
    ctx.beginPath(); ctx.arc(.62 * s, .02 * s, .13 * s, 0, 7); ctx.fill();                       // waist
    ctx.beginPath(); ctx.ellipse(0, 0, .52 * s, .22 * s, .08, 0, 7); ctx.fill();                // thorax
    ctx.beginPath(); ctx.ellipse(-.78 * s, -.1 * s, .3 * s, .25 * s, -.2, 0, 7); ctx.fill();     // head
    ctx.beginPath(); ctx.moveTo(-.85 * s, -.3 * s); ctx.lineTo(-.95 * s, -.85 * s); ctx.lineTo(-1.45 * s, -.75 * s); ctx.stroke();  // elbowed antenna
    ctx.globalAlpha = .55;
    ctx.beginPath(); ctx.moveTo(-.75 * s, -.3 * s); ctx.lineTo(-.8 * s, -.88 * s); ctx.lineTo(-1.3 * s, -.85 * s); ctx.stroke();
    ctx.restore();
  }

  function frame(now) {
    // If the device cannot keep up, draw at a lower resolution.
    slow += (Math.min(now - last, 100) - slow) * .1;
    if (++frames > 20 && slow > 19.5 && quality > .45) {
      quality *= .8; frames = 0; slow = 16;
      resolution(Math.min(devicePixelRatio || 1, 1.5) * quality);
    }
    acc = Math.min(acc + (now - last) / 1000, .04); last = now;
    while (acc >= DT) { step(); acc -= DT; }
    draw();
    raf = requestAnimationFrame(frame);
  }

  function move(e) {
    ptr.rise = e.pointerType === "mouse" ? 7 : 14;                 // a finger should feel immediate
    ptr.tx = e.clientX; ptr.ty = e.clientY; ptr.moved = time;
    if (ptr.push < .05) { ptr.x = ptr.tx; ptr.y = ptr.ty; }
    ptr.on = true;
  }
  const leave = () => { ptr.on = false; };
  canvas.addEventListener("pointerdown", move);
  canvas.addEventListener("pointermove", move);
  canvas.addEventListener("pointerleave", leave);
  canvas.addEventListener("pointercancel", leave);
  canvas.addEventListener("pointerup", e => { if (e.pointerType !== "mouse") leave(); });
  addEventListener("resize", () => { if (dialog.open) build(); });

  document.getElementById("grass").addEventListener("click", () => {
    dialog.showModal();
    document.documentElement.style.overflow = "hidden";
    ptr.on = false; ptr.push = 0; build();
    if (window.goatcounter && goatcounter.count) goatcounter.count({ path: "touch-grass", title: "Easter egg: touch grass", event: true });
    for (let i = 0; i < 240; i++) step();                         // start from a developed state
    acc = 0; frames = 0; slow = 16; last = performance.now(); raf = requestAnimationFrame(frame);
  });
  dialog.querySelector("button").addEventListener("click", () => dialog.close());
  dialog.addEventListener("close", () => { cancelAnimationFrame(raf); document.documentElement.style.overflow = ""; });
})();
