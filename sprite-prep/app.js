'use strict';
(() => {
  const $ = id => document.getElementById(id);
  const dropzone = $('dropzone'), fileInput = $('fileInput'), sampleBtn = $('sampleBtn');
  const frameWEl = $('frameW'), frameHEl = $('frameH'), sliceModeEl = $('sliceMode');
  const gridOpts = $('gridOpts'), gridColsEl = $('gridCols'), gridRowsEl = $('gridRows');
  const colorsEl = $('colors'), colorsVal = $('colorsVal');
  const tolEl = $('tolerance'), tolVal = $('tolVal');
  const prefixEl = $('prefix'), sheetColsEl = $('sheetCols');
  const sheetCanvas = $('sheetCanvas'), animCanvas = $('animCanvas');
  const statsEl = $('stats'), fpsEl = $('fps'), fpsVal = $('fpsVal'), animToggle = $('animToggle');
  const dlZipBtn = $('dlZipBtn'), dlSheetBtn = $('dlSheetBtn'), dlJsonBtn = $('dlJsonBtn');
  const langBtn = $('langBtn');

  // Language auto-detection
  let isEn = !(navigator.language || '').toLowerCase().startsWith('ja');
  function applyLang() {
    document.body.classList.toggle('en', isEn);
    document.documentElement.lang = isEn ? 'en' : 'ja';
    langBtn.textContent = isEn ? '日本語' : 'English';
  }
  langBtn.addEventListener('click', () => { isEn = !isEn; applyLang(); });
  applyLang();

  let srcCanvas = null;
  let result = null; // { sheetCanvas, frames: Canvas[], manifest, prefix }
  let animPlaying = true, animIdx = 0, animTimer = null;

  // --- Minimal CRC32 + Uncompressed ZIP builder (zero dependencies) ---
  const crcTable = (() => {
    const t = new Uint32Array(256);
    for (let i = 0; i < 256; i++) {
      let c = i;
      for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
      t[i] = c >>> 0;
    }
    return t;
  })();
  function crc32(bytes) {
    let c = 0xffffffff;
    for (let i = 0; i < bytes.length; i++) c = crcTable[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
    return (c ^ 0xffffffff) >>> 0;
  }
  function buildZip(entries) {
    const enc = new TextEncoder();
    const localParts = [], centralParts = [];
    let offset = 0;
    for (const { name, data } of entries) {
      const nBytes = enc.encode(name);
      const crc = crc32(data);
      const lh = new DataView(new ArrayBuffer(30 + nBytes.length));
      lh.setUint32(0, 0x04034b50, true);
      lh.setUint16(4, 20, true);
      lh.setUint16(8, 0, true); // store
      lh.setUint32(14, crc, true);
      lh.setUint32(18, data.length, true);
      lh.setUint32(22, data.length, true);
      lh.setUint16(26, nBytes.length, true);
      new Uint8Array(lh.buffer, 30).set(nBytes);
      localParts.push(new Uint8Array(lh.buffer), data);

      const ch = new DataView(new ArrayBuffer(46 + nBytes.length));
      ch.setUint32(0, 0x02014b50, true);
      ch.setUint16(4, 20, true);
      ch.setUint16(6, 20, true);
      ch.setUint32(16, crc, true);
      ch.setUint32(20, data.length, true);
      ch.setUint32(24, data.length, true);
      ch.setUint16(28, nBytes.length, true);
      ch.setUint32(42, offset, true);
      new Uint8Array(ch.buffer, 46).set(nBytes);
      centralParts.push(new Uint8Array(ch.buffer));
      offset += 30 + nBytes.length + data.length;
    }
    const cdSize = centralParts.reduce((s, a) => s + a.length, 0);
    const eocd = new DataView(new ArrayBuffer(22));
    eocd.setUint32(0, 0x06054b50, true);
    eocd.setUint16(8, entries.length, true);
    eocd.setUint16(10, entries.length, true);
    eocd.setUint32(12, cdSize, true);
    eocd.setUint32(16, offset, true);
    return new Blob([...localParts, ...centralParts, new Uint8Array(eocd.buffer)], { type: 'application/zip' });
  }

  // --- Image Processing (ported from sprite_prep.py) ---
  function detectEdgeBgColor(data, w, h) {
    const counts = new Map();
    const add = (x, y) => {
      const i = (y * w + x) * 4;
      if (data[i + 3] <= 128) return;
      const key = ((data[i] >> 3) << 10) | ((data[i + 1] >> 3) << 5) | (data[i + 2] >> 3);
      counts.set(key, (counts.get(key) || 0) + 1);
    };
    for (let x = 0; x < w; x++) { add(x, 0); add(x, h - 1); }
    for (let y = 0; y < h; y++) { add(0, y); add(w - 1, y); }
    if (!counts.size) return [255, 255, 255];
    let bestKey = 0, bestC = -1;
    for (const [k, c] of counts) if (c > bestC) { bestC = c; bestKey = k; }
    return [(((bestKey >> 10) & 31) << 3) + 4, (((bestKey >> 5) & 31) << 3) + 4, ((bestKey & 31) << 3) + 4];
  }

  function removeBackground(imgData, tol) {
    const w = imgData.width, h = imgData.height;
    const d = new Uint8ClampedArray(imgData.data);
    let borderTrans = 0;
    for (let x = 0; x < w; x++) {
      if (d[(x) * 4 + 3] < 16) borderTrans++;
      if (d[((h - 1) * w + x) * 4 + 3] < 16) borderTrans++;
    }
    if (borderTrans > w) return new ImageData(d, w, h);

    const [tr, tg, tb] = detectEdgeBgColor(d, w, h);
    const tolSq = tol * tol;
    const visited = new Uint8Array(w * h);
    const q = new Int32Array(w * h);
    let head = 0, tail = 0;

    const tryPush = (x, y) => {
      const idx = y * w + x;
      if (visited[idx]) return;
      const i = idx * 4;
      const dr = d[i] - tr, dg = d[i + 1] - tg, db = d[i + 2] - tb;
      if (d[i + 3] < 16 || (dr * dr + dg * dg + db * db) <= tolSq) {
        visited[idx] = 1;
        q[tail++] = idx;
      }
    };
    for (let x = 0; x < w; x++) { tryPush(x, 0); tryPush(x, h - 1); }
    for (let y = 0; y < h; y++) { tryPush(0, y); tryPush(w - 1, y); }

    while (head < tail) {
      const idx = q[head++];
      const i = idx * 4;
      d[i] = d[i + 1] = d[i + 2] = d[i + 3] = 0;
      const x = idx % w, y = (idx / w) | 0;
      if (x > 0) tryPush(x - 1, y);
      if (x + 1 < w) tryPush(x + 1, y);
      if (y > 0) tryPush(x, y - 1);
      if (y + 1 < h) tryPush(x, y + 1);
    }
    return new ImageData(d, w, h);
  }

  function trimBox(d, w, h, x0, y0, x1, y1) {
    let minX = x1, maxX = x0 - 1, minY = y1, maxY = y0 - 1;
    for (let y = y0; y < y1; y++) {
      for (let x = x0; x < x1; x++) {
        if (d[(y * w + x) * 4 + 3] >= 16) {
          if (x < minX) minX = x;
          if (x > maxX) maxX = x;
          if (y < minY) minY = y;
          if (y > maxY) maxY = y;
        }
      }
    }
    return maxX >= minX ? [minX, minY, maxX + 1, maxY + 1] : null;
  }

  function findAutoBoxes(d, w, h, gap = 3, minSize = 8) {
    const visited = new Uint8Array(w * h);
    const q = new Int32Array(w * h);
    const boxes = [];
    for (let sy = 0; sy < h; sy++) {
      for (let sx = 0; sx < w; sx++) {
        const sIdx = sy * w + sx;
        if (visited[sIdx] || d[sIdx * 4 + 3] < 16) continue;
        let head = 0, tail = 0;
        visited[sIdx] = 1; q[tail++] = sIdx;
        let minX = sx, maxX = sx, minY = sy, maxY = sy;
        while (head < tail) {
          const idx = q[head++];
          const cx = idx % w, cy = (idx / w) | 0;
          if (cx < minX) minX = cx; if (cx > maxX) maxX = cx;
          if (cy < minY) minY = cy; if (cy > maxY) maxY = cy;
          for (let dy = -gap; dy <= gap; dy++) {
            const ny = cy + dy;
            if (ny < 0 || ny >= h) continue;
            for (let dx = -gap; dx <= gap; dx++) {
              const nx = cx + dx;
              if (nx < 0 || nx >= w) continue;
              const nIdx = ny * w + nx;
              if (!visited[nIdx] && d[nIdx * 4 + 3] >= 16) {
                visited[nIdx] = 1; q[tail++] = nIdx;
              }
            }
          }
        }
        if (maxX - minX + 1 >= minSize && maxY - minY + 1 >= minSize) {
          boxes.push([minX, minY, maxX + 1, maxY + 1]);
        }
      }
    }
    boxes.sort((a, b) => ((a[1] >> 5) - (b[1] >> 5)) || (a[0] - b[0]));
    return boxes;
  }

  // Median-cut quantization on opaque pixels
  function quantizeColors(imgData, maxColors) {
    if (maxColors <= 0) return imgData;
    const d = new Uint8ClampedArray(imgData.data);
    const pixels = [];
    for (let i = 0; i < d.length; i += 4) {
      if (d[i + 3] >= 128) pixels.push([d[i], d[i + 1], d[i + 2]]);
    }
    if (!pixels.length) return imgData;

    const boxes = [pixels];
    while (boxes.length < maxColors) {
      let bestIdx = -1, bestRange = 0, bestCh = 0;
      for (let b = 0; b < boxes.length; b++) {
        const pts = boxes[b];
        if (pts.length < 2) continue;
        for (let ch = 0; ch < 3; ch++) {
          let mn = 255, mx = 0;
          for (let p = 0; p < pts.length; p++) {
            if (pts[p][ch] < mn) mn = pts[p][ch];
            if (pts[p][ch] > mx) mx = pts[p][ch];
          }
          if (mx - mn > bestRange) { bestRange = mx - mn; bestIdx = b; bestCh = ch; }
        }
      }
      if (bestIdx < 0 || bestRange === 0) break;
      const target = boxes.splice(bestIdx, 1)[0];
      target.sort((a, b) => a[bestCh] - b[bestCh]);
      const mid = target.length >> 1;
      boxes.push(target.slice(0, mid), target.slice(mid));
    }

    const palette = boxes.map(pts => {
      let r = 0, g = 0, b = 0;
      for (const p of pts) { r += p[0]; g += p[1]; b += p[2]; }
      const n = pts.length;
      return [(r / n) | 0, (g / n) | 0, (b / n) | 0];
    });

    for (let i = 0; i < d.length; i += 4) {
      if (d[i + 3] < 128) { d[i] = d[i + 1] = d[i + 2] = d[i + 3] = 0; continue; }
      d[i + 3] = 255;
      const r = d[i], g = d[i + 1], b = d[i + 2];
      let best = palette[0], bestDist = 1e9;
      for (let p = 0; p < palette.length; p++) {
        const c = palette[p];
        const dist = (r - c[0]) ** 2 + (g - c[1]) ** 2 + (b - c[2]) ** 2;
        if (dist < bestDist) { bestDist = dist; best = c; }
      }
      d[i] = best[0]; d[i + 1] = best[1]; d[i + 2] = best[2];
    }
    return new ImageData(d, imgData.width, imgData.height);
  }

  function processImage() {
    if (!srcCanvas) return;
    const w = srcCanvas.width, h = srcCanvas.height;
    const sCtx = srcCanvas.getContext('2d');
    const clean = removeBackground(sCtx.getImageData(0, 0, w, h), Number(tolEl.value));
    const cleanCanvas = document.createElement('canvas');
    cleanCanvas.width = w; cleanCanvas.height = h;
    cleanCanvas.getContext('2d').putImageData(clean, 0, 0);

    let boxes = [];
    if (sliceModeEl.value === 'grid') {
      const gc = Math.max(1, Number(gridColsEl.value) || 1);
      const gr = Math.max(1, Number(gridRowsEl.value) || 1);
      const cw = w / gc, ch = h / gr;
      for (let r = 0; r < gr; r++) {
        for (let c = 0; c < gc; c++) {
          const tb = trimBox(clean.data, w, h, Math.round(c * cw), Math.round(r * ch), Math.round((c + 1) * cw), Math.round((r + 1) * ch));
          if (tb && (tb[2] - tb[0] >= 4) && (tb[3] - tb[1] >= 4)) boxes.push(tb);
        }
      }
    } else {
      boxes = findAutoBoxes(clean.data, w, h, 3, 8);
      if (!boxes.length) {
        const tb = trimBox(clean.data, w, h, 0, 0, w, h);
        if (tb) boxes.push(tb);
      }
    }

    const fw = Math.max(4, Math.min(256, Number(frameWEl.value) || 24));
    const fh = Math.max(4, Math.min(256, Number(frameHEl.value) || 24));
    const maxColors = Number(colorsEl.value) || 0;
    const prefix = (prefixEl.value || 'sprite').replace(/[^a-zA-Z0-9_-]/g, '_');

    const frames = boxes.map(([x0, y0, x1, y1]) => {
      const sw = x1 - x0, sh = y1 - y0;
      const scale = Math.min(fw / sw, fh / sh);
      const nw = Math.max(1, Math.round(sw * scale)), nh = Math.max(1, Math.round(sh * scale));
      const fc = document.createElement('canvas');
      fc.width = fw; fc.height = fh;
      const fctx = fc.getContext('2d');
      fctx.imageSmoothingEnabled = false;
      const ox = Math.floor((fw - nw) / 2), oy = Math.floor((fh - nh) / 2);
      fctx.drawImage(cleanCanvas, x0, y0, sw, sh, ox, oy, nw, nh);
      if (maxColors > 0) {
        const qd = quantizeColors(fctx.getImageData(0, 0, fw, fh), maxColors);
        fctx.putImageData(qd, 0, 0);
      }
      return fc;
    });

    const cols = Math.max(1, Math.min(Number(sheetColsEl.value) || 8, Math.max(1, frames.length)));
    const rows = Math.max(1, Math.ceil(frames.length / cols));
    sheetCanvas.width = cols * fw;
    sheetCanvas.height = rows * fh;
    const shCtx = sheetCanvas.getContext('2d');
    shCtx.clearRect(0, 0, sheetCanvas.width, sheetCanvas.height);

    const manifestFrames = [];
    frames.forEach((f, idx) => {
      const c = idx % cols, r = Math.floor(idx / cols);
      const x = c * fw, y = r * fh;
      shCtx.drawImage(f, x, y);
      const fname = `${prefix}_${String(idx).padStart(2, '0')}.png`;
      manifestFrames.push({ index: idx, name: `${prefix}_${String(idx).padStart(2, '0')}`, x, y, w: fw, h: fh, file: `frames/${fname}` });
    });

    const zoom = Math.max(2, Math.min(8, Math.floor(360 / Math.max(sheetCanvas.width, sheetCanvas.height))));
    sheetCanvas.style.width = `${sheetCanvas.width * zoom}px`;
    sheetCanvas.style.height = `${sheetCanvas.height * zoom}px`;

    animCanvas.width = fw; animCanvas.height = fh;
    const aZoom = Math.max(3, Math.min(8, Math.floor(144 / Math.max(fw, fh))));
    animCanvas.style.width = `${fw * aZoom}px`;
    animCanvas.style.height = `${fh * aZoom}px`;

    const manifest = {
      prefix, sheet: `${prefix}_sheet.png`, frameWidth: fw, frameHeight: fh,
      columns: cols, rows, count: frames.length, frames: manifestFrames
    };
    result = { frames, manifest, prefix };
    animIdx = 0;

    statsEl.innerHTML = isEn
      ? `<span>Frames: <b>${frames.length}</b></span><span>Frame: <b>${fw}×${fh}</b></span><span>Sheet: <b>${sheetCanvas.width}×${sheetCanvas.height}</b></span>`
      : `<span>検出数: <b>${frames.length}</b></span><span>1コマ: <b>${fw}×${fh}</b></span><span>シート: <b>${sheetCanvas.width}×${sheetCanvas.height}</b></span>`;
    dlZipBtn.disabled = dlSheetBtn.disabled = dlJsonBtn.disabled = frames.length === 0;
    restartAnim();
  }

  function restartAnim() {
    if (animTimer) clearInterval(animTimer);
    if (!result || !result.frames.length) return;
    const drawFrame = () => {
      const ctx = animCanvas.getContext('2d');
      ctx.clearRect(0, 0, animCanvas.width, animCanvas.height);
      ctx.drawImage(result.frames[animIdx % result.frames.length], 0, 0);
    };
    drawFrame();
    if (animPlaying) {
      const ms = Math.max(40, Math.round(1000 / (Number(fpsEl.value) || 8)));
      animTimer = setInterval(() => { animIdx = (animIdx + 1) % result.frames.length; drawFrame(); }, ms);
    }
  }

  function loadImageFile(file) {
    if (!file) return;
    const img = new Image();
    img.onload = () => {
      srcCanvas = document.createElement('canvas');
      srcCanvas.width = img.width; srcCanvas.height = img.height;
      srcCanvas.getContext('2d').drawImage(img, 0, 0);
      if (typeof gtag === 'function') gtag('event', 'sprite_prep_load');
      processImage();
    };
    img.src = URL.createObjectURL(file);
  }

  // Built-in 4-frame sample sprite sheet (zero CORS/network needed)
  function loadSample() {
    srcCanvas = document.createElement('canvas');
    srcCanvas.width = 256; srcCanvas.height = 64;
    const ctx = srcCanvas.getContext('2d');
    ctx.fillStyle = '#ffffff';
    ctx.fillRect(0, 0, 256, 64);
    for (let f = 0; f < 4; f++) {
      const cx = f * 64 + 32, cy = 34 + (f % 2 === 1 ? -3 : 0);
      // Wings
      ctx.fillStyle = '#38bdf8';
      ctx.beginPath(); ctx.ellipse(cx, cy + 2, 20, 8 + (f === 2 ? 2 : 0), 0, 0, Math.PI * 2); ctx.fill();
      // Body
      ctx.fillStyle = '#0f172a';
      ctx.beginPath(); ctx.ellipse(cx, cy, 8, 18, 0, 0, Math.PI * 2); ctx.fill();
      // Cockpit
      ctx.fillStyle = '#facc15';
      ctx.beginPath(); ctx.arc(cx, cy - 5, 4, 0, Math.PI * 2); ctx.fill();
      // Thruster
      ctx.fillStyle = f % 2 === 0 ? '#f97316' : '#ef4444';
      ctx.fillRect(cx - 4, cy + 16, 8, 6 + (f % 2) * 3);
    }
    prefixEl.value = 'tsubame';
    processImage();
  }

  function canvasToBytes(canvas) {
    return new Promise(res => canvas.toBlob(async blob => res(new Uint8Array(await blob.arrayBuffer())), 'image/png'));
  }
  function triggerDownload(blob, filename) {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = filename;
    a.click();
  }

  // Events
  dropzone.addEventListener('click', () => fileInput.click());
  fileInput.addEventListener('change', e => loadImageFile(e.target.files[0]));
  dropzone.addEventListener('dragover', e => { e.preventDefault(); dropzone.classList.add('drag'); });
  dropzone.addEventListener('dragleave', () => dropzone.classList.remove('drag'));
  dropzone.addEventListener('drop', e => { e.preventDefault(); dropzone.classList.remove('drag'); loadImageFile(e.dataTransfer.files[0]); });
  sampleBtn.addEventListener('click', loadSample);

  sliceModeEl.addEventListener('change', () => {
    gridOpts.style.display = sliceModeEl.value === 'grid' ? 'flex' : 'none';
    processImage();
  });
  [frameWEl, frameHEl, gridColsEl, gridRowsEl, prefixEl, sheetColsEl].forEach(el => el.addEventListener('change', processImage));
  colorsEl.addEventListener('input', () => { colorsVal.textContent = colorsEl.value; processImage(); });
  tolEl.addEventListener('input', () => { tolVal.textContent = tolEl.value; processImage(); });
  fpsEl.addEventListener('input', () => { fpsVal.textContent = fpsEl.value; restartAnim(); });
  animToggle.addEventListener('click', () => { animPlaying = !animPlaying; restartAnim(); });

  dlSheetBtn.addEventListener('click', async () => {
    if (!result) return;
    const b = await canvasToBytes(sheetCanvas);
    triggerDownload(new Blob([b], { type: 'image/png' }), `${result.prefix}_sheet.png`);
  });
  dlJsonBtn.addEventListener('click', () => {
    if (!result) return;
    triggerDownload(new Blob([JSON.stringify(result.manifest, null, 2)], { type: 'application/json' }), `${result.prefix}_sprites.json`);
  });
  dlZipBtn.addEventListener('click', async () => {
    if (!result) return;
    if (typeof gtag === 'function') gtag('event', 'sprite_prep_download_zip');
    const entries = [
      { name: `${result.prefix}_sheet.png`, data: await canvasToBytes(sheetCanvas) },
      { name: `${result.prefix}_sprites.json`, data: new TextEncoder().encode(JSON.stringify(result.manifest, null, 2)) },
    ];
    for (let i = 0; i < result.frames.length; i++) {
      entries.push({ name: result.manifest.frames[i].file, data: await canvasToBytes(result.frames[i]) });
    }
    triggerDownload(buildZip(entries), `${result.prefix}_sprites.zip`);
  });
})();
