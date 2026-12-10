import os

def replica(lane, lanes):
    r = 1
    s = lane
    total = lane * lanes
    while s < total:
        r |= r << s
        s <<= 1
    return r

_cap_consts = {}

def swar_cap(items, W, tv):
    lane = tv.bit_length() + 2
    key = (W, lane)
    consts = _cap_consts.get(key)
    if consts is None:
        rep = replica(lane, W + 1)
        consts = (rep, rep << (lane - 1), (1 << (lane * (W + 1))) - 1)
        if W <= 2000:
            _cap_consts[key] = consts
    rep, H, full = consts
    dp = 0
    lm1 = lane - 1
    for w, v in items:
        b = (dp + v * rep) << (w * lane)
        t = ((b | H) - dp) & H
        m = t - (t >> lm1)
        dp = (dp ^ ((dp ^ b) & m)) & full
    return (dp >> (lane * W)) & ((1 << lane) - 1)

def frontier(items, W):
    pts = [(0, 0)]
    for w, v in items:
        cand = [(pw + w, pv + v) for pw, pv in pts if pw + w <= W]
        merged = []
        i = j = 0
        mv = -1
        while i < len(pts) or j < len(cand):
            if j >= len(cand) or (i < len(pts) and pts[i][0] <= cand[j][0]):
                p = pts[i]
                i += 1
            else:
                p = cand[j]
                j += 1
            if p[1] > mv:
                mv = p[1]
                merged.append(p)
        pts = merged
    return pts[-1][1]

def swar_val(items, W, tv, maxw):
    lane = ((W + maxw).bit_length() + 9) // 8 * 8
    rep = replica(lane, tv + 1)
    H = rep << (lane - 1)
    full = (1 << (lane * (tv + 1))) - 1
    inf = W + 1
    dp = (inf * rep) ^ inf
    low = {}
    lm1 = lane - 1
    limit = lane * (tv + 9)
    for w, v in items:
        lm = low.get(v)
        if lm is None:
            lm = (inf * replica(lane, v)) & ((1 << (v * lane)) - 1)
            low[v] = lm
        b = ((dp + w * rep) << (v * lane)) | lm
        t = ((dp | H) - b) & H
        m = t - (t >> lm1)
        dp ^= (dp ^ b) & m
        if dp.bit_length() > limit:
            dp &= full
    dp &= full
    nbytes = lane // 8
    raw = dp.to_bytes(nbytes * (tv + 1), 'little')
    for v in range(tv, -1, -1):
        if int.from_bytes(raw[v * nbytes:(v + 1) * nbytes], 'little') <= W:
            return v
    return 0

def bnb(items, W, cap=6000):
    items = sorted(items, key=lambda p: p[1] / p[0], reverse=True)
    n = len(items)
    pw = [0] * (n + 1)
    pv = [0] * (n + 1)
    for i in range(n):
        pw[i + 1] = pw[i] + items[i][0]
        pv[i + 1] = pv[i] + items[i][1]
    best = 0
    cw = 0
    cv = 0
    for w, v in items:
        if cw + w <= W:
            cw += w
            cv += v
    best = cv
    for w, v in items:
        if v > best:
            best = v
    from _bisect import bisect_right
    nodes = [0]
    stack = [(0, 0, 0)]
    while stack:
        i, cw, cv = stack.pop()
        nodes[0] += 1
        if nodes[0] > cap:
            return -1
        if cv > best:
            best = cv
        if i >= n:
            continue
        room = W - cw
        j = bisect_right(pw, pw[i] + room, i + 1, n + 1) - 1
        bound = cv + (pv[j] - pv[i])
        if j < n:
            rem = room - (pw[j] - pw[i])
            bound += rem * items[j][1] / items[j][0]
        if bound <= best + 1e-9:
            continue
        stack.append((i + 1, cw, cv))
        w, v = items[i]
        if cw + w <= W:
            stack.append((i + 1, cw + w, cv + v))
    return best

def mitm(items, W, tv):
    n = len(items)
    h = n // 2
    vb = tv.bit_length()
    vmask = (1 << vb) - 1
    left = [0]
    for w, v in items[:h]:
        d = (w << vb) | v
        left += [s + d for s in left if (s >> vb) + w <= W]
    right = [0]
    for w, v in items[h:]:
        d = (w << vb) | v
        right += [s + d for s in right if (s >> vb) + w <= W]
    right.sort()
    rw = []
    rv = []
    mv = -1
    for s in right:
        v = s & vmask
        if v > mv:
            mv = v
            rw.append(s >> vb)
            rv.append(v)
    from _bisect import bisect_right
    best = 0
    for s in left:
        k = bisect_right(rw, W - (s >> vb)) - 1
        t = (s & vmask) + rv[k]
        if t > best:
            best = t
    return best

def solve_case(ws, vs, W):
    if sum(ws) <= W:
        return sum(vs)
    items = [(w, v) for w, v in zip(ws, vs) if w <= W and v]
    if not items:
        return 0
    tw = 0
    tv = 0
    for w, v in items:
        tw += w
        tv += v
    if tw <= W:
        return tv
    n = len(items)
    if W <= 4000 and n > 4 * W + 64:
        groups = {}
        for w, v in items:
            g = groups.get(w)
            if g is None:
                groups[w] = [v]
            else:
                g.append(v)
        items = []
        for w, g in groups.items():
            k = W // w
            if len(g) > k:
                g.sort(reverse=True)
                del g[k:]
            items += [(w, v) for v in g]
        n = len(items)
        tv = 0
        for w, v in items:
            tv += v
    lane_c = tv.bit_length() + 2
    cap_cost = n * W * lane_c
    val_cost = n * tv * 56
    if min(cap_cost, val_cost) > 1200000 and n <= 300:
        a = tv / tw
        avg_v = tv / n
        resid = 0.0
        for w, v in items:
            r = v - a * w
            if r < 0:
                r = -r
            if r > resid:
                resid = r
        if resid > 0.5 * avg_v:
            r = bnb(items, W)
            if r >= 0:
                return r
            if n <= 34:
                return mitm(items, W, tv)
        elif n <= 34:
            return mitm(items, W, tv)
    if cap_cost <= val_cost and W * lane_c <= 4000000:
        return swar_cap(items, W, tv)
    if tv * 64 <= 4000000:
        return swar_val(items, W, tv, max(w for w, v in items))
    r = bnb(items, W, 20000)
    if r >= 0:
        return r
    return frontier(items, W)

def main():
    name = os.listdir('/input')[0]
    with open('/input/' + name, 'rb') as f:
        data = f.read()
    nums = list(map(int, data.split()))
    out = []
    i = 1
    t = nums[0] if nums else 0
    for _ in range(t):
        n = nums[i]
        W = nums[i + 1]
        i += 2
        ws = nums[i:i + 2 * n:2]
        vs = nums[i + 1:i + 2 * n:2]
        i += 2 * n
        out.append(str(solve_case(ws, vs, W)))
    stem = name[:-3] if name.endswith('.in') else name
    fd = os.open('/output/' + stem + '.out', os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    os.write(fd, ('\n'.join(out) + '\n').encode())
    os.close(fd)
    os._exit(0)

main()
