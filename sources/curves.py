# Turns a dense polygon outline into clean Bezier contours a designer can edit: straight runs stay lines, round runs
# become as few cubic curves as fit within half a unit, with points at the corners and at the extremes.
import numpy as np

CORNER = 7.0      # a turn sharper than this, in degrees, is a corner
LINE = 24.0        # a segment longer than this is a straight line
ERROR = .5


def _unit(v):
    n = np.hypot(*v)
    return v / n if n else v


def _snap(t):
    """A direction within 2.5 degrees of level or upright becomes exactly level or upright."""
    if abs(t[1]) < .044:
        return np.array([np.sign(t[0]), 0.])
    if abs(t[0]) < .044:
        return np.array([0., np.sign(t[1])])
    return t


def _bez(p, t):
    t = t[:, None]
    return (1 - t) ** 3 * p[0] + 3 * t * (1 - t) ** 2 * p[1] + 3 * t * t * (1 - t) * p[2] + t ** 3 * p[3]


def _fit(pts, t1, t2, depth=0):
    """Cubic curves through pts (Schneider), leaving along t1 and arriving against t2."""
    d = np.r_[0, np.cumsum(np.hypot(*np.diff(pts, axis=0).T))]
    L = d[-1]
    if len(pts) < 3 or L < 1.5:
        return [(pts[0], pts[0] + t1 * L / 3, pts[-1] + t2 * L / 3, pts[-1])]
    u, best = d / L, None
    for _ in range(12):
        b0, b1, b2, b3 = (1 - u) ** 3, 3 * u * (1 - u) ** 2, 3 * u * u * (1 - u), u ** 3
        A1, A2 = b1[:, None] * t1, b2[:, None] * t2
        rhs = pts - (b0 + b1)[:, None] * pts[0] - (b2 + b3)[:, None] * pts[-1]
        C = np.array([[np.sum(A1 * A1), np.sum(A1 * A2)], [np.sum(A1 * A2), np.sum(A2 * A2)]])
        X = np.array([np.sum(A1 * rhs), np.sum(A2 * rhs)])
        a = np.linalg.solve(C, X) if abs(np.linalg.det(C)) > 1e-9 else np.array([L / 3, L / 3])
        if a[0] < .02 * L or a[1] < .02 * L or max(a) > 1.5 * L:
            a = np.array([L / 3, L / 3])
        p = np.array([pts[0], pts[0] + t1 * a[0], pts[-1] + t2 * a[1], pts[-1]])
        q = _bez(p, u)
        e = np.hypot(*(q - pts).T)
        if best is None or e.max() < best[0]:
            best = (e.max(), p, int(e.argmax()))
        if e.max() < ERROR * .5:
            break
        v = u[:, None]
        d1 = 3 * (1 - v) ** 2 * (p[1] - p[0]) + 6 * v * (1 - v) * (p[2] - p[1]) + 3 * v * v * (p[3] - p[2])
        d2 = 6 * (1 - v) * (p[2] - 2 * p[1] + p[0]) + 6 * v * (p[3] - 2 * p[2] + p[1])
        den = np.sum(d1 * d1, 1) + np.sum((q - pts) * d2, 1)
        u = np.clip(u - np.where(abs(den) > 1e-9, np.sum((q - pts) * d1, 1) / np.where(den == 0, 1, den), 0), 0, 1)
        u = np.maximum.accumulate(u)
    if best[0] <= ERROR or depth > 8:
        return [tuple(best[1])]
    k = min(max(best[2], 1), len(pts) - 2)
    t = _unit(pts[k + 1] - pts[k - 1])
    return _fit(pts[:k + 1], t1, -t, depth + 1) + _fit(pts[k:], t, t2, depth + 1)


def contour(ring):
    """A closed ring of points -> [('line', p) | ('curve', c1, c2, p)], starting from the first returned point."""
    P = [np.array(p, float) for p in ring]
    P = [p for i, p in enumerate(P) if np.hypot(*(p - P[i - 1])) > .05]
    n = len(P)
    seg = [P[(i + 1) % n] - P[i] for i in range(n)]
    long_ = [np.hypot(*s) > LINE for s in seg]

    def turn(i):
        a, b = seg[i - 1], seg[i]
        return abs(np.degrees(np.arctan2(a[0] * b[1] - a[1] * b[0], a @ b)))
    sharp = [turn(i) > CORNER for i in range(n)]
    brk = {i for i in range(n) if sharp[i] or long_[i] or long_[i - 1]}
    for i in range(n):                       # extremes of the round runs
        if i not in brk:
            a, b = seg[i - 1], seg[i]
            if any(a[k] * b[k] < 0 or (a[k] == 0) != (b[k] == 0) and abs(a[k]) + abs(b[k]) > 1e-3 and abs(a[k] + b[k]) < .2 for k in (0, 1)):
                if not brk or min(min((i - j) % n, (j - i) % n) for j in brk) > 3:
                    brk.add(i)
    if not brk:
        brk = {0}
    B = sorted(brk)

    def tangent(i, fwd):
        """Direction of travel at a break, seen from the run after (fwd) or before it."""
        if not sharp[i]:
            if long_[i]:
                return _snap(_unit(seg[i]))
            if long_[i - 1]:
                return _snap(_unit(seg[i - 1]))
            return _snap(_unit(seg[i - 1] + seg[i]))
        return _snap(_unit(seg[i] * 1.5 - seg[(i + 1) % n] * .5)) if fwd else _snap(_unit(seg[i - 1] * 1.5 - seg[i - 2] * .5))
    out = []
    for a, b in zip(B, B[1:] + [B[0] + n]):
        if b - a == 1:
            out.append(('line', P[b % n]))
            continue
        pts = np.array([P[j % n] for j in range(a, b + 1)])
        chord = _unit(pts[-1] - pts[0])
        off = abs((pts - pts[0]) @ np.array([-chord[1], chord[0]]))
        if off.max() < .3:
            out.append(('line', pts[-1]))
            continue
        for c in _fit(pts, tangent(a % n, True), -tangent(b % n, False)):
            out.append(('curve', c[1], c[2], c[3]))
    return P[B[0]], out


def draw(poly, pen, dx=0):
    """Draws a shapely polygon (exterior and holes, already oriented) with a segment pen, on whole units."""
    for ring in [poly.exterior] + list(poly.interiors):
        start, segs = contour(list(ring.coords)[:-1])
        r = lambda p: (int(round(p[0] + dx)), int(round(p[1])))
        cur, items = r(start), []
        for s in segs:
            q = r(s[-1])
            if s[0] == 'line':
                if q != cur:
                    items.append(('line', q))
            elif q != cur:
                items.append(('curve', r(s[1]), r(s[2]), q))
            cur = q
        if len(items) < 2:
            continue
        pen.moveTo(r(start))
        for i, s in enumerate(items):
            if s[0] == 'line':
                if i < len(items) - 1 or s[1] != r(start):
                    pen.lineTo(s[1])
            else:
                pen.curveTo(*s[1:])
        pen.closePath()
