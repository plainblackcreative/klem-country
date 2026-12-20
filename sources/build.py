# Draws Klem Country and Klem Country Rough. SIL Open Font License 1.1 (OFL.txt).
#   Capitals are full height. Lowercase are small capitals, shorter and centred on the capitals.
#   Run: python3 sources/build.py   (needs fonttools, brotli, shapely, numpy, ufoLib2, ufo2ft)
#     -> sources/KlemCountry-Regular.ufo, fonts/ttf/*.ttf and fonts/webfonts/*.woff2
import math, os, random, unicodedata, zlib
from shapely.geometry import LineString, Polygon, box as Box, Point
from shapely.ops import unary_union
from shapely import affinity
from shapely.geometry.polygon import orient
import ufoLib2
import ufo2ft
import curves
from fontTools.ttLib import TTFont, newTable
from fontTools.ttLib.tables.ttProgram import Program

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
UPM, CAP = 1000, 720
SMALL = (62, 658)          # small capitals: bottom and top, centred on the capitals (carton ratio 0.82)
VERSION = '1.300'
SPACE = 185


class G:
    """Drawing context for one letter height: base y B and height H."""
    def __init__(s, B, H):
        s.B, s.H = B, H
        # stroke widths measured on the carton: small capitals are drawn a little heavier for their height than capitals
        s.SV = (.123 if H > 650 else .131) * H      # vertical stroke
        s.SH = (.125 if H > 650 else .132) * H      # horizontal stroke
        s.OV = .05 * H          # serif overhang each side
        s.ST = .075 * H          # serif slab thickness
        s.BR = .11 * H          # serif bracket radius
        s.SP = .055 * H           # spur reach
        s.SPH = .1 * H          # spur half height
        s.SB = .033 * H          # side bearing
        s.T = B + H              # top
        s.M = B + H / 2          # middle

    # ---- primitives ----
    def rect(s, x0, y0, x1, y1):
        return Box(min(x0, x1), min(y0, y1), max(x0, x1), max(y0, y1))

    def para(s, xb, yb, xt, yt, w):
        """Diagonal stroke between two centre points, w measured horizontally, ends cut level."""
        return Polygon([(xb - w / 2, yb), (xb + w / 2, yb), (xt + w / 2, yt), (xt - w / 2, yt)])

    def se(s, cx, cy, rx, ry, n=2.7, k=480):
        pts = []
        for i in range(k):
            t = 2 * math.pi * i / k
            c, sn = math.cos(t), math.sin(t)
            pts.append((cx + rx * math.copysign(abs(c) ** (2 / n), c), cy + ry * math.copysign(abs(sn) ** (2 / n), sn)))
        return Polygon(pts)

    def capsule(s, cx, cy, rx, ry, e):
        """Straight sides with half-ellipse ends, e the height of each end."""
        end = lambda y: affinity.translate(affinity.scale(Point(0, 0).buffer(1, 96), rx, e, origin=(0, 0)), cx, y)
        return unary_union([end(cy + ry - e), end(cy - ry + e), s.rect(cx - rx, cy - ry + e, cx + rx, cy + ry - e)])

    def ring(s, cx, cy, rx, ry, sv=None, sh=None, n=2.7, tall=True):
        sv = s.SV if sv is None else sv
        sh = s.SH if sh is None else sh
        if tall and ry > rx * 1.2:      # the carton's C and G: straight sides between round ends
            e = rx * 1.05
            return s.capsule(cx, cy, rx, ry, e).difference(s.capsule(cx, cy, rx - sv, ry - sh, e - sh))
        return s.se(cx, cy, rx, ry, n).difference(s.se(cx, cy, rx - sv, ry - sh, n))

    def spur(s, x, y, d, reach=None, half=None):
        """Pointed spur with concave flanks, sticking out from an edge at x in direction d (+1 right, -1 left)."""
        r = s.SP if reach is None else reach
        h = s.SPH if half is None else half
        root = .06 * s.H
        cx, cy = x + d * r * .24, h * .24          # flank control point: part way to a straight-sided point
        pts = [(x - d * root, y - h), (x, y - h)]
        for i in range(1, 31):
            t = i / 30
            pts.append(((1 - t) ** 2 * x + 2 * t * (1 - t) * cx + t * t * (x + d * r), (1 - t) ** 2 * (y - h) + 2 * t * (1 - t) * (y - cy) + t * t * y))
        for i in range(29, -1, -1):
            t = i / 30
            pts.append(((1 - t) ** 2 * x + 2 * t * (1 - t) * cx + t * t * (x + d * r), (1 - t) ** 2 * (y + h) + 2 * t * (1 - t) * (y + cy) + t * t * y))
        pts.append((x - d * root, y + h))
        return Polygon(pts)

    def bracket(s, x, y, dx, dy, r=None, rx=None):
        """Concave fillet in the corner at (x, y), opening towards (dx, dy): rx across (never past the slab), r along the stem."""
        r = s.BR if r is None else r
        rx = min(r, s.OV) if rx is None else rx
        sq = s.rect(x, y, x + dx * rx, y + dy * r)
        el = affinity.scale(Point(0, 0).buffer(1, 64), rx, r)
        return sq.difference(affinity.translate(el, x + dx * rx, y + dy * r))

    def serif(s, xl, xr, y, up, left=True, right=True, ov=None):
        """Slab across a stem from xl to xr at end y; up=True for a foot (slab sits above y)."""
        ov = s.OV if ov is None else ov
        dy = 1 if up else -1
        parts = [s.rect(xl - (ov if left else 0), y, xr + (ov if right else 0), y + dy * s.ST)]
        if left:
            parts.append(s.bracket(xl, y + dy * s.ST, -1, dy))
        if right:
            parts.append(s.bracket(xr, y + dy * s.ST, 1, dy))
        return unary_union(parts)

    def stem(s, xc, y0=None, y1=None, w=None, top='lr', bot='lr', spur='lr', sy=None):
        """Vertical stem centred on xc with serifs ('l', 'r', 'lr' or '') and mid spurs."""
        y0 = s.B if y0 is None else y0
        y1 = s.T if y1 is None else y1
        w = s.SV if w is None else w
        xl, xr = xc - w / 2, xc + w / 2
        p = [s.rect(xl, y0, xr, y1)]
        if top:
            p.append(s.serif(xl, xr, y1, False, 'l' in top, 'r' in top))
        if bot:
            p.append(s.serif(xl, xr, y0, True, 'l' in bot, 'r' in bot))
        m = (y0 + y1) / 2 if sy is None else sy
        if 'l' in spur:
            p.append(s.spur(xl, m, -1))
        if 'r' in spur:
            p.append(s.spur(xr, m, 1))
        return unary_union(p)

    def beak(s, x, y, down, w=None, h=None):
        """Vertical serif at the end of an arm: right edge at x, arm edge at y, hanging down (or up)."""
        w = .115 * s.H if w is None else w
        h = s.SH * .65 if h is None else h
        dy = -1 if down else 1
        return unary_union([s.rect(x - w, y, x, y + dy * h), s.bracket(x - w, y, -1, dy, s.BR * .6, s.OV * .8)])

    def diag(s, xb, yb, xt, yt, w, bot='', top='', ov=None):
        """Diagonal stroke with slab serifs ('l', 'r', 'lr' or '') whose brackets follow the slope of the stroke."""
        ov = s.OV if ov is None else ov
        k = (xt - xb) / (yt - yb)
        parts = [s.para(xb, yb, xt, yt, w)]
        for sides, xe, ye, dy in ((bot, xb, yb, 1), (top, xt, yt, -1)):
            for side in sides:
                d = -1 if side == 'l' else 1
                edge = lambda h: xe + d * w / 2 + k * dy * h     # the stroke's edge, h in from its end
                tip, h1 = xe + d * (w / 2 + ov), s.ST + s.BR
                if d * (edge(s.ST) - tip) > -.012 * s.H:         # the stroke already leans past the slab
                    tip = edge(s.ST) + d * .012 * s.H
                a, c, b = (edge(h1), h1), (edge(s.ST), s.ST), (tip, s.ST)
                q = [((1 - t) ** 2 * a[0] + 2 * t * (1 - t) * c[0] + t * t * b[0], (1 - t) ** 2 * a[1] + 2 * t * (1 - t) * c[1] + t * t * b[1])
                     for t in (i / 24 for i in range(25))]
                pts = [(xe, 0), (xe + k * dy * h1, h1)] + q + [(tip, 0)]
                parts.append(Polygon([(x, ye + dy * h) for x, h in pts]).buffer(0))
        return unary_union(parts)

    def stroke(s, pts):
        """Flat-ended stroke along a centreline: SV wide where it runs upright, SH where it runs level."""
        k = s.SV / s.SH
        line = LineString([(x / k, y) for x, y in pts])
        return affinity.scale(line.buffer(s.SH / 2, quad_segs=64, cap_style='flat', join_style='round'), k, 1, origin=(0, 0))


def letter(ch, g):
    """Returns (geometry, ink width) for a capital drawn in context g; x starts at 0."""
    B, H, T, M, SV, SH, OV = g.B, g.H, g.T, g.M, g.SV, g.SH, g.OV
    U = unary_union
    if ch == 'I':
        w = SV + 2 * OV
        return g.stem(w / 2), w
    if ch == 'H':
        w = .57 * H
        a, b = OV + SV / 2, w - OV - SV / 2
        return U([g.stem(a, spur='l'), g.stem(b, spur='r'), g.rect(a, M - SH / 2, b, M + SH / 2)]), w
    if ch == 'E':
        w = .42 * H
        a = OV + SV / 2
        xr = w
        return U([g.stem(a, top='l', bot='l', spur='l'),
                  g.rect(a, T - SH, xr, T), g.beak(xr, T - SH, True),
                  g.rect(a, B, xr, B + SH), g.beak(xr, B + SH, False),
                  g.rect(a, M - SH * .45, xr - .1 * H, M + SH * .45)]), w
    if ch == 'F':
        w = .41 * H
        a = OV + SV / 2
        return U([g.stem(a, top='l', bot='lr', spur='l'),
                  g.rect(a, T - SH, w, T), g.beak(w, T - SH, True),
                  g.rect(a, M - SH * .45, w - .1 * H, M + SH * .45)]), w
    if ch == 'L':
        w = .4 * H
        a = OV + SV / 2
        return U([g.stem(a, top='lr', bot='l', spur='l'), g.rect(a, B, w, B + SH), g.beak(w, B + SH, False)]), w
    if ch == 'T':
        w = .48 * H
        c = w / 2
        return U([g.stem(c, top='', bot='lr', sy=B + .45 * H), g.rect(0, T - SH * 1.1, w, T),
                  g.beak(w, T - SH * 1.1, True), affinity.scale(g.beak(w, T - SH * 1.1, True), -1, 1, origin=(c, 0))]), w
    if ch == 'O':
        w = .44 * H
        return U([g.ring(w / 2, M, w / 2, H / 2), g.spur(0, M, -1), g.spur(w, M, 1)]), w
    if ch == 'C':
        w = .42 * H
        r = g.ring(w / 2, M, w / 2, H / 2).difference(g.rect(w / 2, B + .37 * H, w + 5, B + .63 * H))
        return U([r, g.spur(0, M, -1), g.spur(SV, M, 1, g.SP * .65, g.SPH * .6)]), w
    if ch == 'G':
        w = .43 * H
        bar = B + .59 * H
        r = g.ring(w / 2, M, w / 2, H / 2).difference(g.rect(w / 2, bar, w + 5, B + .64 * H))
        return U([r, g.spur(0, M, -1), g.spur(w, bar - .085 * H, 1, half=.085 * H),
                  g.rect(SV + .045 * H, bar - SH, w - SV / 2, bar)]), w
    if ch == 'Q':
        w = .44 * H
        return U([g.ring(w / 2, M, w / 2, H / 2), g.spur(0, M, -1), g.spur(w, M, 1),
                  g.para(w * .74, B + .08 * H, w * .98, B - .1 * H, SV * 1.1)]), w
    if ch == 'D':
        w = .47 * H
        a = OV + SV / 2
        rx = w - a - SV * .3
        bowl = g.ring(w - rx, M, rx, H / 2).intersection(g.rect(w - rx, B - 1, w + 1, T + 1))
        return U([g.stem(a, top='l', bot='l', spur='l'), bowl, g.rect(a, T - SH, w - rx + 1, T), g.rect(a, B, w - rx + 1, B + SH)]), w
    if ch in 'BPR':
        w = {'B': .46, 'P': .45, 'R': .49}[ch] * H
        a = OV + SV / 2
        parts = [g.stem(a, top='l', bot='l' if ch == 'B' else 'lr', spur='l')]

        def bowl(y0, y1, xr):
            ry = (y1 - y0) / 2
            rx = min(ry * 1.05, xr - a - SV * .2)
            cx = xr - rx
            r = g.ring(cx, (y0 + y1) / 2, rx, ry).intersection(g.rect(cx, y0 - 1, xr + 1, y1 + 1))
            return U([r, g.rect(a, y1 - SH, cx + 1, y1), g.rect(a, y0, cx + 1, y0 + SH)])
        if ch == 'B':
            parts += [bowl(M - SH * .5, T, w - .05 * H), bowl(B, M + SH * .5, w)]
        else:
            yb = B + .44 * H
            parts.append(bowl(yb - SH * .5, T, w if ch == 'P' else w - .05 * H))
            if ch == 'R':
                lx = w - SV * .55 - OV * .3
                parts += [g.diag(lx, B, a + SV * .9, yb, SV * 1.1, bot='r')]
        return U(parts), w
    if ch == 'K':
        # carton K: a plain arm cut level at the top, and a thick leg off the arm with a serif on its outer side
        w = .55 * H
        a = OV + SV / 2
        sr = OV + SV                       # right edge of the stem
        at = w - .035 * H                  # right end of the arm at the top
        aw = .145 * H
        lx = w - OV - SV / 2
        jy = B + .54 * H                   # where the leg leaves the arm
        slope = (at - aw - sr) / (.37 * H)
        arm = Polygon([(a, B + .63 * H - (sr - a) / slope), (sr, B + .63 * H), (at - aw, T), (at, T), (at - (T - B - .28 * H) * slope, B + .28 * H), (a, B + .28 * H)])
        edge = at - (T - jy) * slope
        top = edge - SV * .55
        k = (top - lx) / (jy - B)
        leg = g.diag(lx, B, top, jy, SV * 1.1, bot='r')
        crotch = B + (lx - SV / 2 - sr) / -k if k else B
        arm = arm.difference(Polygon([(sr, B), (lx - SV / 2, B), (sr, crotch)])) if crotch > B else arm
        return U([g.stem(a, spur='l'), arm, leg]), w
    if ch == 'N':
        w = .56 * H
        sw = SV
        a, b = OV + sw / 2, w - OV - sw / 2
        return U([g.stem(OV + SV / 2, y1=T, top='l', bot='lr', spur='l'), g.stem(b, top='lr', bot='', spur='r', w=sw),
                  g.para(b + sw / 2 - SV * .675, B, OV + SV * .675, T, SV * 1.35),
                  g.rect(a - sw / 2, T - g.ST, a + SV * .55, T)]), w
    if ch == 'M':
        w = .7 * H
        sw = SV * .95
        a, b = OV + sw / 2, w - OV - sw / 2
        c = w / 2
        return U([g.stem(a, top='l', bot='lr', spur='l', w=sw), g.stem(b, top='r', bot='lr', spur='r', w=sw),
                  g.para(c, B, a + SV * .15, T, SV * 1.15), g.para(c, B, b - SV * .15, T, SV * 1.15),
                  g.rect(c - SV * .575, B, c + SV * .575, B + SH * .2)]), w
    if ch == 'A':
        w = .54 * H
        c = w / 2
        lw, rw = SV * 1.1, SV
        lx, rx = OV + lw / 2, w - OV - rw / 2
        return U([g.diag(lx, B, c - SV * .28, T, lw, bot='l'), g.diag(rx, B, c + SV * .28, T, rw, bot='r'),
                  g.rect(c - SV * .28, T - g.ST, c + SV * .28, T),
                  g.rect(lx + .06 * H, B + .24 * H, rx - .06 * H, B + .24 * H + SH)]), w
    if ch == 'V':
        w = .54 * H
        c = w / 2
        lw, rw = SV, SV * 1.1
        lx, rx = OV + lw / 2, w - OV - rw / 2
        return U([g.diag(c - SV * .2, B, lx, T, lw, top='l'), g.diag(c + SV * .25, B, rx, T, rw, top='r'),
                  g.rect(c - SV * .2 - lw / 2, B, c + SV * .25 + rw / 2, B + SH * .4)]), w
    if ch == 'W':
        w = .8 * H
        lw, rw = SV * 1.1, SV * 1.05
        x1, x5 = OV + lw / 2, w - OV - rw / 2
        v1, v2 = w * .3, w * .7
        m = w / 2
        t = B + .78 * H
        return U([g.rect(m - SV * .05 - lw / 2, t - .05 * H, m + rw / 2, t), g.diag(v1, B, x1, T, lw, top='lr'), g.para(v1 + SV * .1, B, m, B + .78 * H, rw),
                  g.para(v2, B, m - SV * .05, B + .78 * H, lw), g.diag(v2 + SV * .1, B, x5, T, rw, top='lr'),
                  g.rect(v1 - lw / 2, B, v1 + SV * .1 + rw / 2, B + SH * .4), g.rect(v2 - lw / 2, B, v2 + SV * .1 + rw / 2, B + SH * .4)]), w
    if ch == 'X':
        w = .55 * H
        tw, nw = SV, SV * 1.1
        l1, r1 = OV + tw / 2, w - OV - tw / 2
        return U([g.diag(r1, B, l1, T, tw, 'r', 'l'), g.diag(OV + nw / 2, B, w - OV - nw / 2, T, nw, 'l', 'r')]), w
    if ch == 'Y':
        w = .54 * H
        c = w / 2
        lw, rw = SV, SV
        lx, rx = OV + lw / 2, w - OV - rw / 2
        ym = B + .44 * H
        return U([g.diag(c, ym, lx, T, lw, top='l'), g.diag(c + SV / 2 - rw / 2, ym, rx, T, rw, top='r'),
                  g.stem(c, y1=ym + SV * .3, top='', spur='')]), w
    if ch == 'Z':
        w = .45 * H
        return U([g.rect(0, T - SH, w, T), affinity.scale(g.beak(w, T - SH, True), -1, 1, origin=(w / 2, 0)),
                  g.rect(0, B, w, B + SH), g.beak(w, B + SH, False),
                  g.para(SV * .525, B, w - SV * .525, T, SV * 1.05)]), w
    if ch == 'U':
        w = .52 * H
        rx = w / 2 - OV
        cy = B + .4 * H
        a, b = OV + SV / 2, w - OV - SV / 2
        bowl = g.ring(w / 2, cy, rx, cy - B).intersection(g.rect(-1, B - 1, w + 1, cy))
        return U([bowl, g.stem(a, y0=cy - 1, bot='', spur='l', sy=B + .55 * H), g.stem(b, y0=cy - 1, bot='', spur='r', sy=B + .55 * H)]), w
    if ch == 'J':
        w = .42 * H
        b = w - OV - SV / 2
        rx = (b + SV / 2) / 2
        cy = B + .34 * H
        bowl = g.ring(rx, cy, rx, cy - B).intersection(g.rect(-1, B - 1, w + 1, cy))
        return U([bowl, g.stem(b, y0=cy - 1, bot='', spur='r', sy=B + .6 * H), g.rect(0, cy - g.ST, SV, cy)]), w
    if ch == 'S':
        # one centreline: right end, over the top, down the left, across the spine, round the bottom, up to the left end
        w = .43 * H
        l, r_, c = SV / 2, w - SV / 2, w / 2
        e = .17 * H
        yt, yb = T - SH / 2 - e, B + SH / 2 + e
        arc = lambda y, t0, t1: [(c + (r_ - c) * math.cos(math.radians(t0 + (t1 - t0) * i / 90)),
                                  y + e * math.sin(math.radians(t0 + (t1 - t0) * i / 90))) for i in range(91)]
        y0, y1 = B + .65 * H, B + .35 * H
        spine = []
        for i in range(81):
            t = i / 80
            q = 3 * t * t * (1 - t) + t ** 3
            spine.append((l + (r_ - l) * q, (1 - t) ** 3 * y0 + 3 * t * (1 - t) * M + t ** 3 * y1))
        path = [(r_, B + .63 * H)] + arc(yt, 0, 180) + spine + arc(yb, 0, -180) + [(l, B + .37 * H)]
        h = g.SPH * .75
        return U([g.stroke(path), g.spur(0, B + .72 * H, -1, half=h), g.spur(w, B + .28 * H, 1, half=h),
                  g.spur(SV, B + .72 * H, 1, g.SP * .65, h * .6), g.spur(w - SV, B + .28 * H, -1, g.SP * .65, h * .6)]), w
    # ---- digits ----
    if ch == '0':
        w = .44 * H
        return g.ring(w / 2, M, w / 2, H / 2), w
    if ch == '1':
        w = .34 * H
        c = w * .58
        return U([g.stem(c, top='', bot='lr', spur=''), g.para(c - SV * .5 - .1 * H, T - .26 * H, c - SV * .3, T, SH * 1.1)]), w
    if ch == '2':
        w = .43 * H
        cy = B + .7 * H
        top = g.ring(w / 2, cy, w / 2, T - cy).intersection(g.rect(-1, cy - .06 * H, w + 1, T + 1)).difference(g.rect(-1, cy - .06 * H, w / 2, cy))
        return U([top, g.para(SV * .525, B, w - SV * .525, cy - .055 * H, SV * 1.05), g.rect(0, B, w, B + SH), g.beak(w, B + SH, False)]), w
    if ch == '3':
        w = .43 * H
        ryu = (T - (M - SH / 2)) / 2
        ryl = ((M + SH / 2) - B) / 2
        cu, cl = T - ryu, B + ryl
        up = g.ring(w / 2 + .02 * H, cu, w / 2 - .02 * H, ryu).difference(g.rect(-1, cu - ryu - 1, w * .42, cu))
        lo = g.ring(w / 2, cl, w / 2, ryl).difference(g.rect(-1, cl, w * .42, cl + ryl + 1))
        return U([up, lo]), w
    if ch == '4':
        w = .47 * H
        vx = w * .68
        return U([g.stem(vx, top='', bot='lr', spur=''), g.para(SH * .6, B + .24 * H, vx - SV * .4, T, SH * 1.2), g.rect(0, B + .24 * H, w, B + .24 * H + SH)]), w
    if ch == '5':
        w = .43 * H
        cy = B + .34 * H
        bowl = g.ring(w / 2, cy, w / 2, cy - B + .02 * H).difference(g.rect(-1, cy, w / 2, T))
        a = SV / 2 + .03 * H
        return U([bowl, g.rect(a - SV / 2, cy + .02 * H + cy - B - SH, a + SV / 2, T), g.rect(a - SV / 2, cy * 2 - B + .02 * H - SH, w / 2 + 1, cy * 2 - B + .02 * H),
                  g.rect(a - SV / 2, T - SH, w, T), g.beak(w, T - SH, True)]), w
    if ch in '69':
        w = .44 * H
        lo = g.ring(w / 2, B + .36 * H, w / 2, .36 * H)
        big = g.ring(w / 2, M, w / 2, H / 2).intersection(unary_union([g.rect(-1, B - 1, w / 2, T + 1), g.rect(-1, B + .72 * H, w + 1, T + 1)]))
        geo = U([lo, big])
        if ch == '9':
            geo = affinity.rotate(geo, 180, origin=(w / 2, M))
        return geo, w
    if ch == '7':
        w = .43 * H
        return U([g.rect(0, T - SH, w, T), affinity.scale(g.beak(w, T - SH, True), -1, 1, origin=(w / 2, 0)),
                  g.diag(w * .36, B, w - SV * .5, T, SV, bot='lr')]), w
    if ch == '8':
        w = .44 * H
        ryu = (T - (M - SH / 2)) / 2
        ryl = ((M + SH / 2) - B) / 2
        return U([g.ring(w / 2, T - ryu, w / 2 - .03 * H, ryu), g.ring(w / 2, B + ryl, w / 2, ryl)]), w
    raise KeyError(ch)


def punct(name, g):
    """Punctuation, drawn to the capitals (g is always the capital context)."""
    B, H, T, M, SV, SH = g.B, g.H, g.T, g.M, g.SV, g.SH
    U = unary_union
    d = .145 * H
    dot = lambda x, y: g.rect(x, y, x + d, y + d)

    def comma(x, y, d=d):
        """Square head, then a broad tail that sweeps down and left to a slanted end."""
        def curve(a, b, c, e):
            return [tuple((1 - t) ** 3 * a[i] + 3 * t * (1 - t) ** 2 * b[i] + 3 * t * t * (1 - t) * c[i] + t ** 3 * e[i] for i in (0, 1))
                    for t in (j / 40 for j in range(41))]
        pts = [(0, 1), (1, 1)] + curve((1, -.03), (1, -.47), (.72, -.6), (.058, -.779)) + curve((-.08, -.544), (.37, -.36), (.5, -.26), (.5, 0)) + [(0, 0)]
        return Polygon([(x + d * px, y + d * py) for px, py in pts])
    qd = .13 * H                      # quote marks are a size smaller than the full stop
    if name == 'period':
        return dot(0, B), d
    if name == 'comma':
        return comma(0, B), d
    if name == 'colon':
        return U([dot(0, B), dot(0, B + .42 * H)]), d
    if name == 'semicolon':
        return U([comma(0, B), dot(0, B + .42 * H)]), d
    if name in ('quoteright', 'quotesingle_curly'):
        return comma(0, T - qd, qd), qd
    if name == 'quoteleft':
        return affinity.rotate(comma(0, T - qd, qd), 180, origin=(qd / 2, T - qd * .89)), qd
    if name == 'quotedblright':
        return U([comma(0, T - qd, qd), comma(qd * 1.35, T - qd, qd)]), d * 2.35
    if name == 'quotedblleft':
        q = U([comma(0, T - qd, qd), comma(qd * 1.35, T - qd, qd)])
        return affinity.rotate(q, 180, origin=(qd * 2.35 / 2, T - qd * .89)), qd * 2.35
    if name == 'quotesingle':
        return Polygon([(0, T), (d, T), (d * .72, T - .3 * H), (d * .28, T - .3 * H)]), d
    if name == 'quotedbl':
        p = Polygon([(0, T), (d, T), (d * .72, T - .3 * H), (d * .28, T - .3 * H)])
        return U([p, affinity.translate(p, d * 1.35)]), d * 2.35
    if name == 'exclam':
        return U([Polygon([(0, T), (d, T), (d * .72, B + .3 * H), (d * .28, B + .3 * H)]), dot(0, B)]), d
    if name == 'question':
        w = .46 * H
        cy = B + .72 * H
        top = g.ring(w / 2, cy, w / 2, T - cy).difference(g.rect(-1, cy - (T - cy) - 1, w / 2, cy))
        c = w / 2
        return U([top, g.rect(c - SV / 2, B + .3 * H, c + SV / 2, cy - (T - cy) + SH), dot(c - d / 2, B)]), w
    if name == 'hyphen':
        return g.rect(0, M - SH * .6, .32 * H, M + SH * .6), .32 * H
    if name == 'endash':
        return g.rect(0, M - SH * .6, .55 * H, M + SH * .6), .55 * H
    if name == 'slash':
        return g.para(SV * .5, B - .05 * H, .42 * H - SV * .5, T + .02 * H, SV * .8), .42 * H
    if name in ('parenleft', 'parenright'):
        w = .26 * H
        r = g.ring(w, M, w, H * .58, SV * .8, SH, tall=False).intersection(g.rect(-1, B - H, w, T + H))
        if name == 'parenright':
            r = affinity.scale(r, -1, 1, origin=(w / 2, 0))
        return r, w
    if name == 'ampersand':
        w = .8 * H
        up = g.ring(.32 * H, B + .78 * H, .2 * H, .22 * H, SV * .75, SH * .85)
        lo = g.ring(.3 * H, B + .29 * H, .3 * H, .29 * H).intersection(g.rect(-1, B - 1, .4 * H, T))
        lo = lo.difference(g.rect(.3 * H, B + .3 * H, w, T))
        return U([up, lo, g.diag(w - g.OV - SV / 2, B, .25 * H, B + .6 * H, SV, bot='r'),
                  g.diag(.36 * H, B, .68 * H, B + .48 * H, SH, top='lr')]), w
    if name == 'plus':
        a = .44 * H
        return U([g.rect(0, M - SH * .55, a, M + SH * .55), g.rect(a / 2 - SV * .4, M - a / 2, a / 2 + SV * .4, M + a / 2)]), a
    if name == 'equal':
        a = .44 * H
        return U([g.rect(0, M + SH * .3, a, M + SH * 1.3), g.rect(0, M - SH * 1.3, a, M - SH * .3)]), a
    if name == 'numbersign':
        w = .56 * H
        return U([g.para(w * .32, B + .05 * H, w * .44, T - .05 * H, SV * .6), g.para(w * .6, B + .05 * H, w * .72, T - .05 * H, SV * .6),
                  g.rect(0, B + .58 * H, w, B + .58 * H + SH * .9), g.rect(0, B + .32 * H, w, B + .32 * H + SH * .9)]), w
    if name == 'percent':
        w = .72 * H
        o = lambda x, y: g.ring(x, y, w * .16, .2 * H, SV * .55, SH * .7)
        return U([o(w * .17, T - .2 * H), o(w * .83, B + .2 * H), g.para(w * .18, B, w * .82, T, SV * .7)]), w
    if name == 'dollar':
        s, w = letter('S', G(B + .06 * H, H * .88))
        return U([s, g.rect(w / 2 - SV * .22, B - .06 * H, w / 2 + SV * .22, T + .06 * H)]), w
    if name == 'at':
        w = .8 * H
        return U([g.ring(w / 2, M, w / 2, H * .5, SV * .6, SH * .7).difference(g.rect(w * .62, B, w + 1, M - .12 * H)),
                  g.ring(w * .46, M, w * .16, .2 * H, SV * .7, SH * .8), g.rect(w * .58, M - .2 * H, w * .58 + SV * .7, M + .2 * H),
                  g.rect(w * .58, M - .2 * H, w * .8, M - .2 * H + SH * .7)]), w
    if name == 'asterisk':
        a = .36 * H
        arm = g.rect(a / 2 - SV * .3, 0, a / 2 + SV * .3, a / 2)
        return affinity.translate(U([affinity.rotate(arm, k * 72, origin=(a / 2, 0)) for k in range(5)]), 0, T - a / 2), a
    if name == 'degree':
        a = .3 * H
        return g.ring(a / 2, T - a / 2, a / 2, a / 2, SV * .5, SH * .7), a
    if name == 'underscore':
        return g.rect(0, B - .12 * H, .5 * H, B - .12 * H + SH), .5 * H
    # ---- what Word and Pages swap in while you type, and the rest of the keyboard (1.220) ----
    flip = lambda geo, w: affinity.scale(geo, -1, 1, origin=(w / 2, 0))
    if name in ('uni2010', 'uni2011'):
        return punct('hyphen', g)
    if name == 'emdash':
        return g.rect(0, M - SH * .6, .95 * H, M + SH * .6), .95 * H
    if name == 'minus':
        return g.rect(0, M - SH * .55, .44 * H, M + SH * .55), .44 * H
    if name == 'ellipsis':
        return U([dot(i * .27 * H, B) for i in range(3)]), .54 * H + d
    if name == 'periodcentered':
        return dot(0, M - d / 2), d
    if name == 'bullet':
        a = .28 * H
        return Point(a / 2, M).buffer(a / 2, 96), a
    if name == 'multiply':
        a = .4 * H
        x = U([g.rect(a / 2 - SV * .4, M - a * .62, a / 2 + SV * .4, M + a * .62), g.rect(a / 2 - a * .62, M - SV * .4, a / 2 + a * .62, M + SV * .4)])
        return affinity.rotate(x, 45, origin=(a / 2, M)), a
    if name == 'bar':
        return g.rect(0, B - .1 * H, SV * .7, T + .06 * H), SV * .7
    if name == 'backslash':
        geo, w = punct('slash', g)
        return flip(geo, w), w
    if name in ('bracketleft', 'bracketright'):
        w = .24 * H
        geo = U([g.rect(0, B - .08 * H, SV * .8, T + .08 * H), g.rect(0, T + .08 * H - SH * .8, w, T + .08 * H), g.rect(0, B - .08 * H, w, B - .08 * H + SH * .8)])
        return (geo if name == 'bracketleft' else flip(geo, w)), w
    if name in ('braceleft', 'braceright'):
        w, y0, y1, c = .3 * H, B - .08 * H, T + .08 * H, .16 * H
        geo = U([g.rect(c - SV * .4, y0, c + SV * .4, y1), g.rect(c - SV * .4, y1 - SH * .8, w, y1), g.rect(c - SV * .4, y0, w, y0 + SH * .8),
                 g.spur(c - SV * .4, M, -1, c - SV * .4, .12 * H)])
        return (geo if name == 'braceleft' else flip(geo, w)), w
    if name in ('less', 'greater'):
        w, h = .42 * H, .24 * H
        t = SH * .62
        geo = Polygon([(0, M + t * .55), (w, M + h + t * .9), (w, M + h - t), (.15 * H, M), (w, M - h + t), (w, M - h - t * .9), (0, M - t * .55)])
        return (geo if name == 'less' else flip(geo, w)), w
    if name == 'asciicircum':
        a = .4 * H
        return U([g.para(SV * .35, T - .3 * H, a / 2 - SV * .05, T, SV * .7), g.para(a - SV * .35, T - .3 * H, a / 2 + SV * .05, T, SV * .7)]), a
    if name == 'asciitilde':
        w = .5 * H
        line = [(w * i / 80, M + .05 * H * math.sin(2 * math.pi * i / 80)) for i in range(81)]
        return LineString(line).buffer(SH * .45, quad_segs=32, cap_style='flat'), w
    if name == 'grave':
        return g.para(.19 * H, T - .17 * H, .06 * H, T, SV * .75), .25 * H
    if name in ('copyright', 'registered'):
        w = .86 * H
        c, cw = letter('C' if name == 'copyright' else 'R', G(M - .23 * H, .46 * H))
        return U([g.ring(w / 2, M, w / 2, w / 2, SV * .5, SH * .5, n=2, tall=False), affinity.translate(c, (w - cw) / 2, 0)]), w
    if name == 'trademark':
        k = G(T - .44 * H, .44 * H)
        t, tw = letter('T', k)
        m, mw = letter('M', k)
        return U([t, affinity.translate(m, tw + .05 * H, 0)]), tw + .05 * H + mw
    if name in ('onehalf', 'onequarter', 'threequarters'):
        top, bot = {'onehalf': '12', 'onequarter': '14', 'threequarters': '34'}[name]
        a, aw = letter(top, G(T - .5 * H, .5 * H))
        b, bw = letter(bot, G(B, .5 * H))
        x = aw + .16 * H
        return U([a, g.para(aw * .55, B, x + bw * .35, T, SV * .55), affinity.translate(b, x, 0)]), x + bw
    if name == 'cent':
        c, w = letter('C', G(B + .12 * H, H * .76))
        return U([c, g.rect(w / 2 - SV * .22, B, w / 2 + SV * .22, T)]), w
    if name == 'sterling':
        w = .5 * H
        cx, cy, rx, ry = .31 * H, B + .76 * H, .19 * H, .24 * H
        hook = g.ring(cx, cy, rx, ry, tall=False).intersection(g.rect(-1, cy, w + 1, T + 1))
        return U([hook, g.rect(cx - rx, B, cx - rx + SV, cy + 1), g.rect(cx + rx - SV, cy - .06 * H, cx + rx, cy + 1),
                  g.rect(0, B, w, B + SH), g.beak(w, B + SH, False), g.rect(0, B + .4 * H, .4 * H, B + .4 * H + SH * .9)]), w
    if name == 'Euro':
        c, w = letter('C', g)
        o = .09 * H
        return U([affinity.translate(c, o, 0), g.rect(0, M + SH * .25, o + w * .72, M + SH), g.rect(0, M - SH, o + w * .66, M - SH * .25)]), w + o
    # ---- the rest of Google's Latin Core set (1.300) ----
    if name in ('exclamdown', 'questiondown'):
        geo, w = punct(name[:-4], g)
        return affinity.rotate(geo, 180, origin=(w / 2, M)), w
    if name in ('quotesinglbase', 'quotedblbase'):
        q = comma(0, B, qd)
        return (q, qd) if name == 'quotesinglbase' else (U([q, affinity.translate(q, qd * 1.35)]), qd * 2.35)
    if name in ('guilsinglleft', 'guilsinglright', 'guillemotleft', 'guillemotright'):
        a, h, t = .2 * H, .19 * H, .115 * H
        one = Polygon([(0, M), (a - t, M + h), (a, M + h), (t, M), (a, M - h), (a - t, M - h)])
        geo, w = (one, a) if 'sing' in name else (U([one, affinity.translate(one, a * .95)]), a * 1.95)
        return (geo if name.endswith('left') else flip(geo, w)), w
    if name in ('ordfeminine', 'ordmasculine'):
        c, w = letter('A' if name == 'ordfeminine' else 'O', G(T - .42 * H, .42 * H))
        return U([c, g.rect(0, T - .56 * H, w, T - .56 * H + SH * .6)]), w
    if name == 'yen':
        y, w = letter('Y', g)
        return U([y, g.rect(w * .16, B + .36 * H, w * .84, B + .36 * H + SH * .7), g.rect(w * .16, B + .2 * H, w * .84, B + .2 * H + SH * .7)]), w
    if name == 'divide':
        a, e = .44 * H, .12 * H
        return U([g.rect(0, M - SH * .55, a, M + SH * .55), g.rect(a / 2 - e / 2, M + .12 * H, a / 2 + e / 2, M + .12 * H + e),
                  g.rect(a / 2 - e / 2, M - .12 * H - e, a / 2 + e / 2, M - .12 * H)]), a
    if name == 'section':
        # two S shapes, one hung from the other
        k = G(T - .66 * H, .66 * H)
        step = .66 * H - 2 * .17 * k.H - k.SH              # the lower bowl of one is the upper bowl of the other
        s1, w = letter('S', k)
        cy, ry = T - .66 * H + .17 * k.H + k.SH / 2, .17 * k.H - k.SH / 2
        s2 = affinity.translate(s1, 0, -step).difference(g.rect(w - k.SV * 1.02, cy - .12 * H, w + H, cy))      # each S ends where the other takes over
        geo = U([s1.difference(g.rect(-H, cy, k.SV * 1.02, cy + .1 * H)), s2])
        return affinity.translate(geo.difference(g.se(w / 2, cy, w / 2 - k.SV, ry, 2.2)), 0, step - .34 * H), w
    if name == 'paragraph':
        w = .5 * H
        sw = SV * .75
        bowl = g.se(.23 * H, T - .25 * H, .23 * H, .25 * H).intersection(g.rect(-1, B, .23 * H, T + 1))
        return U([bowl, g.rect(.22 * H, T - .5 * H, .22 * H + sw, T), g.rect(.22 * H, B - .06 * H, .22 * H + sw, T), g.rect(.22 * H, T - SH * .7, w, T),
                  g.rect(w - sw, B - .06 * H, w, T)]), w
    raise KeyError(name)


def special(name, g):
    """Letters that are not a base letter plus an accent. x starts at 0."""
    B, H, T, M, SV, SH, OV = g.B, g.H, g.T, g.M, g.SV, g.SH, g.OV
    U = unary_union
    if name == 'AE':
        e, ew = letter('E', g)
        x = .3 * H                         # where the E starts
        lw = SV * 1.05
        lx = OV + lw / 2
        tx = x + OV + SV * .45
        k = (tx - lx) / H
        yb = B + .24 * H
        left = lx + k * .24 * H
        return U([g.diag(lx, B, tx, T, lw, bot='l'), g.rect(left, yb, x + OV + SV / 2, yb + SH),
                  affinity.translate(e, x, 0).difference(g.rect(0, B - 1, x + OV, T - SH)).difference(g.rect(0, T - SH, x + OV, T)),
                  ]), x + ew
    if name == 'OE':
        o, ow = letter('O', g)
        e, ew = letter('E', g)
        x = ow - SV - OV                   # the E's stem takes the place of the O's right side
        o = o.intersection(g.rect(-H, B - 1, x + OV + SV / 2, T + 1))
        e = affinity.translate(e, x, 0).difference(g.rect(0, B - 1, x + OV, T + 1))
        return U([o, e, g.rect(ow / 2, T - SH, x + OV + SV, T), g.rect(ow / 2, B, x + OV + SV, B + SH)]), x + ew
    if name == 'Oslash':
        o, w = letter('O', g)
        return U([o, g.para(w * .06, B - .07 * H, w * .94, T + .07 * H, SV * .6)]), w
    if name in ('Eth', 'Dcroat'):
        d, w = letter('D', g)
        return U([affinity.translate(d, .05 * H, 0), g.rect(0, M - SH * .4, .3 * H, M + SH * .4)]), w + .05 * H
    if name == 'Hbar':
        h, w = letter('H', g)
        y = B + .68 * H
        return U([h, g.rect(-.02 * H, y, w + .02 * H, y + SH * .7)]), w
    if name == 'Lslash':
        l, w = letter('L', g)
        a = OV + SV / 2
        return U([l, Polygon([(a - .16 * H, B + .33 * H), (a + .2 * H, B + .55 * H), (a + .2 * H, B + .55 * H + SH * .95), (a - .16 * H, B + .33 * H + SH * .95)])]), w
    if name == 'Thorn':
        w = .45 * H
        a = OV + SV / 2
        y0, y1 = B + .2 * H, B + .8 * H
        ry = (y1 - y0) / 2
        rx = min(ry * 1.05, w - a - SV * .2)
        cx = w - rx
        bowl = g.ring(cx, (y0 + y1) / 2, rx, ry).intersection(g.rect(cx, y0 - 1, w + 1, y1 + 1))
        return U([g.stem(a, spur='l'), bowl, g.rect(a, y1 - SH, cx + 1, y1), g.rect(a, y0, cx + 1, y0 + SH)]), w
    if name == 'Germandbls':
        # stem and shoulder, a flat top, a diagonal back to the middle, then an open bowl
        w = .52 * H
        a = OV + SV / 2
        r = .2 * H
        shoulder = g.ring(OV + r, T - r, r, r, n=2.4, tall=False).intersection(g.rect(0, T - r, OV + r, T + 1))
        stem = g.stem(a, y1=T - r + 1, top='', bot='l', spur='l', sy=M)
        tx = w - .03 * H
        my = B + .58 * H
        ry = (my - B) / 2
        rx = .18 * H
        bowl = g.ring(w - rx, B + ry, rx, ry).difference(g.rect(0, B + SH, w - rx, my - SH)).intersection(g.rect(w - rx - .01 * H, B - 1, w + 1, my + 1))
        return U([shoulder, stem, g.rect(OV + r - 1, T - SH, tx, T), g.para(w - rx - .015 * H, my - SH, tx - SV * .6, T - SH * .5, SV * 1.05),
                  g.rect(w - rx - .03 * H, my - SH, w - rx + 1, my), bowl, g.rect(a + SV / 2 + .05 * H, B, w - rx + 1, B + SH)]), w
    raise KeyError(name)


def mark(kind, g, cx, top):
    """An accent centred on cx with its bottom at top + gap."""
    H, SV, SH = g.H, g.SV, g.SH
    y = top + .05 * H
    if kind == 'macron':
        return g.rect(cx - .2 * H, y, cx + .2 * H, y + SH)
    if kind == 'acute':
        return g.para(cx - .02 * H, y, cx + .1 * H, y + .17 * H, SV * .75)
    if kind == 'grave':
        return g.para(cx + .02 * H, y, cx - .1 * H, y + .17 * H, SV * .75)
    if kind == 'circumflex':
        return unary_union([g.para(cx - .1 * H, y, cx - .01 * H, y + .15 * H, SV * .6), g.para(cx + .1 * H, y, cx + .01 * H, y + .15 * H, SV * .6)])
    if kind == 'dieresis':
        d = SV * .85
        return unary_union([g.rect(cx - .04 * H - d, y, cx - .04 * H, y + d), g.rect(cx + .04 * H, y, cx + .04 * H + d, y + d)])
    if kind == 'caron':
        return affinity.scale(mark('circumflex', g, cx, top), 1, -1, origin=(cx, y + .075 * H))
    if kind == 'tilde':
        w = .36 * H
        line = [(cx - w / 2 + w * i / 80, y + .07 * H + .034 * H * math.sin(2 * math.pi * i / 80)) for i in range(81)]
        return LineString(line).buffer(SH * .36, quad_segs=32, cap_style='flat')
    if kind == 'ring':
        return g.ring(cx, y + .085 * H, .1 * H, .1 * H, SV * .42, SH * .42, n=2, tall=False)
    if kind == 'breve':
        return g.ring(cx, y + .13 * H, .15 * H, .13 * H, SV * .6, SH * .62, n=2.2, tall=False).intersection(g.rect(cx - H, y - 1, cx + H, y + .13 * H))
    if kind == 'dotaccent':
        d = SV * .95
        return g.rect(cx - d / 2, y, cx + d / 2, y + d)
    if kind == 'hungarumlaut':
        return unary_union([mark('acute', g, cx - .1 * H, top), mark('acute', g, cx + .07 * H, top)])
    if kind == 'caronalt':                 # the Czech and Slovak L: an apostrophe beside the stem, cx is its left side
        d = .12 * H
        return affinity.translate(punct('quoteright', G(top - H, H))[0], cx, 0)
    # ---- below the letter: `top` is the baseline ----
    if kind == 'commaaccent':
        d = .115 * H
        q = punct('comma', G(0, H))[0]
        q = affinity.scale(q, .8, .8, origin=(0, 0))
        return affinity.translate(q, cx - .058 * H, top - .045 * H - .116 * H)
    if kind == 'cedilla':
        e = top - .115 * H
        hook = g.ring(cx - .005 * H, e, .095 * H, .085 * H, SV * .55, SH * .5, n=2.2, tall=False).difference(g.rect(cx - H, e - .03 * H, cx - .005 * H, e + H))
        return unary_union([hook, g.rect(cx - SV * .3, e + .03 * H, cx + SV * .3, top + .01 * H)])
    if kind == 'ogonek':
        e = top - .08 * H
        r = g.ring(cx + .06 * H, e, .1 * H, .1 * H, SV * .55, SH * .5, n=2.2, tall=False)
        return unary_union([r.difference(g.rect(cx + .06 * H, e - .035 * H, cx + H, e + H)), g.rect(cx + .0 * H, e + .1 * H - SH * .5, cx + .07 * H, top + .01 * H)])
    raise KeyError(kind)


LETTERS = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'
DIGITS = '0123456789'
PUNCT = {'period': '.', 'comma': ',', 'colon': ':', 'semicolon': ';', 'quoteright': '’', 'quoteleft': '‘',
         'quotedblright': '”', 'quotedblleft': '“', 'quotesingle': "'", 'quotedbl': '"', 'exclam': '!',
         'question': '?', 'hyphen': '-', 'endash': '–', 'slash': '/', 'parenleft': '(', 'parenright': ')',
         'ampersand': '&', 'plus': '+', 'equal': '=', 'numbersign': '#', 'percent': '%', 'dollar': '$', 'at': '@',
         'asterisk': '*', 'degree': '°', 'underscore': '_',
         'uni2010': '\u2010', 'uni2011': '\u2011', 'emdash': '\u2014', 'minus': '\u2212', 'ellipsis': '…', 'periodcentered': '·', 'bullet': '•',
         'multiply': '×', 'bar': '|', 'backslash': '\\', 'bracketleft': '[', 'bracketright': ']', 'braceleft': '{', 'braceright': '}',
         'less': '<', 'greater': '>', 'asciicircum': '^', 'asciitilde': '~', 'grave': '`', 'copyright': '©', 'registered': '®',
         'exclamdown': '¡', 'questiondown': '¿', 'quotesinglbase': '‚', 'quotedblbase': '„', 'guilsinglleft': '‹', 'guilsinglright': '›',
         'guillemotleft': '«', 'guillemotright': '»', 'ordfeminine': 'ª', 'ordmasculine': 'º', 'yen': '¥', 'divide': '÷', 'section': '§',
         'paragraph': '¶', 'trademark': '™', 'onehalf': '½', 'onequarter': '¼', 'threequarters': '¾', 'cent': '¢', 'sterling': '£', 'Euro': '€'}
ACCENTS = {'macron': {'A': 0x100, 'E': 0x112, 'I': 0x12A, 'O': 0x14C, 'U': 0x16A},
           'acute': {'A': 0xC1, 'E': 0xC9, 'I': 0xCD, 'O': 0xD3, 'U': 0xDA},
           'grave': {'A': 0xC0, 'E': 0xC8, 'I': 0xCC, 'O': 0xD2, 'U': 0xD9},
           'circumflex': {'A': 0xC2, 'E': 0xCA, 'I': 0xCE, 'O': 0xD4, 'U': 0xDB},
           'dieresis': {'A': 0xC4, 'E': 0xCB, 'I': 0xCF, 'O': 0xD6, 'U': 0xDC}}
# The rest of Google's Latin Core set (1.300): each accent, its combining character and the capitals it sits on.
MORE = {'grave': (0x300, 'WY'), 'acute': (0x301, 'CLNRSWYZ'), 'circumflex': (0x302, 'WY'), 'tilde': (0x303, 'ANO'), 'macron': (0x304, ''),
        'breve': (0x306, 'AG'), 'dotaccent': (0x307, 'CEGIZ'), 'dieresis': (0x308, 'WY'), 'ring': (0x30A, 'AU'), 'hungarumlaut': (0x30B, 'OU'),
        'caron': (0x30C, 'CDELNRSTZ'), 'commaaccent': (0x326, 'GKLNST'), 'cedilla': (0x327, 'CS'), 'ogonek': (0x328, 'AEIU')}
BELOW = ('commaaccent', 'cedilla', 'ogonek')
SPECIAL = {'AE': (0xC6, 0xE6), 'OE': (0x152, 0x153), 'Oslash': (0xD8, 0xF8), 'Eth': (0xD0, 0xF0), 'Dcroat': (0x110, 0x111), 'Hbar': (0x126, 0x127),
           'Lslash': (0x141, 0x142), 'Thorn': (0xDE, 0xFE), 'Germandbls': (0x1E9E, 0xDF)}
SPACING = {'dieresis': 0xA8, 'macron': 0xAF, 'acute': 0xB4, 'cedilla': 0xB8, 'circumflex': 0x2C6, 'caron': 0x2C7, 'breve': 0x2D8,
           'dotaccent': 0x2D9, 'ring': 0x2DA, 'ogonek': 0x2DB, 'tilde': 0x2DC, 'hungarumlaut': 0x2DD}
# kerning: which base letter's sides a special letter shares (left side, right side)
LIKE = {'AE': ('A', 'E'), 'OE': ('O', 'E'), 'Oslash': ('O', 'O'), 'Lslash': (None, 'L')}


def foot(ch, g, w, kind):
    """Where an accent joins a letter: the middle of its ink at the baseline, or its right foot for an ogonek."""
    if kind == 'ogonek':
        return {'A': w - g.OV - g.SV * .5, 'E': w - .13 * g.H, 'I': w / 2, 'U': w / 2 + .06 * g.H}[ch]
    return w / 2


def composed(ch, kind):
    """The code point of a letter with an accent."""
    if kind == 'commaaccent' and ch.upper() not in 'ST':        # Latvian letters are encoded as cedillas and drawn with a comma
        return ord(unicodedata.normalize('NFC', ch + '\u0327'))
    return ord(unicodedata.normalize('NFC', ch + chr(MORE[kind][0])))


def speckle(geo, seed, H):
    """The carton's print wear: clusters of small irregular flecks, kept clear of the outline."""
    R = random.Random(seed)
    inner = geo.buffer(-.018 * H)
    if inner.is_empty:
        return geo
    x0, y0, x1, y1 = geo.bounds
    holes = []
    n = int(geo.area / (H * H) * 150) + 4
    for _ in range(n):
        cx, cy = R.uniform(x0, x1), R.uniform(y0, y1)
        for _ in range(R.randint(1, 6)):
            px, py = cx + R.gauss(0, .045 * H), cy + R.gauss(0, .045 * H)
            r = R.uniform(.005, .014) * H
            k = R.randint(5, 8)
            pts = [(px + math.cos(2 * math.pi * i / k + R.random() * .6) * r * R.uniform(.55, 1.3),
                    py + math.sin(2 * math.pi * i / k + R.random() * .6) * r * R.uniform(.55, 1.3)) for i in range(k)]
            f = Polygon(pts).buffer(0)
            if inner.contains(f):
                holes.append(f)
    return geo.difference(unary_union(holes)) if holes else geo


KERN_MARKS = ['period', 'comma', 'quoteright', 'quoteleft', 'quotedblright', 'quotedblleft', 'quotesingle', 'quotedbl', 'hyphen', 'endash', 'emdash', 'ellipsis', 'uni2010', 'uni2011']


def kerning(shapes):
    """Pulls open pairs (LT, AV, P., S') together until their white space matches a pair of upright stems.
    The white space is measured row by row, no deeper than DEEP, and the letters never come closer than GAP."""
    names = {c: ch for ch, c in zip(DIGITS, ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine'])}
    base = [n for n in shapes if len(n) == 1 or n in names or n in KERN_MARKS]
    DEEP, GAP, rows = 190, 44, [20 + 20 * i for i in range(35)]
    prof = {}
    for n in base:
        geo, w, sb, _ = shapes[n]
        x0, _, x1, _ = geo.bounds
        L, R = [], []
        for y in rows:
            cut = geo.intersection(LineString([(x0 - 9, y), (x1 + 9, y)]))
            L.append(DEEP if cut.is_empty else min(DEEP, cut.bounds[0] - x0))
            R.append(DEEP if cut.is_empty else min(DEEP, x1 - cut.bounds[2]))
        prof[n] = (L, R, affinity.translate(geo, sb - x0).simplify(1), (x1 - x0) + 2 * sb)
    white = lambda a, b: sum(min(DEEP, p + q) for p, q in zip(prof[a][1], prof[b][0])) / len(rows)
    norm = white('H', 'H')
    out = {}
    for a in base:
        for b in base:
            if a in KERN_MARKS and b in KERN_MARKS:
                continue
            k = -round((white(a, b) - norm - 14) * .8)
            if k > -8:
                continue
            k = max(k, -110)
            gap = 60 if a in KERN_MARKS or b in KERN_MARKS else GAP
            ga, adv = prof[a][2], prof[a][3]
            while k < 0 and ga.distance(affinity.translate(prof[b][2], adv + k)) < gap:
                k += 4
            if k <= -8:
                out[a, b] = k
    return out


def info(font, family):
    """Names and measurements, written into the UFO."""
    i = font.info
    i.familyName, i.styleName = family, 'Regular'
    i.styleMapFamilyName, i.styleMapStyleName = family, 'regular'
    i.versionMajor, i.versionMinor = int(VERSION.split('.')[0]), int(VERSION.split('.')[1])
    i.unitsPerEm, i.ascender, i.descender, i.capHeight, i.xHeight = UPM, 960, -260, CAP, SMALL[1]
    i.copyright = 'Copyright 2026 The Klem Country Project Authors (https://github.com/plainblackcreative/klem-country)'
    ps = family.replace(' ', '') + '-Regular'
    i.postscriptFontName, i.postscriptFullName = ps, family
    i.openTypeNameUniqueID = '%s;%s' % (VERSION, ps)
    i.openTypeNameVersion = 'Version ' + VERSION
    i.openTypeNameDesigner = i.openTypeNameManufacturer = 'PlainBlack Creative'
    i.openTypeNameDescription = "The lettering on Nicki's Eggs cartons, redrawn as a font. Lowercase are small capitals."
    i.openTypeNameLicense = ('This Font Software is licensed under the SIL Open Font License, Version 1.1. '
                             'This license is available with a FAQ at: https://openfontlicense.org')
    i.openTypeNameLicenseURL = 'https://openfontlicense.org'
    i.openTypeHheaAscender, i.openTypeHheaDescender, i.openTypeHheaLineGap = 960, -260, 0
    i.openTypeOS2TypoAscender, i.openTypeOS2TypoDescender, i.openTypeOS2TypoLineGap = 960, -260, 0
    i.openTypeOS2WinAscent, i.openTypeOS2WinDescent = 1000, 300
    i.openTypeOS2VendorID, i.openTypeOS2WeightClass, i.openTypeOS2Type, i.openTypeOS2Selection = 'PBLK', 400, [], [7]
    i.openTypeGaspRangeRecords = [{'rangeMaxPPEM': 65535, 'rangeGaspBehavior': [0, 1, 2, 3]}]     # smooth edges in Word on Windows
    i.postscriptUnderlinePosition, i.postscriptUnderlineThickness = -100, 50
    return ps


def build(rough):
    cap, sm = G(0, CAP), G(SMALL[0], SMALL[1] - SMALL[0])
    plain, anchors = {}, {}   # anchors: glyph name -> [(anchor, x, y)], x on the drawing's own scale
    shapes = {}   # glyph name -> (geometry, ink width, side bearing, unicode)

    def add(name, geo, w, sb, uni, ctx):
        geo = unary_union([Polygon(p.exterior, [r for r in p.interiors if Polygon(r).area > .004 * ctx.H ** 2])
                           for p in (geo.geoms if hasattr(geo, 'geoms') else [geo])])   # no slivers where strokes meet
        plain[name] = (geo, w, sb, uni)
        if rough:
            geo = speckle(geo, zlib.crc32(name.encode()), ctx.H)
        shapes[name] = (geo, w, sb, uni)
    for ch in LETTERS:
        geo, w = letter(ch, cap)
        add(ch, geo, w, cap.SB, ord(ch), cap)
        geo2, w2 = letter(ch, sm)
        add(ch.lower(), geo2, w2, sm.SB, ord(ch.lower()), sm)
        for kind, table in ACCENTS.items():
            if ch in table:
                cx = w / 2
                add('%s%s' % (ch, kind), unary_union([geo, mark(kind, cap, cx, cap.T)]), w, cap.SB, table[ch], cap)
                lo = ch.lower()
                add('%s%s' % (lo, kind), unary_union([geo2, mark(kind, sm, w2 / 2, sm.T)]), w2, sm.SB, table[ch] + (1 if kind == 'macron' else 0x20), sm)
    for ch in LETTERS:
        for g, c in ((cap, ch), (sm, ch.lower())):
            geo, w = letter(ch, g)
            anchors[c] = [('top', w / 2, g.T), ('bottom', foot(ch, g, w, ''), g.B)] + ([('ogonek', foot(ch, g, w, 'ogonek'), g.B)] if ch in 'AEIU' else [])
            for kind, (_, table) in MORE.items():
                if ch in table:
                    x, y = (foot(ch, g, w, kind), g.B) if kind in BELOW else (w / 2, g.T)
                    if ch == 'L' and kind == 'caron':
                        m = mark('caronalt', g, g.OV * 2 + g.SV + .035 * g.H, g.T)
                    elif ch == 'L':
                        m = mark(kind, g, g.OV + g.SV / 2 if kind == 'acute' else x, y)
                    else:
                        m = mark(kind, g, x, y)
                    if (c, kind) == ('i', 'dotaccent'):
                        continue                        # i with a dot is i itself
                    add(c + kind, unary_union([geo, m]), w, g.SB, composed(c, kind), g)
    for nm, (up, lo) in SPECIAL.items():
        for g, n, u in ((cap, nm, up), (sm, nm.lower(), lo)):
            geo, w = special(nm, g)
            add(n, geo, w, g.SB, u, g)
    for n, ch, u in (('dotlessi', 'I', 0x131), ('dotlessj', 'J', 0x237)):
        geo, w = letter(ch, sm)
        add(n, geo, w, sm.SB, u, sm)
    for kind, u in SPACING.items():
        m = mark(kind, cap, 0, cap.B if kind in BELOW else cap.T - .22 * cap.H)
        add('%s.sp' % kind, m, m.bounds[2] - m.bounds[0], cap.SB * 1.2, u, cap)
    marks = {}
    for kind, (u, _) in MORE.items():
        marks[kind + 'comb'] = (mark(kind, cap, 0, cap.B if kind in BELOW else cap.T), u, kind)
    names = ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine']
    for i, ch in enumerate(DIGITS):
        geo, w = letter(ch, cap)
        add(names[i], geo, w, cap.SB * 1.4, ord(ch), cap)
    for name, ch in PUNCT.items():
        geo, w = punct(name, cap)
        add(name, geo, w, cap.SB * (1.8 if name.startswith('quote') else 1.2), ord(ch), cap)

    family = 'Klem Country Rough' if rough else 'Klem Country'
    font = ufoLib2.Font()
    ps = info(font, family)
    blanks = {'space': (SPACE, 0x20), 'nbspace': (SPACE, 0xA0), 'enspace': (500, 0x2002), 'emspace': (1000, 0x2003),
              'thinspace': (90, 0x2009), 'narrownbspace': (90, 0x202F), 'zerowidthspace': (0, 0x200B)}
    order = ['.notdef'] + list(blanks) + list(shapes) + list(marks)
    nd = font.newGlyph('.notdef')
    nd.width = 500
    curves.draw(orient(Box(50, 0, 450, 720).difference(Box(110, 60, 390, 660))), nd.getPen())
    for sp, (width, uni) in blanks.items():
        font.newGlyph(sp).width = width
        font[sp].unicodes = [uni]
    for name, (geo, w, sb, uni) in shapes.items():
        x0, _, x1, _ = geo.bounds
        gl = font.newGlyph(name)
        gl.width = round(sb + (x1 - x0) + sb)
        gl.unicodes = [uni]
        for p in (geo.geoms if hasattr(geo, 'geoms') else [geo]):
            if p.area >= 4:
                curves.draw(orient(Polygon(p.exterior, p.interiors).simplify(.03)), gl.getPen(), sb - x0)
        for a, ax, ay in anchors.get(name, []):
            gl.appendAnchor({'name': a, 'x': round(ax + sb - x0), 'y': round(ay)})
    for name, (geo, uni, kind) in marks.items():               # combining accents: no width, hung on the letter's anchor
        gl = font.newGlyph(name)
        gl.width, gl.unicodes = 0, [uni]
        if rough:
            geo = speckle(geo, zlib.crc32(name.encode()), CAP)
        for p in (geo.geoms if hasattr(geo, 'geoms') else [geo]):
            curves.draw(orient(Polygon(p.exterior, p.interiors).simplify(.03)), gl.getPen())
        gl.appendAnchor({'name': '_ogonek' if kind == 'ogonek' else '_bottom' if kind in BELOW else '_top', 'x': 0, 'y': 0 if kind in BELOW else CAP})
    font.lib['public.openTypeCategories'] = dict({n: 'base' for n in shapes}, **{n: 'mark' for n in marks})
    pairs = kerning(plain)
    for ch in LETTERS:                                         # accented letters kern like their base letter
        for c in (ch, ch.lower()):
            same = [c] + [c + kind for kind, t in ACCENTS.items() if ch in t] + [c + kind for kind, (_, t) in MORE.items() if ch in t and c + kind in shapes]
            same += {'i': ['dotlessi'], 'j': ['dotlessj']}.get(c, [])
            for k, side in ((1, 'public.kern1.'), (0, 'public.kern2.')):
                more = [(n if c == ch else n.lower()) for n, pair in LIKE.items() if pair[k] == ch]
                own = [n for n in same if not (k and ch == 'L' and n.endswith('caron'))]      # Ľ has its accent in the way
                if len(own + more) > 1:
                    font.groups[side + c] = own + more
    for (a, b), k in pairs.items():
        font.kerning['public.kern1.' + a if 'public.kern1.' + a in font.groups else a,
                     'public.kern2.' + b if 'public.kern2.' + b in font.groups else b] = k
    font.lib['public.glyphOrder'] = order
    font.features.text = 'languagesystem DFLT dflt;\nlanguagesystem latn dflt;\n'     # accents attach in Latin text too
    if not rough:
        font.save(os.path.join(HERE, ps + '.ufo'), overwrite=True)
    fb = ufo2ft.compileTTF(font, removeOverlaps=False, inplace=False)
    ttf = os.path.join(ROOT, 'fonts', 'ttf', ps + '.ttf')
    os.makedirs(os.path.dirname(ttf), exist_ok=True)
    os.makedirs(os.path.join(ROOT, 'fonts', 'webfonts'), exist_ok=True)
    fb['prep'] = newTable('prep')                              # smooth small sizes on Windows (Google's standard line)
    fb['prep'].program = Program()
    fb['prep'].program.fromBytecode(bytes([184, 1, 255, 133, 176, 4, 141]))
    fb.save(ttf)
    f = TTFont(ttf)
    f.flavor = 'woff2'
    f.save(os.path.join(ROOT, 'fonts', 'webfonts', ps + '.woff2'))
    print(ps, len(order), 'glyphs', len(pairs), 'kern pairs')


if __name__ == '__main__':
    build(False)
    build(True)
