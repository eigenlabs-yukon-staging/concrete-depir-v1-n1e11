"""Cost script: two-server cube PIR (Chor-Goldreich-Kushilevitz-Sudan) with exact concrete costs (rules.md rev 6.4).

Standard library only, exact integers, deterministic.  It evaluates exactly the expressions of the cost theorem in
proof.md (section 5), lists the native point(s) of the submission, and builds the client circuits gate by gate.

Parameters: integers l1, l2, l3 >= 2; n0 = l1 l2 l3.  Index i < n0 is split as i = (i1 l2 + i2) l3 + i3.
    per server (both identical):
      S = n0,  R = B = ceil(n0 / w),  U = n0,
      GA = l1 l3 (2 l2 - 1) + l1 l2 (2 l3 - 1) + l1 (2 l3 - 1) + l3 (2 l1 - 1) + l2 (2 l1 - 1),
      GP = 0,  Cq = Ca = l1 + l2 + l3
    client:
      GQ = number of gates of build_query(l1, l2, l3) feeding an output (procedure-defined, section 4.3)
      GR = 3 (l1 + l2 + l3) - 1
    errors: perfect correctness, perfect privacy.
"""
from itertools import product

W = 32768

ZERO, ONE = -1, -2          # constant nodes


class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    # ----- construction -------------------------------------------------------------------------------
    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:                  # reduce to a function of one wire
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)        # a = NOT x, b = x
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)        # a = x, b = NOT x
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:                                       # canonical order: swap arguments
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):   # depends on one argument only
            if table == 0b1100: return a                          # f = x
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    # ----- measurement ----------------------------------------------------------------------------------
    def size(self, outputs):
        """Gates reachable from the outputs (unused gates are not part of the circuit)."""
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]



# ----------------------------------------------------------------------------- challenge reference divider
# add_constant and divmod_constant below are copied verbatim from the challenge's checkers/reference_circuits.py
# (checker 6.3-fix9), i.e. the reference circuit D of rules section 5.
def add_constant(c, x, const, width):
    """x (list of wires, LSB first) + const mod 2^width; returns (sum wires, carry out wire)."""
    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            out.append(c.XOR(xp, carry)); carry = c.AND(xp, carry)
        else:
            out.append(c.XNOR(xp, carry)); carry = c.OR(xp, carry)
    return out, carry


def divmod_constant(c, x, m):
    """Range-aware carry-delta restoring long division of x (wires, LSB first) by constant m >= 1.

    Output-level single-gate ODC-irredundant under {0, 1, a, ~a, b, ~b} (and zero absorbable NOTs)
    BY CONSTRUCTION over the full 2^len(x) domain for every len(x) >= 1 and m >= 1:
      - Strips trailing 2^k factor of m (wire-only).
      - For odd m_odd >= 3 with d = (m_odd - 1).bit_length(), each active step j uses the carry chain
        for xv + (2^w - m_odd) to produce ge = [xv >= m_odd] = q[j] and updates the remainder via
        the algebraic cancellation MUX(ge, xv[p], xv[p] ^ neg[p] ^ c_{p-1}) = xv[p] ^ (ge & (neg[p] ^ c_{p-1})),
        simplifying to xv[p] ^ ge at p = 0, at p >= (xmax - m_odd).bit_length() on the first active step,
        and at p = d - 1 on non-final steps (j > 0) whenever 3 * m_odd <= 2^(d + 1).
    Returns (quotient wires, remainder wires), quotient of len(x) bits, remainder of bit_length(m - 1) bits.
    Exact closed form D(n, m) for l = index_width(n), k = v_2(m), m_odd = m >> k, lh = l - k,
    d = (m_odd - 1).bit_length():
      0 if (m_odd == 1 or lh < d) else
      (2*d - 1 + max(0, ((1 << d) - 1 - m_odd).bit_length() - 1))
      + (lh - d) * (3*d - 1) - max(0, lh - d - 1) * int(3 * m_odd <= (1 << (d + 1))).
    """
    l = len(x)
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    if m_odd == 1:                                            # power of two: wiring only
        return x[k:] + [ZERO] * k, x[:k]
    if l <= k:
        return [ZERO] * l, x + [ZERO] * (k - l)
    x_hi = x[k:]
    lh = len(x_hi)
    d = (m_odd - 1).bit_length()
    small_m = (3 * m_odd <= (1 << (d + 1)))
    r, rmax = [], 0                                           # partial remainder wires and upper bound
    q_hi = [ZERO] * lh
    for j in range(lh - 1, -1, -1):
        xv = [x_hi[j]] + r                                    # 2R + x_j
        xmax = 2 * rmax + 1
        if xmax < m_odd:                                      # cannot reach m_odd yet: q_j = 0
            r, rmax = xv, xmax
            continue
        w_diff = (xmax - m_odd).bit_length()
        w_xv = len(xv)
        neg_w = (1 << w_xv) - m_odd                           # carry out of bit w_xv - 1 is [xv >= m_odd]
        carry = ZERO
        carries = [ZERO] * w_xv
        for p in range(w_xv):
            carries[p] = carry
            kb = (neg_w >> p) & 1
            xp = xv[p]
            carry = c.AND(xp, carry) if kb == 0 else c.OR(xp, carry)
        ge = carry
        q_hi[j] = ge
        new_r = []
        for p in range(d):
            if p == 0 or p >= w_diff or (j > 0 and p == d - 1 and small_m):
                new_r.append(c.XOR(xv[p], ge))
            else:
                kb = (neg_w >> p) & 1
                cp = carries[p]
                # ge & (~cp) is table 0b0100; ge & cp is table 0b1000
                delta = c.gate(0b0100 if kb else 0b1000, ge, cp)
                new_r.append(c.XOR(xv[p], delta))
        r = new_r
        rmax = m_odd - 1
    r = r + [ZERO] * (d - len(r))
    return q_hi + [ZERO] * k, x[:k] + r[:d]



def index_width(n):
    return max(1, (n - 1).bit_length())


def _slice(table, x, y, mask):
    """A two-input gate applied to bit-sliced values: bit j of each integer is the wire's value on input j."""
    out = 0
    if table & 1:
        out |= ~x & ~y
    if table & 2:
        out |= ~x & y
    if table & 4:
        out |= x & ~y
    if table & 8:
        out |= x & y
    return out & mask


def evaluate_sliced(c, columns, outputs):
    """Evaluate the built circuit on many inputs at once; columns[i] is the bit-sliced value of input wire i."""
    count = max(column.bit_length() for column in columns) if columns else 0
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: -1}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]] & mask, val[node[3]] & mask, mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] & mask for o in outputs], mask



# ----------------------------------------------------------------------------- one-hot decoder (proof.md §4.3)
def _and_table(na, nb):
    """Truth table of (x XOR na) AND (y XOR nb): bit (2x + y)."""
    return sum((((x ^ na) & (y ^ nb)) << (2 * x + y)) for x in (0, 1) for y in (0, 1))


def _decoder_raw(c, bits, count):
    """Recursive split decoder.  bits: wires (LSB first) of a value v; returns `count` signed literals
    (wire, neg) with literal t equal to [v == t] for every v < count.  Requires count > 2^(len(bits) - 1)."""
    k = len(bits)
    if k == 0:
        return [(ONE, 0)]
    if k == 1:
        return [(bits[0], 1), (bits[0], 0)][:count]
    kl = k // 2
    lo_bits, hi_bits = bits[:kl], bits[kl:]
    lo = _decoder_raw(c, lo_bits, 1 << kl)
    hi = _decoder_raw(c, hi_bits, -(-count // (1 << kl)))
    out = []
    for t in range(count):
        ha, hn = hi[t >> kl]
        la, ln = lo[t & ((1 << kl) - 1)]
        out.append((c.gate(_and_table(hn, ln), ha, la), 0))
    return out


def _columns_for_values(nbits, values):
    """Bit-sliced columns: bit j of column p is bit p of values[j]."""
    rev = values[::-1]
    return [int("".join("1" if (v >> p) & 1 else "0" for v in rev) or "0", 2) for p in range(nbits)]


def _eval_nodes(nodes, base, mask, start=0, val=None):
    val = dict(base) if val is None else val
    for i in range(start, len(nodes)):
        nd = nodes[i]
        if nd[0] == "g":
            val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[i] = ~val[nd[1]] & mask
    return val


def repair_restricted(nodes, input_wires, outputs, values):
    """Exact restricted-range single-gate repair (the rules §5 kind-3 standard, {0, 1, a, ~a, b, ~b}).

    nodes: a list of nodes in topological order (("in",), ("g", table, a, b), ("not", a)); input_wires: the input
    node ids (LSB first); outputs: list of signed literals (wire, neg); values: the valid input values.
    Repeatedly, in increasing node order, takes the first gate g reachable from an output and the first replacement
    r in the order (0, 1, a, ~a, b, ~b) such that substituting r for g leaves every output literal unchanged on every
    valid input, and substitutes it (consumers and outputs are rewired; a negated replacement is kept as a signed
    literal and absorbed into the consumers' truth tables).  Stops when no gate admits a replacement.
    Returns (nodes, outputs) of the repaired circuit (unreachable nodes are left in place but not counted)."""
    nodes = [tuple(nd) for nd in nodes]
    outputs = list(outputs)
    mask = (1 << len(values)) - 1
    base = {ZERO: 0, ONE: mask}
    for w_, col in zip(input_wires, _columns_for_values(len(input_wires), values)):
        base[w_] = col

    def lit_val(val, lit):
        u, ng = lit
        return (~val[u] & mask) if ng else val[u]

    val = _eval_nodes(nodes, base, mask)
    want = [lit_val(val, o) for o in outputs]
    while True:                                   # passes until a pass makes no substitution
        reach, stack = set(), [o[0] for o in outputs if o[0] >= 0]
        while stack:
            u = stack.pop()
            if u < 0 or u in reach:
                continue
            reach.add(u)
            nd = nodes[u]
            if nd[0] == "g":
                stack += [nd[2], nd[3]]
            elif nd[0] == "not":
                stack.append(nd[1])
        consumers = {}
        for i, nd in enumerate(nodes):
            if nd[0] == "g":
                consumers.setdefault(nd[2], set()).add(i)
                consumers.setdefault(nd[3], set()).add(i)
            elif nd[0] == "not":
                consumers.setdefault(nd[1], set()).add(i)
        out_pos = {}
        for k_, (ou, _) in enumerate(outputs):
            out_pos.setdefault(ou, []).append(k_)
        changed = False
        for g in sorted(reach):
            nd = nodes[g]
            if nd[0] not in ("g", "not"):
                continue
            if g not in out_pos and not consumers.get(g):
                continue                                  # already disconnected by an earlier substitution
            # descendants of g in topological order (the only nodes whose values a substitution can change)
            desc, st = set(), [g]
            while st:
                u = st.pop()
                for v_ in consumers.get(u, ()):
                    if v_ not in desc:
                        desc.add(v_)
                        st.append(v_)
            desc = sorted(desc)
            touched = set(desc) | {g}
            outs_hit = [k_ for k_, (ou, _) in enumerate(outputs) if ou in touched]
            ins = [nd[2], nd[3]] if nd[0] == "g" else [nd[1]]
            cands = [(ZERO, 0), (ONE, 0)]
            for a in ins:
                cands += [(a, 0), (a, 1)]
            for rep in cands:
                v2 = {g: (lit_val(val, rep) if rep[0] >= 0 else (0 if rep[0] == ZERO else mask))}
                get = lambda u: v2[u] if u in v2 else val[u]
                for i in desc:
                    ndi = nodes[i]
                    if ndi[0] == "g":
                        v2[i] = _slice(ndi[1], get(ndi[2]), get(ndi[3]), mask)
                    else:
                        v2[i] = ~get(ndi[1]) & mask
                ok = True
                for k_ in outs_hit:
                    ou, on = outputs[k_]
                    vv = get(ou)
                    if ((~vv & mask) if on else vv) != want[k_]:
                        ok = False
                        break
                if not ok:
                    continue
                ru, rn = rep                              # substitute r for g
                for i in sorted(consumers.get(g, ())):
                    ndi = nodes[i]
                    if ndi[0] == "g":
                        table, a, b = ndi[1], ndi[2], ndi[3]
                        if a == g:
                            a = ru
                            if rn:
                                table = sum(((table >> (2 * (x ^ 1) + y)) & 1) << (2 * x + y)
                                            for x in (0, 1) for y in (0, 1))
                        if b == g:
                            b = ru
                            if rn:
                                table = sum(((table >> (2 * x + (y ^ 1))) & 1) << (2 * x + y)
                                            for x in (0, 1) for y in (0, 1))
                        nodes[i] = ("g", table, a, b)
                        consumers.setdefault(ru, set()).add(i)
                    else:
                        raise AssertionError("decoder circuits contain no NOT nodes")
                consumers[g] = set()
                outputs = [((ru, on ^ rn) if ou == g else (ou, on)) for ou, on in outputs]
                out_pos = {}
                for k_, (ou, _) in enumerate(outputs):
                    out_pos.setdefault(ou, []).append(k_)
                for u in v2:
                    val[u] = v2[u]
                changed = True
                break
        if not changed:
            return nodes, outputs


def build_decoder(c, bits, count):
    """The decoder of proof.md §4.3: _decoder_raw followed by repair_restricted over the valid values [0, count),
    re-emitted into circuit c through the shared gate builder (constants folded, identical gates merged, every
    negation absorbed into the consuming gate's truth table or kept as an output literal).
    Returns `count` signed literals (wire, neg), literal t = [v == t] for every v < count."""
    k = len(bits)
    sub = Circuit()
    sb = [sub.input() for _ in range(k)]
    raw = _decoder_raw(sub, sb, count)
    nodes, outs = repair_restricted(sub.nodes, sb, raw, list(range(count)))
    # re-emit
    mp = {ZERO: (ZERO, 0), ONE: (ONE, 0)}
    for w_sub, w_main in zip(sb, bits):
        mp[w_sub] = (w_main, 0)
    needed, stack = set(), [o[0] for o in outs if o[0] >= 0]
    while stack:
        u = stack.pop()
        if u < 0 or u in needed:
            continue
        needed.add(u)
        nd = nodes[u]
        if nd[0] == "g":
            stack += [nd[2], nd[3]]
        elif nd[0] == "not":
            stack.append(nd[1])
    for u in sorted(needed):
        nd = nodes[u]
        if nd[0] == "in":
            continue
        if nd[0] == "not":
            a, an = mp[nd[1]]
            mp[u] = (a, an ^ 1)
            continue
        table, a, b = nd[1], nd[2], nd[3]
        (ma, an), (mb, bn) = mp[a], mp[b]
        t2 = sum(((table >> (2 * (x ^ an) + (y ^ bn))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        out = c.gate(t2, ma, mb)
        if out >= 0 and c.nodes[out][0] == "not":            # fold a NOT produced by the builder into a literal
            mp[u] = (c.nodes[out][1], 1)
        else:
            mp[u] = (out, 0)
    res = []
    for ou, on in outs:
        mu, mn = mp[ou]
        res.append((mu, mn ^ on))
    return res


# ----------------------------------------------------------------------------- the three circuits
def split_index(c, i_bits, l1, l2, l3):
    """i = i1 (l2 l3) + i2 l3 + i3 with two instances of the reference divider:
    (i1, r) = divmod(i, l2 l3) on the iw(n0) index wires, then (i2, i3) = divmod(r, l3) on the iw(l2 l3) low wires
    of the remainder r.  Returns the wires of i1, i2, i3 (LSB first), of widths iw(l1), iw(l2), iw(l3)."""
    i1, r = divmod_constant(c, i_bits, l2 * l3)
    r = (r + [ZERO] * index_width(l2 * l3))[:index_width(l2 * l3)]
    i2, i3 = divmod_constant(c, r, l3)
    w1, w2, w3 = index_width(l1), index_width(l2), index_width(l3)
    pad = lambda v, n: (v + [ZERO] * n)[:n]
    return pad(i1, w1), pad(i2, w2), pad(i3, w3)


def build_query(l1, l2, l3):
    """Query circuit (proof.md §4.3).  Inputs: the index i (index_width(n0) wires, LSB first), then the coins
    z1 (l1 wires), z2 (l2), z3 (l3).  Outputs: q1 = (z1, z2, z3) (wiring), q2 = (z1 ^ e_i1, z2 ^ e_i2, z3 ^ e_i3), and
    the client state d = (e_i1, e_i2, e_i3) as signed literals.
    Returns (circuit, i wires, z wires (3 lists), q2 wires (3 lists), d literals (3 lists))."""
    c = Circuit()
    n0 = l1 * l2 * l3
    i_bits = [c.input() for _ in range(index_width(n0))]
    z = [[c.input() for _ in range(l)] for l in (l1, l2, l3)]
    parts = split_index(c, i_bits, l1, l2, l3)
    d, q2 = [], []
    for k, (bits, l) in enumerate(zip(parts, (l1, l2, l3))):
        dk = build_decoder(c, bits, l)
        d.append(dk)
        q2.append([c.gate(0b1001 if dn else 0b0110, zt, du) for zt, (du, dn) in zip(z[k], dk)])
    return c, i_bits, z, q2, d


def query_outputs(q2, d):
    return [u for row in q2 for u in row] + [u for row in d for (u, _) in row]


_Q = {}


def Q(l1, l2, l3):
    if (l1, l2, l3) not in _Q:
        c, _, _, q2, d = build_query(l1, l2, l3)
        _Q[(l1, l2, l3)] = c.size(query_outputs(q2, d))
    return _Q[(l1, l2, l3)]


def GA_formula(l1, l2, l3):
    return (l1 * l3 * (2 * l2 - 1) + l1 * l2 * (2 * l3 - 1) + l1 * (2 * l3 - 1)
            + l3 * (2 * l1 - 1) + l2 * (2 * l1 - 1))


def GR_formula(l1, l2, l3):
    return 3 * (l1 + l2 + l3) - 1


def build_answer(l1, l2, l3):
    """Answer circuit of one server (proof.md §4.2), with the read outputs modelled as input wires x[a][b][c]
    (the database bit at position (a l2 + b) l3 + c).  Inputs: query s1 (l1), s2 (l2), s3 (l3), then x.
    Outputs P1 (l1 wires), P2 (l2), P3 (l3).  Returns (circuit, s, x, outputs)."""
    c = Circuit()
    s = [[c.input() for _ in range(l)] for l in (l1, l2, l3)]
    x = [[[c.input() for _ in range(l3)] for _ in range(l2)] for _ in range(l1)]

    def masked_sum(pairs):
        acc = None
        for m_, v_ in pairs:
            t = c.AND(m_, v_)
            acc = t if acc is None else c.XOR(acc, t)
        return acc
    Y = [[masked_sum((s[1][b], x[a][b][cc]) for b in range(l2)) for cc in range(l3)] for a in range(l1)]
    Z = [[masked_sum((s[2][cc], x[a][b][cc]) for cc in range(l3)) for b in range(l2)] for a in range(l1)]
    P1 = [masked_sum((s[2][cc], Y[a][cc]) for cc in range(l3)) for a in range(l1)]
    P3 = [masked_sum((s[0][a], Y[a][cc]) for a in range(l1)) for cc in range(l3)]
    P2 = [masked_sum((s[0][a], Z[a][b]) for a in range(l1)) for b in range(l2)]
    return c, s, x, P1 + P2 + P3


def build_reconstruct(l1, l2, l3, d_neg=None):
    """Reconstruction circuit (proof.md §4.4).  Inputs: the state d (l1 + l2 + l3 wires; d_neg gives the compile-time
    polarity of each, as produced by build_query), then server 1's answer A and server 2's answer B (each
    l1 + l2 + l3 wires, P1 | P2 | P3).  Output: XOR over all positions t of d_t AND (A_t XOR B_t)."""
    L = l1 + l2 + l3
    c = Circuit()
    d = [c.input() for _ in range(L)]
    A = [c.input() for _ in range(L)]
    B = [c.input() for _ in range(L)]
    d_neg = d_neg or [0] * L
    acc = None
    for t in range(L):
        y = c.XOR(A[t], B[t])
        m_ = c.gate(_and_table(d_neg[t], 0), d[t], y)
        acc = m_ if acc is None else c.XOR(acc, m_)
    return c, d, A, B, acc


# ----------------------------------------------------------------------------- the cost theorem (§5)
def point(l1, l2, l3):
    if min(l1, l2, l3) < 2:
        raise ValueError("needs l1, l2, l3 >= 2")
    n0 = l1 * l2 * l3
    L = l1 + l2 + l3
    R = -(-n0 // W)
    server = dict(S=n0, R=R, B=R, U=n0, GA=GA_formula(l1, l2, l3), GP=0, Cq=L, Ca=L)
    return dict(family="cube-xor-cgks", params=dict(l1=l1, l2=l2, l3=l3), n0=n0,
                servers=[dict(server), dict(server)], GQ=Q(l1, l2, l3), GR=GR_formula(l1, l2, l3),
                kc="perfect", kp="perfect")


PARAMS = [(4000, 5000, 5000)]


def native_points():
    return [point(*p) for p in PARAMS]


# ----------------------------------------------------------------------------- tests (rules §8.5)
def _lcg(h):
    return (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)


def _removable_scan(nodes, outputs, base, mask, exempt=()):
    """Single-gate {0, 1, a, ~a, b, ~b} scan: returns the gates (not in exempt) reachable from `outputs` (node ids)
    whose replacement leaves every output unchanged on every input encoded in the bit-sliced `base`.
    (Only the replaced gate's descendants are re-evaluated; all other values are unchanged by construction.)"""
    val = _eval_nodes(nodes, base, mask)
    reach, stack = set(), [o for o in outputs if o >= 0]
    while stack:
        u = stack.pop()
        if u < 0 or u in reach:
            continue
        reach.add(u)
        nd = nodes[u]
        if nd[0] == "g":
            stack += [nd[2], nd[3]]
        elif nd[0] == "not":
            stack.append(nd[1])
    consumers = {}
    for i, nd in enumerate(nodes):
        if i not in reach:
            continue
        if nd[0] == "g":
            consumers.setdefault(nd[2], []).append(i)
            if nd[3] != nd[2]:
                consumers.setdefault(nd[3], []).append(i)
        elif nd[0] == "not":
            consumers.setdefault(nd[1], []).append(i)
    out_list = [o for o in outputs if o >= 0]
    found = []
    for g in sorted(reach):
        nd = nodes[g]
        if nd[0] not in ("g", "not") or g in exempt:
            continue
        desc, st = set(), [g]
        while st:
            u = st.pop()
            for v_ in consumers.get(u, ()):
                if v_ not in desc:
                    desc.add(v_)
                    st.append(v_)
        desc = sorted(desc)
        touched = set(desc) | {g}
        outs_hit = [o for o in out_list if o in touched]
        ins = [nd[2], nd[3]] if nd[0] == "g" else [nd[1]]
        cands = [0, mask] + [f(val[a]) for a in ins for f in (lambda v: v, lambda v: ~v & mask)]
        for cv in cands:
            v2 = {g: cv}
            get = lambda u: v2[u] if u in v2 else val[u]
            for i in desc:
                ndi = nodes[i]
                if ndi[0] == "g":
                    v2[i] = _slice(ndi[1], get(ndi[2]), get(ndi[3]), mask)
                else:
                    v2[i] = ~get(ndi[1]) & mask
            if all(get(o) == val[o] for o in outs_hit):
                found.append(g)
                break
    return found


def _divider_nodes(l1, l2, l3):
    """Node ids of the two reference-divider instances inside build_query (rules §5: exempt reference circuits)."""
    c = Circuit()
    n0 = l1 * l2 * l3
    i_bits = [c.input() for _ in range(index_width(n0))]
    for l in (l1, l2, l3):
        for _ in range(l):
            c.input()
    split_index(c, i_bits, l1, l2, l3)
    return set(u for u, nd in enumerate(c.nodes) if nd[0] != "in")


SMALL_CASES = [(2, 2, 2), (3, 2, 2), (2, 3, 5), (3, 4, 3), (4, 3, 5), (5, 5, 4), (3, 6, 7), (7, 3, 2)]


def protocol_test(cases=SMALL_CASES, seeds=(1, 2)):
    """End-to-end exhaustive test of the scheme of proof.md §1 with the counted circuits.

    For each (l1, l2, l3) and two pseudo-random databases: for EVERY index i < n0 and EVERY coin string
    z in {0,1}^(l1 + l2 + l3) (bit-sliced over z), evaluates build_query (including its two reference dividers),
    checks q2 = z XOR (e_i1, e_i2, e_i3) and d = (e_i1, e_i2, e_i3), evaluates build_answer on both queries
    against the database, evaluates build_reconstruct on the state and both answers, and asserts the output is
    x_i.  Asserts that build_answer has exactly GA_formula gates and build_reconstruct exactly GR_formula gates
    (both feeding their outputs), and that build_query has Q(l1, l2, l3) gates feeding its outputs.
    Returns the number of executions checked."""
    checked = 0
    for l1, l2, l3 in cases:
        n0 = l1 * l2 * l3
        L = l1 + l2 + l3
        cq, i_w, z_w, q2_w, d_l = build_query(l1, l2, l3)
        assert cq.size(query_outputs(q2_w, d_l)) == Q(l1, l2, l3)
        ca, s_w, x_w, a_out = build_answer(l1, l2, l3)
        assert ca.size(a_out) == GA_formula(l1, l2, l3), ("GA", l1, l2, l3)
        d_flat = [lit for row in d_l for lit in row]
        cr, rd_w, rA_w, rB_w, r_out = build_reconstruct(l1, l2, l3, [ng for _, ng in d_flat])
        assert cr.size([r_out]) == GR_formula(l1, l2, l3), ("GR", l1, l2, l3)
        nz = 1 << L
        mask = (1 << nz) - 1
        z_cols = _columns_for_values(L, list(range(nz)))          # bit z of column p = bit p of z
        for seed in seeds:
            h = 0x9E3779B97F4A7C15 ^ (seed * 1000003 + l1 * 10007 + l2 * 101 + l3)
            x = []
            for _ in range(n0):
                h = _lcg(h)
                x.append((h >> 41) & 1)
            for i in range(n0):
                i1, rem = divmod(i, l2 * l3)
                i2, i3 = divmod(rem, l3)
                base = {ZERO: 0, ONE: mask}
                for p, w_ in enumerate(i_w):
                    base[w_] = mask if (i >> p) & 1 else 0
                flat_z = [w_ for row in z_w for w_ in row]
                for p, w_ in enumerate(flat_z):
                    base[w_] = z_cols[p]
                val = _eval_nodes(cq.nodes, base, mask)
                onehot = [1 if t == i1 else 0 for t in range(l1)] + [1 if t == i2 else 0 for t in range(l2)] + \
                         [1 if t == i3 else 0 for t in range(l3)]
                q2_flat = [u for row in q2_w for u in row]
                for p in range(L):
                    want_q2 = z_cols[p] ^ (mask if onehot[p] else 0)
                    assert val[q2_flat[p]] == want_q2, ("q2", l1, l2, l3, i, p)
                    du, dn = d_flat[p]
                    dv = val[du] if du >= 0 else (0 if du == ZERO else mask)
                    dv = (~dv & mask) if dn else dv
                    assert dv == (mask if onehot[p] else 0), ("d", l1, l2, l3, i, p)
                answers = []
                for qcols in ([z_cols[p] for p in range(L)], [val[u] for u in q2_flat]):
                    ab = {ZERO: 0, ONE: mask}
                    flat_s = [w_ for row in s_w for w_ in row]
                    for p, w_ in enumerate(flat_s):
                        ab[w_] = qcols[p]
                    for a in range(l1):
                        for b in range(l2):
                            for cc in range(l3):
                                ab[x_w[a][b][cc]] = mask if x[(a * l2 + b) * l3 + cc] else 0
                    av = _eval_nodes(ca.nodes, ab, mask)
                    answers.append([av[u] for u in a_out])
                rb = {ZERO: 0, ONE: mask}
                for p in range(L):
                    du, dn = d_flat[p]
                    dv = val[du] if du >= 0 else (0 if du == ZERO else mask)
                    rb[rd_w[p]] = dv                                   # the state wire as produced (polarity in d_neg)
                    rb[rA_w[p]] = answers[0][p]
                    rb[rB_w[p]] = answers[1][p]
                rv = _eval_nodes(cr.nodes, rb, mask)
                assert rv[r_out] == (mask if x[i] else 0), ("protocol", l1, l2, l3, seed, i)
                checked += nz
    return checked


SCAN_CASES = [(2, 2, 2), (3, 2, 2), (2, 3, 5), (3, 4, 3), (5, 2, 3)]


def _scan_databases(n0):
    """The databases used by the answer and reconstruction scans: all-zero, all-one, every unit vector and every
    complemented unit vector (so every database bit takes both values against every background)."""
    full = (1 << n0) - 1
    return [0, full] + [1 << p for p in range(n0)] + [full ^ (1 << p) for p in range(n0)]


def removable_scan_small(cases=SCAN_CASES):
    """Rules §5 kind 3 at the small cases: exhaustive single-gate {0, 1, a, ~a, b, ~b} scans of
      - build_query over every index i < n0 and every coin string z (the two reference-divider instances are
        exempt, rules §5), outputs q2 and the state d;
      - build_answer over every query string (s1, s2, s3) and the databases of _scan_databases(n0) plus four
        pseudo-random ones;
      - build_reconstruct over every execution (every i, every z) on six databases: all-zero, all-one and four
        pseudo-random ones.
    Returns a list of (case, circuit, gate) found removable (expected empty)."""
    found = []
    for l1, l2, l3 in cases:
        n0 = l1 * l2 * l3
        L = l1 + l2 + l3
        # query: all (i, z)
        cq, i_w, z_w, q2_w, d_l = build_query(l1, l2, l3)
        flat_z = [w_ for row in z_w for w_ in row]
        vals = [(i, zz) for i in range(n0) for zz in range(1 << L)]
        mask = (1 << len(vals)) - 1
        base = {ZERO: 0, ONE: mask}
        icols = _columns_for_values(len(i_w), [i for i, _ in vals])
        zcols = _columns_for_values(L, [zz for _, zz in vals])
        for w_, col in zip(i_w, icols):
            base[w_] = col
        for w_, col in zip(flat_z, zcols):
            base[w_] = col
        outs = query_outputs(q2_w, d_l)
        for g in _removable_scan(cq.nodes, outs, base, mask, exempt=_divider_nodes(l1, l2, l3)):
            found.append(((l1, l2, l3), "query", g))
        # answer: all query strings, several databases
        ca, s_w, x_w, a_out = build_answer(l1, l2, l3)
        flat_s = [w_ for row in s_w for w_ in row]
        flat_x = [x_w[a][b][cc] for a in range(l1) for b in range(l2) for cc in range(l3)]
        scan_dbs = _scan_databases(n0)
        h = 0xC2B2AE3D27D4EB4F ^ n0
        for _ in range(4):
            db = 0
            for p in range(n0):
                h = _lcg(h)
                db |= ((h >> 37) & 1) << p
            scan_dbs.append(db)
        vals = [(sv, db) for db in scan_dbs for sv in range(1 << L)]
        mask = (1 << len(vals)) - 1
        base = {ZERO: 0, ONE: mask}
        for w_, col in zip(flat_s, _columns_for_values(L, [sv for sv, _ in vals])):
            base[w_] = col
        for w_, col in zip(flat_x, _columns_for_values(n0, [db for _, db in vals])):
            base[w_] = col
        for g in _removable_scan(ca.nodes, a_out, base, mask):
            found.append(((l1, l2, l3), "answer", g))
        # reconstruct: all executions (i, z, database)
        d_flat = [lit for row in d_l for lit in row]
        cr, rd_w, rA_w, rB_w, r_out = build_reconstruct(l1, l2, l3, [ng for _, ng in d_flat])
        ans_vals = {}
        av_all = _eval_nodes(ca.nodes, base, mask)
        rows = []
        for k_, (sv, db) in enumerate(vals):
            ans_vals[(sv, db)] = sum(((av_all[u] >> k_) & 1) << p for p, u in enumerate(a_out))
        full_db = (1 << n0) - 1
        dbs = [0, full_db]
        h = 0xC2B2AE3D27D4EB4F ^ n0
        for _ in range(4):
            db = 0
            for p in range(n0):
                h = _lcg(h)
                db |= ((h >> 37) & 1) << p
            dbs.append(db)
        for db in dbs:
            if (0, db) not in ans_vals:
                continue
            for i in range(n0):
                i1, rem = divmod(i, l2 * l3)
                i2, i3 = divmod(rem, l3)
                e = (1 << i1) | (1 << (l1 + i2)) | (1 << (l1 + l2 + i3))
                dstate = 0
                for p, (du, dn) in enumerate(d_flat):
                    if ((e >> p) & 1) ^ dn:
                        dstate |= 1 << p
                for zz in range(1 << L):
                    rows.append((dstate, ans_vals[(zz, db)], ans_vals[(zz ^ e, db)]))
        mask = (1 << len(rows)) - 1
        base = {ZERO: 0, ONE: mask}
        for w_, col in zip(rd_w, _columns_for_values(L, [r_[0] for r_ in rows])):
            base[w_] = col
        for w_, col in zip(rA_w, _columns_for_values(L, [r_[1] for r_ in rows])):
            base[w_] = col
        for w_, col in zip(rB_w, _columns_for_values(L, [r_[2] for r_ in rows])):
            base[w_] = col
        for g in _removable_scan(cr.nodes, [r_out], base, mask):
            found.append(((l1, l2, l3), "reconstruct", g))
    return found


def listed_query_test(params=None, samples=4096):
    """At every listed point: (1) each repaired decoder, rebuilt standalone, is checked exhaustively on its valid
    values [0, l) (literal t = [v == t]) and scanned for single-gate removable gates over [0, l) (none expected);
    (2) the full build_query circuit (with both reference dividers) is evaluated on `samples` deterministic indices
    (including 0, n0 - 1 and the boundaries of every part) with pseudo-random coins, checking q2 and d.
    Returns the number of output-wire checks."""
    params = PARAMS if params is None else params
    checked = 0
    for l1, l2, l3 in params:
        for l in (l1, l2, l3):
            c = Circuit()
            bits = [c.input() for _ in range(index_width(l))]
            lits = build_decoder(c, bits, l)
            mask = (1 << l) - 1
            base = {ZERO: 0, ONE: mask}
            for w_, col in zip(bits, _columns_for_values(len(bits), list(range(l)))):
                base[w_] = col
            val = _eval_nodes(c.nodes, base, mask)
            for t, (u, ng) in enumerate(lits):
                v = val[u] if u >= 0 else (0 if u == ZERO else mask)
                v = (~v & mask) if ng else v
                assert v == 1 << t, ("decoder", l, t)
                checked += l
            assert not _removable_scan(c.nodes, [u for u, _ in lits], base, mask), ("decoder removable", l)
        n0 = l1 * l2 * l3
        L = l1 + l2 + l3
        cq, i_w, z_w, q2_w, d_l = build_query(l1, l2, l3)
        idx = {0, n0 - 1}
        for a in (0, 1, l1 - 2, l1 - 1):
            for b in (0, 1, l2 - 2, l2 - 1):
                for cc in (0, 1, l3 - 2, l3 - 1):
                    idx.add((a * l2 + b) * l3 + cc)
        h = 0x123456789ABCDEF ^ n0
        while len(idx) < samples:
            h = _lcg(h)
            idx.add(h % n0)
        idx = sorted(idx)
        zs = []
        for _ in idx:
            zz = 0
            for k_ in range(0, L, 60):
                h = _lcg(h)
                zz |= (h >> 4) << k_
            zs.append(zz & ((1 << L) - 1))
        mask = (1 << len(idx)) - 1
        base = {ZERO: 0, ONE: mask}
        for w_, col in zip(i_w, _columns_for_values(len(i_w), idx)):
            base[w_] = col
        flat_z = [w_ for row in z_w for w_ in row]
        zcols = _columns_for_values(L, zs)
        for w_, col in zip(flat_z, zcols):
            base[w_] = col
        val = _eval_nodes(cq.nodes, base, mask)
        q2_flat = [u for row in q2_w for u in row]
        d_flat = [lit for row in d_l for lit in row]
        e_cols = [0] * L
        for j, i in enumerate(idx):
            i1, rem = divmod(i, l2 * l3)
            i2, i3 = divmod(rem, l3)
            for p in (i1, l1 + i2, l1 + l2 + i3):
                e_cols[p] |= 1 << j
        for p in range(L):
            assert val[q2_flat[p]] == zcols[p] ^ e_cols[p], ("q2 listed", l1, l2, l3, p)
            du, dn = d_flat[p]
            dv = val[du] if du >= 0 else (0 if du == ZERO else mask)
            assert ((~dv & mask) if dn else dv) == e_cols[p], ("d listed", l1, l2, l3, p)
            checked += 2 * len(idx)
    return checked


def small_case_test():
    n_exec = protocol_test()
    found = removable_scan_small()
    assert not found, ("removable gates", found[:8])
    n_listed = listed_query_test()
    return {"protocol_executions": n_exec, "removable_found": 0, "listed_query_checks": n_listed}


# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            print(p["params"], "n0=%d" % p["n0"], "W=%d" % (W * s["R"] + s["GA"]), "S=%d" % s["S"],
                  "C=%d" % (s["Cq"] + s["Ca"]), "L=%d" % (p["GQ"] + p["GR"]), "P=%d" % (s["S"] + s["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        out = {"mode": "small_case_test", "passed": True}
        out.update(small_case_test())
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for p in native_points():
            s1, s2 = p["servers"][0], p["servers"][1]
            pr = p["params"]
            out.append({
                "id": "cube_%d_%d_%d" % (pr["l1"], pr["l2"], pr["l3"]),
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": []}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
