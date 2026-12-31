"""Cost script: two-server cube PIR (Chor-Goldreich-Kushilevitz-Sudan, d = 3) whose servers answer from precomputed
subset-sum tables ("four Russians"), with exact concrete costs (rules.md rev 6.4).

Standard library only, exact integers, deterministic.  It evaluates exactly the expressions of the cost theorem in
proof.md (section 5), lists the native points of the submission, and builds the circuits gate by gate for the tests.

Parameters: integers l1, l2 >= 2, l3 = 2^t >= 2, with w | l1 l3 and w | l2 l3, and two chunk-width specifications
gA, gB: dimension 2 ([l2]) is cut into kA chunks of consecutive values (pass A), dimension 1 ([l1]) into kB chunks
(pass B); a specification is a single width (the last chunk shorter if it does not divide the length) or an explicit
tuple of widths summing to the length.  n0 = l1 l2 l3; index i = (i1 l2 + i2) l3 + i3.
EA = l1 l3, EB = l2 l3 (entry sizes, whole blocks).
    per server (both identical):
      S = EA * sum_{A chunks} 2^g + EB * sum_{B chunks} 2^g,   R = B = (kA EA + kB EB) / w,  U = w R,
      GA = (kA - 1) EA + (kB - 1) EB + l1 (2 l3 - 1) + l3 (2 l1 - 1) + l2 (2 l3 - 1),
      GP = EA * sum_{A chunks} (2^g - g - 1) + EB * sum_{B chunks} (2^g - g - 1),
      Cq = Ca = l1 + l2 + l3
    client:
      GQ = number of gates of build_query feeding an output (procedure-defined, section 4.3)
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



# ----------------------------------------------------------------------------- parameters
def chunks(length, g):
    """Cut [0, length) into consecutive chunks.  g is either an integer width (chunks of g values, the last one
    shorter if g does not divide length) or an explicit tuple of positive widths summing to length.
    Returns a list of (start, width)."""
    if isinstance(g, (tuple, list)):
        if any(v < 1 for v in g) or sum(g) != length:
            raise ValueError("chunk widths must be positive and sum to the length")
        widths = list(g)
    else:
        widths = [min(g, length - s) for s in range(0, length, g)]
    out, s = [], 0
    for v in widths:
        out.append((s, v))
        s += v
    return out


def check_params(l1, l2, l3, gA, gB, w):
    if min(l1, l2) < 2 or l3 < 2 or l3 & (l3 - 1):
        raise ValueError("needs l1, l2 >= 2 and l3 a power of two >= 2")
    chunks(l2, gA), chunks(l1, gB)                       # validates explicit widths
    if not isinstance(gA, (tuple, list)) and gA < 1 or not isinstance(gB, (tuple, list)) and gB < 1:
        raise ValueError("needs gA, gB >= 1")
    if (l1 * l3) % w or (l2 * l3) % w:
        raise ValueError("needs w | l1 l3 and w | l2 l3")


def layout(l1, l2, l3, gA, gB, w):
    """Block layout of DS_j (proof.md §1): the tables of pass A (one per chunk of dimension 2), then those of pass B
    (one per chunk of dimension 1).  The table of a chunk of width g occupies 2^g * E / w consecutive blocks, block
    base + r 2^g + mu holding bits [r w, (r + 1) w) of entry mu.  Returns two lists of (start, width, base)."""
    EA, EB = l1 * l3, l2 * l3
    tabA, tabB, base = [], [], 0
    for s, g in chunks(l2, gA):
        tabA.append((s, g, base))
        base += (EA // w) << g
    for s, g in chunks(l1, gB):
        tabB.append((s, g, base))
        base += (EB // w) << g
    return tabA, tabB, base


# ----------------------------------------------------------------------------- the circuits
def split_index(c, i_bits, l1, l2, l3):
    """i = (i1 l2 + i2) l3 + i3 with l3 = 2^t: i3 is the low t index wires and q = i >> t the other iw(l1 l2) wires
    (wiring); (i1, i2) = divmod(q, l2) with one instance of the reference divider D(l1 l2, l2).
    Returns the wires of i1, i2, i3 (LSB first), of widths iw(l1), iw(l2), iw(l3)."""
    t = l3.bit_length() - 1
    q = i_bits[t:]
    assert len(q) == index_width(l1 * l2)
    i1, i2 = divmod_constant(c, q, l2)
    pad = lambda v, n: (v + [ZERO] * n)[:n]
    return pad(i1, index_width(l1)), pad(i2, index_width(l2)), pad(i_bits[:t], index_width(l3))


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


def _divider_nodes(l1, l2, l3):
    """Node ids of the reference-divider instance inside build_query (rules §5: exempt reference circuit)."""
    c = Circuit()
    n0 = l1 * l2 * l3
    i_bits = [c.input() for _ in range(index_width(n0))]
    for l in (l1, l2, l3):
        for _ in range(l):
            c.input()
    split_index(c, i_bits, l1, l2, l3)
    return set(u for u, nd in enumerate(c.nodes) if nd[0] != "in")


def GA_formula(l1, l2, l3, gA, gB):
    kA, kB = len(chunks(l2, gA)), len(chunks(l1, gB))
    return ((kA - 1) * l1 * l3 + (kB - 1) * l2 * l3
            + l1 * (2 * l3 - 1) + l3 * (2 * l1 - 1) + l2 * (2 * l3 - 1))


def GP_formula(l1, l2, l3, gA, gB):
    return (l1 * l3 * sum((1 << g) - g - 1 for _, g in chunks(l2, gA))
            + l2 * l3 * sum((1 << g) - g - 1 for _, g in chunks(l1, gB)))


def S_formula(l1, l2, l3, gA, gB):
    return (l1 * l3 * sum(1 << g for _, g in chunks(l2, gA))
            + l2 * l3 * sum(1 << g for _, g in chunks(l1, gB)))


def R_formula(l1, l2, l3, gA, gB, w):
    return (len(chunks(l2, gA)) * l1 * l3 + len(chunks(l1, gB)) * l2 * l3) // w


def GR_formula(l1, l2, l3):
    return 3 * (l1 + l2 + l3) - 1


def build_preprocess(l1, l2, l3, gA, gB, w):
    """Preprocessing circuit (proof.md §4.1).  Input: the database x (n0 wires, position (a l2 + b) l3 + c).
    Output: DS_j as a list of S wires (constants ZERO for the zero entries).  Entry mu of the table of a chunk is
    built from earlier entries: mu = 0 -> constant 0; |mu| = 1 -> the database bits themselves (wires);
    |mu| >= 2 -> T[mu] = T[mu - low(mu)] XOR T[low(mu)], one gate per bit.  Returns (circuit, x wires, DS wires)."""
    check_params(l1, l2, l3, gA, gB, w)
    c = Circuit()
    x = [c.input() for _ in range(l1 * l2 * l3)]
    tabA, tabB, nblocks = layout(l1, l2, l3, gA, gB, w)
    ds = [ZERO] * (nblocks * w)
    for tabs, E, row in ((tabA, l1 * l3, lambda u, p: x[((p // l3) * l2 + u) * l3 + p % l3]),
                         (tabB, l2 * l3, lambda u, p: x[(u * l2 + p // l3) * l3 + p % l3])):
        for s, g, base in tabs:
            T = [None] * (1 << g)
            T[0] = [ZERO] * E
            for mu in range(1, 1 << g):
                low = mu & -mu
                if mu == low:
                    u = s + low.bit_length() - 1
                    T[mu] = [row(u, p) for p in range(E)]
                else:
                    T[mu] = [c.XOR(a_, b_) for a_, b_ in zip(T[mu ^ low], T[low])]
            for mu in range(1 << g):
                for r in range(E // w):
                    blk = base + (r << g) + mu
                    ds[blk * w:(blk + 1) * w] = T[mu][r * w:(r + 1) * w]
    return c, x, ds


def read_plan(l1, l2, l3, gA, gB, w):
    """The read nodes of the answer circuit (proof.md §4.2), in order: (pass, chunk start, width, r, base_r), where the
    node's address is base_r + (offset = the width query wires of the chunk, LSB first), base_r = base + r 2^g."""
    tabA, tabB, _ = layout(l1, l2, l3, gA, gB, w)
    plan = []
    for s, g, base in tabA:
        for r in range((l1 * l3) // w):
            plan.append(("A", s, g, r, base + (r << g)))
    for s, g, base in tabB:
        for r in range((l2 * l3) // w):
            plan.append(("B", s, g, r, base + (r << g)))
    return plan


def read_address(node, s_vals):
    """Address of a read node given the query bits s_vals = (s1, s2, s3) as 0/1 lists."""
    p, s, g, r, base_r = node
    q = s_vals[1] if p == "A" else s_vals[0]
    return base_r + sum(q[s + u] << u for u in range(g))


def build_answer(l1, l2, l3, gA, gB, w):
    """Answer circuit of one server (proof.md §4.2), with the read nodes' output wires modelled as input wires
    (their values are supplied by the evaluator from DS_j at the address given by read_address).
    Inputs: query s1 (l1), s2 (l2), s3 (l3), then the w output wires of each read node in read_plan order.
    Outputs P1 (l1 wires), P2 (l2), P3 (l3).  Returns (circuit, s wires, read wires (list per node), outputs)."""
    check_params(l1, l2, l3, gA, gB, w)
    c = Circuit()
    s = [[c.input() for _ in range(l)] for l in (l1, l2, l3)]
    plan = read_plan(l1, l2, l3, gA, gB, w)
    rd = [[c.input() for _ in range(w)] for _ in plan]
    EA, EB = l1 * l3, l2 * l3
    nA = EA // w
    kA = len(chunks(l2, gA))
    Y = [None] * EA
    Z = [None] * EB
    for k_, node in enumerate(plan):
        p, _, _, r, _ = node
        tgt = Y if p == "A" else Z
        for o in range(w):
            pos = r * w + o
            tgt[pos] = rd[k_][o] if tgt[pos] is None else c.XOR(tgt[pos], rd[k_][o])

    def masked_sum(pairs):
        acc = None
        for m_, v_ in pairs:
            t_ = c.AND(m_, v_)
            acc = t_ if acc is None else c.XOR(acc, t_)
        return acc
    P1 = [masked_sum((s[2][cc], Y[a * l3 + cc]) for cc in range(l3)) for a in range(l1)]
    P2 = [masked_sum((s[2][cc], Z[b * l3 + cc]) for cc in range(l3)) for b in range(l2)]
    P3 = [masked_sum((s[0][a], Y[a * l3 + cc]) for a in range(l1)) for cc in range(l3)]
    return c, s, rd, P1 + P2 + P3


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
def point(l1, l2, l3, gA, gB, w=W):
    check_params(l1, l2, l3, gA, gB, w)
    n0 = l1 * l2 * l3
    L = l1 + l2 + l3
    R = R_formula(l1, l2, l3, gA, gB, w)
    server = dict(S=S_formula(l1, l2, l3, gA, gB), R=R, B=R, U=w * R, GA=GA_formula(l1, l2, l3, gA, gB),
                  GP=GP_formula(l1, l2, l3, gA, gB), Cq=L, Ca=L)
    return dict(family="cube-xor-cgks-tables", params=dict(l1=l1, l2=l2, l3=l3, gA=gA, gB=gB), n0=n0,
                servers=[dict(server), dict(server)], GQ=Q(l1, l2, l3), GR=GR_formula(l1, l2, l3),
                kc="perfect", kp="perfect")


# (l1, l2, l3, pass-A chunk widths over [l2], pass-B chunk widths over [l1]):
#   pass A: 153 chunks of 12 then 252 of 13 (153*12 + 252*13 = 5112); pass B: 216 of 12 then 168 of 13 (= 4776).
PARAMS = [(4776, 5112, 4096, (12,) * 153 + (13,) * 252, (12,) * 216 + (13,) * 168)]
# The same dimensions with uniform chunk widths g = 2, ..., 11 in both passes: smaller tables, more server work
# (proof.md section 6, storage / work trade-off points).
PARAMS += [(4776, 5112, 4096, g, g) for g in range(2, 12)]


def widths_label(g):
    """Compact run-length label of a chunk-width specification, e.g. 12x153+13x252."""
    if not isinstance(g, (tuple, list)):
        return str(g)
    runs = []
    for v in g:
        if runs and runs[-1][0] == v:
            runs[-1][1] += 1
        else:
            runs.append([v, 1])
    return "+".join("%dx%d" % (v, k) for v, k in runs)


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




def _bits(v, n):
    return [(v >> p) & 1 for p in range(n)]


def _random_db(n0, seed):
    h = 0x9E3779B97F4A7C15 ^ (seed * 1000003 + n0)
    x = []
    for _ in range(n0):
        h = _lcg(h)
        x.append((h >> 41) & 1)
    return x


def ds_direct(l1, l2, l3, gA, gB, w, x):
    """DS_j computed directly from its definition (proof.md §1), independently of build_preprocess."""
    tabA, tabB, nblocks = layout(l1, l2, l3, gA, gB, w)
    ds = [0] * (nblocks * w)
    for a in range(l1):
        for b in range(l2):
            for cc in range(l3):
                v = x[(a * l2 + b) * l3 + cc]
                if not v:
                    continue
                for s, g, base in tabA:                   # entry mu of A-chunk s: XOR over b in chunk with mu bit set
                    if s <= b < s + g:
                        pos = a * l3 + cc
                        for mu in range(1 << g):
                            if (mu >> (b - s)) & 1:
                                blk = base + ((pos // w) << g) + mu
                                ds[blk * w + pos % w] ^= 1
                for s, g, base in tabB:
                    if s <= a < s + g:
                        pos = b * l3 + cc
                        for mu in range(1 << g):
                            if (mu >> (a - s)) & 1:
                                blk = base + ((pos // w) << g) + mu
                                ds[blk * w + pos % w] ^= 1
    return ds


def _answer_columns(plan, rd, s_w, ds, w, qlist, L, l1, l2):
    """Bit-sliced input columns of the answer circuit for a list of query integers qlist (bit p = query bit p):
    query wires, and the read wires with the DS_j bits at each read node's address (rules §3 read semantics)."""
    cols = {}
    flat_s = [u for row in s_w for u in row]
    for p, u in enumerate(flat_s):
        cols[u] = sum(((q >> p) & 1) << j for j, q in enumerate(qlist))
    for k_, node in enumerate(plan):
        acc = [0] * w
        for j, q in enumerate(qlist):
            sv = (_bits(q, l1), _bits(q >> l1, l2), None)
            addr = read_address(node, sv)
            assert 0 <= addr < len(ds) // w
            blk = ds[addr * w:(addr + 1) * w]
            for o in range(w):
                if blk[o]:
                    acc[o] |= 1 << j
        for o in range(w):
            cols[rd[k_][o]] = acc[o]
    return cols


# (l1, l2, l3, gA, gB, w): remainder chunks in both passes, single-chunk passes, width-1 chunks, entries of
# several blocks, w = 1.
SMALL_CASES = [(2, 2, 2, 1, 1, 2), (3, 2, 2, 2, 1, 2), (2, 3, 2, 2, 2, 2), (3, 3, 4, 2, 2, 4), (5, 3, 2, 2, 3, 2),
               (3, 5, 4, 3, 2, 4), (4, 3, 2, 3, 4, 1), (2, 5, 2, 5, 2, 2), (6, 2, 2, 4, 6, 4),
               (5, 4, 2, (1, 3), (2, 3), 2), (4, 5, 2, (2, 1, 2), (1, 1, 2), 2)]


def protocol_test(cases=SMALL_CASES, seeds=(1, 2)):
    """End-to-end exhaustive test of the scheme of proof.md §1 with the counted circuits.

    For each case and two pseudo-random databases: builds DS_j with build_preprocess (and checks it against the
    direct definition ds_direct); for EVERY index i < n0 and EVERY coin string z in {0,1}^(l1 + l2 + l3)
    (bit-sliced over z) evaluates build_query (with its reference divider), checks q2 and d, evaluates
    build_answer on both queries with the read nodes' outputs fetched from DS_j at their addresses, evaluates
    build_reconstruct, and asserts the output is x_i.  Asserts the gate counts GA_formula, GP_formula, GR_formula,
    Q, and the layout size S_formula.  Returns the number of executions checked."""
    checked = 0
    for l1, l2, l3, gA, gB, w in cases:
        n0 = l1 * l2 * l3
        L = l1 + l2 + l3
        cq, i_w, z_w, q2_w, d_l = build_query(l1, l2, l3)
        assert cq.size(query_outputs(q2_w, d_l)) == Q(l1, l2, l3)
        ca, s_w, rd, a_out = build_answer(l1, l2, l3, gA, gB, w)
        assert ca.size(a_out) == GA_formula(l1, l2, l3, gA, gB), ("GA", l1, l2, l3, gA, gB, w)
        plan = read_plan(l1, l2, l3, gA, gB, w)
        assert len(plan) == R_formula(l1, l2, l3, gA, gB, w)
        cp, x_w, ds_w = build_preprocess(l1, l2, l3, gA, gB, w)
        assert len(ds_w) == S_formula(l1, l2, l3, gA, gB), ("S", l1, l2, l3)
        assert cp.size([u for u in ds_w if u >= 0]) == GP_formula(l1, l2, l3, gA, gB), ("GP", l1, l2, l3)
        d_flat = [lit for row in d_l for lit in row]
        cr, rd_w, rA_w, rB_w, r_out = build_reconstruct(l1, l2, l3, [ng for _, ng in d_flat])
        assert cr.size([r_out]) == GR_formula(l1, l2, l3), ("GR", l1, l2, l3)
        nz = 1 << L
        mask = (1 << nz) - 1
        z_cols = _columns_for_values(L, list(range(nz)))
        flat_z = [w_ for row in z_w for w_ in row]
        q2_flat = [u for row in q2_w for u in row]
        for seed in seeds:
            x = _random_db(n0, seed + 7 * l1 + 13 * len(chunks(l2, gA)))
            ds = cp.evaluate(x, ds_w)
            assert ds == ds_direct(l1, l2, l3, gA, gB, w, x), ("DS", l1, l2, l3, seed)
            cols = _answer_columns(plan, rd, s_w, ds, w, list(range(nz)), L, l1, l2)
            cols.update({ZERO: 0, ONE: mask})
            ans1 = _eval_nodes(ca.nodes, cols, mask)
            A_cols = [ans1[u] for u in a_out]
            for i in range(n0):
                i1, rem = divmod(i, l2 * l3)
                i2, i3 = divmod(rem, l3)
                e = (1 << i1) | (1 << (l1 + i2)) | (1 << (l1 + l2 + i3))
                base = {ZERO: 0, ONE: mask}
                for p, w_ in enumerate(i_w):
                    base[w_] = mask if (i >> p) & 1 else 0
                for p, w_ in enumerate(flat_z):
                    base[w_] = z_cols[p]
                val = _eval_nodes(cq.nodes, base, mask)
                for p in range(L):
                    want = z_cols[p] ^ (mask if (e >> p) & 1 else 0)
                    assert val[q2_flat[p]] == want, ("q2", l1, l2, l3, i, p)
                    du, dn = d_flat[p]
                    dv = val[du] if du >= 0 else (0 if du == ZERO else mask)
                    assert ((~dv & mask) if dn else dv) == (mask if (e >> p) & 1 else 0), ("d", i, p)
                cols = _answer_columns(plan, rd, s_w, ds, w, [zz ^ e for zz in range(nz)], L, l1, l2)
                cols.update({ZERO: 0, ONE: mask})
                ans2 = _eval_nodes(ca.nodes, cols, mask)
                rb = {ZERO: 0, ONE: mask}
                for p in range(L):
                    du, dn = d_flat[p]
                    rb[rd_w[p]] = val[du] if du >= 0 else (0 if du == ZERO else mask)
                    rb[rA_w[p]] = A_cols[p]
                    rb[rB_w[p]] = ans2[a_out[p]]
                rv = _eval_nodes(cr.nodes, rb, mask)
                assert rv[r_out] == (mask if x[i] else 0), ("protocol", l1, l2, l3, gA, gB, w, seed, i)
                checked += nz
    return checked


SCAN_CASES = [(2, 2, 2, 1, 1, 2), (3, 2, 2, 2, 1, 2), (3, 3, 4, 2, 2, 4), (5, 3, 2, 2, 3, 2), (2, 5, 2, 5, 2, 2),
              (4, 3, 2, (2, 1), (1, 3), 2)]


def _scan_databases(n0):
    full = (1 << n0) - 1
    dbs = [0, full] + [1 << p for p in range(n0)] + [full ^ (1 << p) for p in range(n0)]
    h = 0xC2B2AE3D27D4EB4F ^ n0
    for _ in range(4):
        db = 0
        for p in range(n0):
            h = _lcg(h)
            db |= ((h >> 37) & 1) << p
        dbs.append(db)
    return dbs


def removable_scan_small(cases=SCAN_CASES):
    """Rules §5 kind 3 at the small cases: exhaustive single-gate {0, 1, a, ~a, b, ~b} scans of
      - build_query over every index and every coin string (the reference divider exempt), outputs q2 and d;
      - build_preprocess over the databases of _scan_databases (all-zero, all-one, unit vectors, complemented
        unit vectors, four pseudo-random), outputs DS_j;
      - build_answer over every query string and, for each, DS_j of every database of _scan_databases, with the
        read outputs fetched at the query's addresses;
      - build_reconstruct over every execution (every i, every z) on the same databases.
    Returns a list of (case, circuit, gate) found removable (expected empty)."""
    found = []
    for l1, l2, l3, gA, gB, w in cases:
        case = (l1, l2, l3, gA, gB, w)
        n0 = l1 * l2 * l3
        L = l1 + l2 + l3
        cq, i_w, z_w, q2_w, d_l = build_query(l1, l2, l3)
        flat_z = [w_ for row in z_w for w_ in row]
        vals = [(i, zz) for i in range(n0) for zz in range(1 << L)]
        mask = (1 << len(vals)) - 1
        base = {ZERO: 0, ONE: mask}
        for w_, col in zip(i_w, _columns_for_values(len(i_w), [i for i, _ in vals])):
            base[w_] = col
        for w_, col in zip(flat_z, _columns_for_values(L, [zz for _, zz in vals])):
            base[w_] = col
        for g in _removable_scan(cq.nodes, query_outputs(q2_w, d_l), base, mask, exempt=_divider_nodes(l1, l2, l3)):
            found.append((case, "query", g))
        dbs = _scan_databases(n0)
        cp, x_w, ds_w = build_preprocess(l1, l2, l3, gA, gB, w)
        mask = (1 << len(dbs)) - 1
        base = {ZERO: 0, ONE: mask}
        for w_, col in zip(x_w, _columns_for_values(n0, dbs)):
            base[w_] = col
        for g in _removable_scan(cp.nodes, [u for u in ds_w if u >= 0], base, mask):
            found.append((case, "preprocess", g))
        ca, s_w, rd, a_out = build_answer(l1, l2, l3, gA, gB, w)
        plan = read_plan(l1, l2, l3, gA, gB, w)
        dss = [cp.evaluate(_bits(db, n0), ds_w) for db in dbs]
        qs = list(range(1 << L))
        cols = {ZERO: 0, ONE: (1 << (len(qs) * len(dbs))) - 1}
        per_db = [_answer_columns(plan, rd, s_w, ds, w, qs, L, l1, l2) for ds in dss]
        for u in per_db[0]:
            cols[u] = sum(pc[u] << (k_ * len(qs)) for k_, pc in enumerate(per_db))
        amask = cols[ONE]
        for g in _removable_scan(ca.nodes, a_out, cols, amask):
            found.append((case, "answer", g))
        av = _eval_nodes(ca.nodes, cols, amask)
        ans = {}
        for k_ in range(len(dbs)):
            for q in qs:
                j = k_ * len(qs) + q
                ans[(k_, q)] = sum(((av[u] >> j) & 1) << p for p, u in enumerate(a_out))
        d_flat = [lit for row in d_l for lit in row]
        cr, rd_w, rA_w, rB_w, r_out = build_reconstruct(l1, l2, l3, [ng for _, ng in d_flat])
        rows = []
        for k_ in range(len(dbs)):
            for i in range(n0):
                i1, rem = divmod(i, l2 * l3)
                i2, i3 = divmod(rem, l3)
                e = (1 << i1) | (1 << (l1 + i2)) | (1 << (l1 + l2 + i3))
                dstate = 0
                for p, (du, dn) in enumerate(d_flat):
                    if ((e >> p) & 1) ^ dn:
                        dstate |= 1 << p
                for zz in qs:
                    rows.append((dstate, ans[(k_, zz)], ans[(k_, zz ^ e)]))
        mask = (1 << len(rows)) - 1
        base = {ZERO: 0, ONE: mask}
        for wires, idx in ((rd_w, 0), (rA_w, 1), (rB_w, 2)):
            for w_, col in zip(wires, _columns_for_values(L, [r_[idx] for r_ in rows])):
                base[w_] = col
        for g in _removable_scan(cr.nodes, [r_out], base, mask):
            found.append((case, "reconstruct", g))
    return found


MID_CASE = (8, 8, 4096, 2, 3)


def mid_case_test(case=MID_CASE, samples=6):
    """At the real block size w = 32768: builds the preprocessing and answer circuits of a mid-size instance
    (entries of exactly one block), asserts the gate counts GP_formula and GA_formula and the layout size, and runs
    the protocol (real read addresses) at `samples` deterministic (index, coins) pairs on a pseudo-random database.
    Returns the number of executions checked."""
    l1, l2, l3, gA, gB = case
    w = W
    n0 = l1 * l2 * l3
    L = l1 + l2 + l3
    cp, x_w, ds_w = build_preprocess(l1, l2, l3, gA, gB, w)
    assert len(ds_w) == S_formula(l1, l2, l3, gA, gB)
    assert cp.size([u for u in ds_w if u >= 0]) == GP_formula(l1, l2, l3, gA, gB), "GP mid"
    x = _random_db(n0, 99)
    ds = cp.evaluate(x, ds_w)
    del cp, ds_w
    ca, s_w, rd, a_out = build_answer(l1, l2, l3, gA, gB, w)
    assert ca.size(a_out) == GA_formula(l1, l2, l3, gA, gB), "GA mid"
    plan = read_plan(l1, l2, l3, gA, gB, w)
    assert len(plan) == R_formula(l1, l2, l3, gA, gB, w)
    flat_s = [u for row in s_w for u in row]
    h = 0x51ED27 ^ n0
    checked = 0
    for k_ in range(samples):
        h = _lcg(h)
        i = [0, n0 - 1][k_] if k_ < 2 else h % n0
        h = _lcg(h)
        zz = 0
        for t in range(0, L, 60):
            h = _lcg(h)
            zz |= (h >> 4) << t
        zz &= (1 << L) - 1
        i1, rem = divmod(i, l2 * l3)
        i2, i3 = divmod(rem, l3)
        e = (1 << i1) | (1 << (l1 + i2)) | (1 << (l1 + l2 + i3))
        out = 0
        for q in (zz, zz ^ e):
            sv = (_bits(q, l1), _bits(q >> l1, l2), _bits(q >> (l1 + l2), l3))
            inputs = [q >> p & 1 for p in range(L)]
            for node in plan:
                addr = read_address(node, sv)
                assert 0 <= addr < len(ds) // w
                inputs += ds[addr * w:(addr + 1) * w]
            ans = ca.evaluate(inputs, a_out)
            out ^= ans[i1] ^ ans[l1 + i2] ^ ans[l1 + l2 + i3]
        assert out == x[i], ("mid protocol", i)
        checked += 1
    return checked


def listed_query_test(params=None, samples=4096):
    """At every listed point: (1) each repaired decoder, rebuilt standalone, is checked exhaustively on its valid
    values [0, l) (literal t = [v == t]) and scanned for single-gate removable gates over [0, l) (none expected);
    (2) the full build_query circuit (with its reference divider) is evaluated on `samples` deterministic indices
    (including 0, n0 - 1 and the boundaries of every part) with pseudo-random coins, checking q2 and d.
    Returns the number of output-wire checks."""
    params = sorted(set(p[:3] for p in PARAMS)) if params is None else params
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
    n_mid = mid_case_test()
    n_listed = listed_query_test()
    return {"protocol_executions": n_exec, "removable_found": 0, "mid_case_executions": n_mid,
            "listed_query_checks": n_listed}


# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    req = _json.loads(raw) if raw else {"mode": "size", "k": 11}
    mode = req.get("mode")
    if mode == "small_case_test":
        out = {"mode": "small_case_test", "passed": True}
        out.update(small_case_test())
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req.get("k", 11))
        out = []
        for p in native_points():
            s1, s2 = p["servers"][0], p["servers"][1]
            pr = p["params"]
            out.append({
                "id": "cubetab_%d_%d_%d_A%s_B%s" % (pr["l1"], pr["l2"], pr["l3"], widths_label(pr["gA"]),
                                                    widths_label(pr["gB"])),
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p",
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": []}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
