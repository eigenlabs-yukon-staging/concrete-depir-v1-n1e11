"""Cost script: split full download at the storage floor, with a 2n + O(sqrt n) selector (rules.md rev 6.4).

Standard library only, exact integers, deterministic.  Evaluates exactly the expressions of proof.md section 0,
lists the native point, and builds the reconstruction circuit gate by gate for the tests.

Database of n0 >= 2 bits, block width l with 1 <= l, 2^l <= n0, n0 mod 2^l != 1.  Server 1 stores x[0:h1], h1 = ceil(n0/2); server 2 stores x[h1:n0].  Queries are empty;
each server reads every block it stores and sends all of its bits.  The client selects x_i from the concatenation:
the index is split as i = a 2^l + b (wiring), the low l bits are decoded to the one-hot vector e_b by a full binary
split decoder, each block a gives y_a = XOR_b (e_b AND x[a 2^l + b]) (an AND then XOR chain), and y_a is selected
by the challenge's reference multiplexer tree M(H, 1), H = ceil(n0 / 2^l).
    server 1: S = U = Ca = h1,      R = B = ceil(h1 / w),        GA = GP = Cq = 0
    server 2: S = U = Ca = n0 - h1, R = B = ceil((n0 - h1) / w), GA = GP = Cq = 0
    client:   GQ = 0,  GR = Dec(l) + (2 n0 - H) + 3 (H - 1)
              with Dec(0) = Dec(1) = 0, Dec(k) = 2^k + Dec(floor(k/2)) + Dec(ceil(k/2)), and l = best_l(n0).
    errors: perfect correctness, perfect privacy.
"""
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



# ----------------------------------------------------------------------------- reference multiplexer tree M
# build_mux_tree below is copied verbatim from the challenge's checkers/reference_circuits.py (rules section 5, M).
def build_mux_tree(c, strings, t):
    """Reference construction for M: select strings[t] using index wires t (LSB first)."""
    items = list(strings)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            nxt.append([c.MUX(t[level], u, v) for u, v in zip(items[a], items[a + 1])])
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


# ----------------------------------------------------------------------------- the scheme
def dec_count(k):
    """Gates of the full binary split decoder on k bits (2^k outputs)."""
    if k <= 1:
        return 0
    return (1 << k) + dec_count(k // 2) + dec_count(k - k // 2)


def GR_formula(n0, l):
    H = -(-n0 // (1 << l))
    return dec_count(l) + (2 * n0 - H) + 3 * (H - 1)


def valid_l(n0):
    """Admissible block widths: 1 <= l, 2^l <= n0 (every decoder output is then used by block 0), and the last
    block does not hold exactly one bit (n0 mod 2^l != 1): otherwise its AND would be removable (it is selected
    only for i = n0 - 1, where the decoder literal is 1)."""
    return [l for l in range(1, n0.bit_length()) if (1 << l) <= n0 and n0 % (1 << l) != 1]


def best_l(n0):
    return min(valid_l(n0), key=lambda l: (GR_formula(n0, l), l))


def build_reconstruct(n0, l):
    """Inputs: index i (iw(n0) wires, the client's state), server 1's answer (h1 wires), server 2's (n0 - h1).
    Output: bit i of the concatenation, for every i < n0."""
    c = Circuit()
    h1 = (n0 + 1) // 2
    H = -(-n0 // (1 << l))
    i_w = [c.input() for _ in range(index_width(n0))]
    a1 = [c.input() for _ in range(h1)]
    a2 = [c.input() for _ in range(n0 - h1)]
    x = a1 + a2
    d = _decoder_raw(c, i_w[:l], 1 << l)                     # signed literals, d[b] = [i mod 2^l == b]
    ys = []
    for a in range(H):
        acc = None
        for b in range(min(1 << l, n0 - (a << l))):
            lit, neg = d[b]
            m = c.gate(_and_table(neg, 0), lit, x[(a << l) + b])
            acc = m if acc is None else c.XOR(acc, m)
        ys.append(acc)
    hi = (i_w[l:] + [ZERO] * index_width(H))[:index_width(H)]
    n_before_mux = len(c.nodes)
    out = build_mux_tree(c, [[y] for y in ys], hi)[0]
    mux_nodes = set(range(n_before_mux, len(c.nodes)))
    return c, i_w, a1, a2, out, mux_nodes


def point(n0):
    if n0 < 2:
        raise ValueError("needs n0 >= 2")
    h1 = (n0 + 1) // 2
    h2 = n0 - h1
    s1 = dict(S=h1, R=-(-h1 // W), B=-(-h1 // W), U=h1, GA=0, GP=0, Cq=0, Ca=h1)
    s2 = dict(S=h2, R=-(-h2 // W), B=-(-h2 // W), U=h2, GA=0, GP=0, Cq=0, Ca=h2)
    return dict(family="split-full-download", params=dict(n0=n0, l=best_l(n0)), n0=n0, servers=[s1, s2],
                GQ=0, GR=GR_formula(n0, best_l(n0)), kc="perfect", kp="perfect")


PARAMS = [10 ** 11]


def native_points():
    return [point(n0) for n0 in PARAMS]


# ----------------------------------------------------------------------------- tests
def _columns(execs, f):
    rev = execs[::-1]
    return int("".join("1" if f(e) else "0" for e in rev), 2)


def protocol_and_scan_test(max_n0=16):
    """For every n0 in [2, max_n0] and every admissible l: builds the reconstruction circuit, asserts it has
    exactly GR_formula(n0, l) gates feeding the output, runs the whole protocol on EVERY database x in {0,1}^n0 and
    EVERY index i < n0 (server 1 answers x[0:h1], server 2 answers x[h1:n0]; bit-sliced) asserting the output is
    x_i, and scans every gate outside the reference multiplexer tree for single-gate replaceability by
    {0, 1, a, ~a, b, ~b} (rules section 5, kind 3) over all those executions.  Returns (cases, executions)."""
    cases = executions = 0
    for n0 in range(2, max_n0 + 1):
        execs = [(x, i) for x in range(1 << n0) for i in range(n0)]
        mask = (1 << len(execs)) - 1
        want = _columns(execs, lambda e: (e[0] >> e[1]) & 1)
        for l in valid_l(n0):
            c, i_w, a1, a2, out, mux_nodes = build_reconstruct(n0, l)
            assert c.size([out]) == GR_formula(n0, l), ("GR", n0, l)
            base = {ZERO: 0, ONE: mask}
            for p, w_ in enumerate(i_w):
                base[w_] = _columns(execs, lambda e, p=p: (e[1] >> p) & 1)
            for p, w_ in enumerate(a1 + a2):
                base[w_] = _columns(execs, lambda e, p=p: (e[0] >> p) & 1)
            val = dict(base)
            for k, nd in enumerate(c.nodes):
                if nd[0] == "g":
                    val[k] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
                elif nd[0] == "not":
                    val[k] = ~val[nd[1]] & mask
            assert val[out] == want, ("protocol", n0, l)
            live = _live(c, out)
            for g in sorted(live):
                nd = c.nodes[g]
                if nd[0] != "g" or g in mux_nodes:
                    continue
                va, vb = val[nd[2]], val[nd[3]]
                for cv in (0, mask, va, ~va & mask, vb, ~vb & mask):
                    v2 = dict(val)
                    v2[g] = cv
                    for k in range(g + 1, len(c.nodes)):
                        ndk = c.nodes[k]
                        if ndk[0] == "g":
                            v2[k] = _slice(ndk[1], v2[ndk[2]], v2[ndk[3]], mask)
                        elif ndk[0] == "not":
                            v2[k] = ~v2[ndk[1]] & mask
                    assert v2[out] != want, ("removable gate", n0, l, g)
            cases += 1
            executions += len(execs)
    return cases, executions


def _live(c, out):
    seen, stack = set(), [out]
    while stack:
        v = stack.pop()
        if v < 0 or v in seen:
            continue
        seen.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            stack += [nd[2], nd[3]]
        elif nd[0] == "not":
            stack.append(nd[1])
    return seen


def size_formula_test():
    """Builds the reconstruction circuit at larger sizes (best l and its neighbours) and asserts the gate count
    equals GR_formula; checks the output on pseudo-random databases at sampled indices."""
    checked = 0
    for n0 in (100, 1000, 4099, 65536, 100003, 300007):
        for l in sorted({best_l(n0), max(1, best_l(n0) - 1), best_l(n0) + 1} & set(valid_l(n0))):
            c, i_w, a1, a2, out, _ = build_reconstruct(n0, l)
            assert c.size([out]) == GR_formula(n0, l), ("GR", n0, l)
            h = 0x9E3779B97F4A7C15 ^ n0
            xs = []
            for _ in range(n0):
                h = (h * 6364136223846793005 + 1442695040888963407) % (1 << 64)
                xs.append(h >> 63)
            for i in list(range(0, n0, max(1, n0 // 61))) + [n0 - 1]:
                vals = [(i >> p) & 1 for p in range(len(i_w))] + xs          # c.inputs order: i, then a1 + a2
                assert c.evaluate(vals, [out])[0] == xs[i], ("value", n0, l, i)
                checked += 1
    return checked


def small_case_test():
    cases, execs = protocol_and_scan_test()
    return {"mode": "small_case_test", "passed": True, "exhaustive_cases": cases, "executions": execs,
            "removable_found": 0, "size_checks": size_formula_test()}


# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    req = _json.loads(raw) if raw else {"mode": "size", "k": 11}
    mode = req.get("mode")
    if mode == "small_case_test":
        print(_json.dumps(small_case_test()))
    elif mode == "size":
        out = []
        for p in native_points():
            s1, s2 = p["servers"]
            out.append({
                "id": "split_l%d" % p["params"]["l"], "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p",
            })
        print(_json.dumps({"mode": "size", "k": int(req.get("k", 11)), "count": len(out), "pts": out,
                           "nominations": []}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
