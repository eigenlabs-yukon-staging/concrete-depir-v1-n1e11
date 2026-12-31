"""Cost script: finite differences with 4 KiB records and a paired (cheaper) client reconstruction (rules.md rev 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the expressions of the cost theorem in
proof.md (§5) and lists the native points of the submission. G_Q is a procedure-defined count (rules §3, §8): the
gates of the query circuit that build_query constructs. small_case_test() evaluates that same circuit on every input
at small parameters against a direct computation of what proof.md §4.3 says it computes.

Parameters: m (number of variables), D (odd degree, 3 <= D <= m/2), k = w = 32768 copies.
    r = (D - 1) / 2,  V(m, r) = sum_{s <= r} C(m, s)
    n0 = w C(m, D)
    per server (both identical):
      S = w 2^m,  R = B = V(m, r),  U = w V(m, r),  GA = m,  GP = w Z(m, D),  Cq = m,  Ca = w V(m, r)
    client:
      GQ = Q(m, D)                                       (index unranking plus m XORs, §4.3; counted by build_query)
      GR = sum_{s=2..r} C(m, s) + w (3 V(m, r) - 2) + 3 (w - 1)   (paired reconstruction, §4.4; the circuit is
                                                                   built by build_reconstruct and tested end to end
                                                                   by protocol_test)
    errors: perfect correctness, perfect privacy.
"""
from itertools import combinations
from math import comb

W = 32768

def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Gates of the subset zeta transform from the degree-D layer (§4.1)."""
    return sum(comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
               for p in range(m) for t in range(1, min(D, m - p) + 1))


# ----------------------------------------------------------------------------- query circuit, counted exactly
# Gate-level builder (identical to the challenge's reference builder): any function of at most two input bits
# costs 1; wires, fan-out and constants are free; constants are folded and identical gates merged.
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


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]          # least significant first


def from_bits(bits):
    return sum(b << p for p, b in enumerate(bits))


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



IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    """Exact maximum of (x & ~clear_mask) over all integers x in [a, b]."""
    if clear_mask == 0:
        return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best:
                    best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
    """True iff for every s in [const, cap_t) with carry c_{j-1} == 0, shifting y = s - const by +2^j
    preserves every downstream comparison [y_k >= C(p - k, t - k)] = 1 and every y_k mod 2^j until
    bit j is dropped (rem_w <= j or state t = 0 is reached)."""
    low = const & ((1 << j) - 1)
    if low == 0:
        return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t:
        return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j):
        return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j):
            return False
        if tt == 1:
            return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j:
            return True
        lo -= c_next
        hi -= c_next
        pp -= 1
        tt -= 1
    return False


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
    """Uniform structural circuit for unrank_subset at every (m, D) (no size-capped pruning).

    Maintains physical state flags T ONLY for t in {1..D} (no dead tau_0 gate) together with a sound
    per-true-state interval over-approximation `bus_iv[t*]` (t* in {0..D}) and exact pending Rule-4b
    shift set `pending_shifts[t*]` (with at most one active shift per path: Rule 3 is gated on
    `not pending_shifts.get(t)`, while Rule 4b at `(p, t, j)` is eligible iff every pending shift
    `j1 in pending_shifts[t]` satisfies either `j1 >= rem_w and j < j1` or `j1 == j and carries[j][1] == 1`),
    satisfying the whole-range simulation invariant (I1)-(I3) of proof.md §4.3.
    """
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv:
            return []
        iv = sorted(iv)
        out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]:
                    out[-1][1] = b
            else:
                out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod:
                return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb:
                out.append((ra, rb))
            else:
                out.append((ra, mod - 1))
                out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []
        step = 1 << width
        for a, b in iv:
            k, ke = a >> width, b >> width
            if ke - k > BLOCK_CAP:
                _hit("block_hull_collapse")
                out.append((k << width, ((ke + 1) << width) - 1))
                continue
            while k <= ke:
                off = k << width
                out.extend(fn(off, max(a - off, 0), min(b - off, step - 1)))
                k += 1
        return merge_iv_c(out)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 0b1100:
            return (wa, 0)
        if table == 0b0011:
            return (wa, 1)
        if table == 0b1010:
            return (wb, 0)
        if table == 0b0101:
            return (wb, 1)
        if allow_neg_out and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    T = {D: ONE_L}
    bus_iv = {D: [(0, comb(m, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    r5b_fired = False
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m

    for p in range(m - 1, -1, -1):
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = ({t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
                  if w_s > 0 else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T})

        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s))

        incs, inc_unguarded, new_s_terms = {}, {}, []
        for t, Tt in T.items():
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                inc_unguarded[t] = False
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge:
                _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1:
                        carry = s[w_t - 1]
                    continue
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j
                        _hit("rule3_cap_prefix_skip")
                        continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)

            can_omit = True
            mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t:
                    continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)):
                        continue
                else:
                    if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const:
                        continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
                        _hit("rule5_t1_dom")
                        continue
                can_omit = False
                break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc
            inc_unguarded[t] = can_omit
            if t == 1:
                _hit("rule1_skip_t1")
            else:
                _hit("rule2_trim_rem_w")
                new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))
        if not incs:
            continue
        inc_list = list(incs.values())
        inc_any = ZERO_L
        for idx_i, inc in enumerate(inc_list):
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
        member_lits[p] = inc_any

        r4_fold, r4b_applied = set(), {}
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip")
                    continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2)
                    rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
                    kb_j = carries[j][1]
                    _hit(f"rule4b_{'1step' if (t - 1 == 1 or rw1 <= j) else 'multistep'}_kb{kb_j}")
                    if j == rem_w - 1:
                        s_min = (const & ~((1 << j) - 1)) + (1 << j)
                        r4b_applied[t] = (j, s_min - const)

        newT, new_bus_iv, new_msb, new_pend = {}, {}, {}, {}
        if 0 in bus_iv or 1 in incs:
            iv0 = list(bus_iv.get(0, []))
            if 1 in incs and 1 in bus_iv:
                w_1 = max(1, (comb(p + 1, 1) - 1).bit_length()) if comb(p + 1, 1) > 1 else 0
                iv0.extend(split_blocks_c(
                    bus_iv[1], w_1,
                    lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else [],
                ))
            if iv0:
                new_bus_iv[0] = merge_iv_c(iv0)
                new_pend[0] = frozenset()

        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            stay = T.get(t, ZERO_L)
            is_final_m0 = (p == 1 and t == 1)
            inc_above = incs.get(t + 1, ZERO_L)
            skip_or_above = False
            if t in incs:
                if t == 1 and 0 not in bus_iv and p <= 4:
                    stay = (incs[1][0], 1 - incs[1][1])
                    r5b_fired = True
                    _hit("rule5b_stay1")
                    if not inc_unguarded.get(1, False):
                        skip_or_above = True
                        _hit("rule5b_skip_or_above")
                else:
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = lgate(0b0100, stay, incs[t],
                                 allow_neg_out=not (is_final_m0 and (inc_above == ZERO_L or skip_or_above)))
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(
                        bus_iv[t], w_s_t,
                        lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else [],
                    ))
                has_true_above = ((t + 1) in bus_iv and (t + 1) in incs)
                if has_true_above:
                    const_ab, cap_ab, rem_ab = comb(p, t + 1), comb(p + 1, t + 1), comb(p, t)
                    rem_w_ab = max(1, (rem_ab - 1).bit_length()) if rem_ab > 1 else 0
                    w_ab = max(1, (cap_ab - 1).bit_length()) if cap_ab > 1 else 0
                    shifts_in = {j for tt, j in r4_fold if tt == t + 1 and j < rem_w_ab}
                    shifts_in |= {j for j in pending_shifts.get(t + 1, ()) if j < rem_w_ab}
                    pend_t |= shifts_in
                    hi_cap = ((1 << w_ab) - 1) if pending_shifts.get(t + 1) else (cap_ab - 1)
                    step_r = 1 << rem_w_ab

                    def _shift_blk(off_r, rlo, rhi, cab=const_ab, sr=step_r, sh=shifts_in):
                        ylo, yhi = (rlo - cab) & (sr - 1), (rhi - cab) & (sr - 1)
                        if (rhi - rlo) >= sr or ylo > yhi:
                            return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)),
                                          off_r + min(sr - 1, yhi + (1 << sj))))
                        return res_r

                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi:
                            return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]

                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list)
                new_pend[t] = frozenset(pend_t)
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
        if not T or p == 0:
            continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0:
                        ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]

def build_query(m, D):
    """The query circuit of proof.md §4.3: inputs the rank s (b = ceil(log2 C(m, D)) wires, least significant first)
    and the mask z (m wires); outputs v = 1_S (m wires) and q2 = z XOR v (m wires).
    Returns (circuit, s wires, z wires, v outputs, q2 outputs)."""
    c = Circuit()
    width = max(1, (comb(m, D) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z = [c.input() for _ in range(m)]
    v = build_unrank(c, s, m, D)
    q2 = [
        c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
        for zj, vj in zip(z, v)
    ]
    return c, s, z, v, q2


_Q = {}


def Q(m, D):
    """GQ: the number of gates of build_query(m, D) that feed an output (§4.3)."""
    if (m, D) not in _Q:
        c, _, _, v, q2 = build_query(m, D)
        _Q[(m, D)] = c.size(q2 + v)
    return _Q[(m, D)]


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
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


def colex_subsets(m, D):
    """All D-subsets of {0..m-1} in colex order, enumerated directly (not by the circuit's greedy rule)."""
    return sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))


# Exhaustive small cases (every rank s in [0, C(m, D)) AND every mask z in {0, 1}^m is evaluated):
# covers 100% of construction lines/branches of build_unrank used across all 31 listed points, including
# multi-step Rule 4b ((14, 7)) and interval/block hull collapses ((15, 3)).
SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (10, 5), (11, 3), (11, 5), (14, 7), (15, 3)]

# Supplementary high-degree / launch-scale functional checks (not claimed for §8.5 branch coverage).
REGIME_CASES = [(16, 5), (18, 9), (20, 7), (23, 5), (27, 11), (40, 17), (46, 13), (65, 29), (74, 25)]


def _rep_bits(val, width, times):
    """Tile a `width`-bit integer `val` `times` times by binary doubling."""
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


def check_unrank_invariant(m, D):
    """Mechanically verify the whole-range simulation invariant (I1)-(I3) of proof.md §4.3
    on EVERY valid rank s in [0, C(m, D)) and EVERY step p = m - 1 .. 0 of build_unrank(m, D)."""
    cap = comb(m, D)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

    cur_t = [D] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            # (I1) State flags: exact one-hot for all t >= 2, and for t = 1 unless Rule 5b fired (m, D in {(6,3),(7,3)})
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", m, D, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1, ("I1-r5b-1", m, D, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", m, D, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", m, D, rk, p, ts, rs)
            # (I3) Physical bus value lies in sound true-state interval set bus_iv[ts]
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), (
                "I3", m, D, rk, p, ts, rs, s_bus, iv_snap.get(ts)
            )
            # (I2) Low w_{ts} bits equal exact residual rs or Rule-4b shifted rs + 2^j (with shift j in pend_snap[ts])
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", m, D, rk, p, ts, rs, s_lo)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", m, D, rk, p, ts, j_sh, pend_snap.get(ts))
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", m, D, rk, p, ts, rs, s_lo)
                if ts in msb_snap and msb_snap[ts] == (w_ts - 1, comb(p, ts)):
                    assert ((s_lo >> (w_ts - 1)) & 1) == (1 if rs >= comb(p, ts) else 0), ("I2-msb", m, D, rk, p, ts)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    """Return a deterministic per-branch coverage report over the exhaustive `cases` alone vs `target_params`
    (defaulting to `PARAMS`): for each branch in `build_unrank`, records which exhaustive cases fire it,
    total firings in `cases`, and total firings in `target_params`. Asserts 0 uncovered branches."""
    if target_params is None:
        target_params = PARAMS
    per_branch_exh = {}
    per_branch_cases = {}
    for m, D in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append(((m, D), cnt))
    per_branch_par = {}
    for m, D in target_params:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    missing = sorted(set(per_branch_par) - set(per_branch_exh))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    rows = []
    for name in sorted(set(per_branch_exh) | set(per_branch_par)):
        rows.append({
            "branch": name,
            "exhaustive_firings": per_branch_exh.get(name, 0),
            "params_firings": per_branch_par.get(name, 0),
            "exhaustive_cases": per_branch_cases.get(name, []),
        })
    return rows


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    """Exhaustively verify every (m, D) in `cases`:
      1. Mechanically checks the simulation invariant (I1)-(I3) of proof.md §4.3 on every rank s < C(m, D)
         and every step p = m - 1 .. 0 (covering (6, 3, 3) within the exhaustive sweep).
      2. Builds the exact counted query circuit `build_query(m, D)` and evaluates it exhaustively on EVERY
         valid input — every rank s < C(m, D) and every mask z in {0, 1}^m — via chunked bit-slicing,
         comparing v and q2 against 1_S and z XOR 1_S for the s-th D-subset S in colex order (enumerated
         directly by sorting and checked against s = sum_t C(c_t, t)).
      3. When `cases` is the default `SMALL_CASES`, verifies `branch_coverage_report()` (0 rule-level
         tags in `PARAMS` missed by the exhaustive cases alone).

    The 10 default `SMALL_CASES` exhaustively cover 100% of rule-level tags, source lines, and Python
    bytecode instructions in `build_unrank`/`build_query` used across all listed points (no branch
    coverage is claimed from `REGIME_CASES`).
    When `cases` is the default `SMALL_CASES` (or `regime_cases` is supplied explicitly), also runs
    supplementary functional checks on `REGIME_CASES` (205 to 239 deduplicated deterministic (s, z)
    inputs per case, 143,832 output-wire checks total).
    Returns the total number of (input, output wire) pairs checked; raises AssertionError on any mismatch."""
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for r in cov_rows:
                first_cases = ", ".join(f"{p}:{n}" for p, n in r["exhaustive_cases"][:4])
                print(f"  {r['branch']:24s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d} cases=[{first_cases}]")
    checked = 0
    for m, D in cases:
        check_unrank_invariant(m, D)
        subsets = colex_subsets(m, D)
        for s_value, S in enumerate(subsets):
            assert sum(comb(ct, t) for t, ct in enumerate(S, start=1)) == s_value
        c, s, z, v, q2 = build_query(m, D)
        assert c.size(q2 + v) == Q(m, D)
        block = 1 << m
        ones_blk = (1 << block) - 1
        z_cols = [int("".join("1" if (zv >> p) & 1 else "0" for zv in range(block - 1, -1, -1)), 2) for p in range(m)]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(len(subsets), (1 << 18) // block))
        for off in range(0, len(subsets), chunk):
            end = min(len(subsets), off + chunk)
            cnt = end - off
            columns = []
            for bi in range(len(s)):
                col = 0
                for sv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((sv >> bi) & 1) else 0)
                columns.append(col)
            for p in range(m):
                columns.append(_rep_bits(z_cols[p], block, cnt))
            outs, _ = evaluate_sliced(c, columns, v + q2)
            for p in range(m):
                want_v, want_q2 = 0, 0
                for sv in range(end - 1, off - 1, -1):
                    in_s = (p in subsets[sv])
                    want_v = (want_v << block) | (ones_blk if in_s else 0)
                    want_q2 = (want_q2 << block) | (z_flip[p] if in_s else z_cols[p])
                assert outs[p] == want_v, ("v", m, D, p, off)
                assert outs[m + p] == want_q2, ("q2", m, D, p, off)
                checked += 2 * cnt * block

    if regime_cases is None:
        regime_cases = REGIME_CASES if cases is SMALL_CASES else ()
    for m, D in regime_cases:
        cap = comb(m, D)
        c, s_w, z_w, v_w, q2_w = build_query(m, D)
        assert c.size(q2_w + v_w) == Q(m, D)
        s_vals = list(range(min(32, cap))) + list(range(max(0, cap - 32), cap))
        for p_i in range(m - 1, -1, -1):
            for t_i in (1, D):
                if t_i <= p_i + 1 and D - t_i <= m - 1 - p_i:
                    pref = sum(comb(p_i + 1 + idx, t_i + idx + 1) for idx in range(D - t_i))
                    cv = comb(p_i, t_i)
                    for sv in (cv - 1, cv):
                        if 0 <= sv < comb(p_i + 1, t_i):
                            s_vals.append(pref + sv)
        h = 0x9E3779B97F4A7C15 ^ (m << 16) ^ D
        while len(s_vals) < 256:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            s_vals.append(h % cap)
        s_vals = sorted(set(s_vals))[:256]
        z_vals = []
        for _ in range(len(s_vals)):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_vals.append((h ^ (h >> 17)) & ((1 << m) - 1))
        cols = [int("".join("1" if (sv >> bi) & 1 else "0" for sv in reversed(s_vals)), 2) for bi in range(len(s_w))]
        cols += [int("".join("1" if (zv >> p_i) & 1 else "0" for zv in reversed(z_vals)), 2) for p_i in range(m)]
        outs, _ = evaluate_sliced(c, cols, v_w + q2_w)
        for idx_k, (sv, zv) in enumerate(zip(s_vals, z_vals)):
            S = [p_i for p_i in range(m) if (outs[p_i] >> idx_k) & 1]
            assert len(S) == D, ("weight", m, D, sv, S)
            assert sum(comb(ct, t_i) for t_i, ct in enumerate(S, start=1)) == sv, ("rank", m, D, sv, S)
            got_v = sum(1 << p_i for p_i in S)
            got_q2 = sum(((outs[m + p_i] >> idx_k) & 1) << p_i for p_i in range(m))
            assert got_q2 == (zv ^ got_v), ("q2", m, D, sv, zv)
            checked += 2 * m
    return checked

# ----------------------------------------------------------------------------- reconstruction circuit (§4.4)
def ball_sets(m, r):
    """The sets E of [m] with |E| <= r, in the public order of proof.md §1: by size, then lexicographically."""
    out = []
    for s in range(r + 1):
        out.extend(combinations(range(m), s))
    return out


def GR_formula(m, D, w=W):
    """Closed form of proof.md §4.4: sum_{s=2..r} C(m, s) + w (3 V(m, r) - 2) + 3 (w - 1)."""
    r = (D - 1) // 2
    return sum(comb(m, s) for s in range(2, r + 1)) + w * (3 * V(m, r) - 2) + 3 * (w - 1)


def build_reconstruct(m, D, w=W):
    """The paired reconstruction circuit of proof.md §4.4.

    Inputs (in this order): the client state v = 1_S (m wires) and c (log2 w wires, least significant first), then
    server 1's answer A (V(m, r) blocks of w wires, blocks in ball order, bit t of a block = copy t), then server 2's
    answer B in the same format.  Output: one wire, bit c of XOR_{E in ball} pi_E (A_E XOR B_E), pi_E = [E subset S].
    Returns (circuit, v wires, c wires, A, B, output)."""
    assert w >= 2 and w & (w - 1) == 0
    r = (D - 1) // 2
    lw = w.bit_length() - 1
    c = Circuit()
    v = [c.input() for _ in range(m)]
    cw = [c.input() for _ in range(lw)]
    ball = ball_sets(m, r)
    A = [[c.input() for _ in range(w)] for _ in ball]
    B = [[c.input() for _ in range(w)] for _ in ball]
    pi = {}
    for E in ball:                                   # predicates: one AND for every |E| >= 2
        if len(E) == 0:
            pi[E] = ONE
        elif len(E) == 1:
            pi[E] = v[E[0]]
        else:
            pi[E] = c.AND(pi[E[:-1]], v[E[-1]])
    acc = None
    for idx, E in enumerate(ball):
        y = [c.XOR(a, b) for a, b in zip(A[idx], B[idx])]        # pair the two servers' blocks for E: w XORs
        if not E:
            acc = y                                               # pi_empty = 1: no mask
        else:
            acc = [c.XOR(acc[t], c.AND(pi[E], y[t])) for t in range(w)]   # mask and accumulate: 2w gates
    items = [[u] for u in acc]                       # select bit c: the reference mux tree M(w, 1) = 3 (w - 1)
    level = 0
    while len(items) > 1:
        items = [[c.MUX(cw[level], items[a][0], items[a + 1][0])] for a in range(0, len(items), 2)]
        level += 1
    return c, v, cw, A, B, items[0][0]


_LOW = {}


def _low_mask(p, m):
    """The 2^m-bit integer with bit y set iff bit p of y is 0."""
    if (p, m) not in _LOW:
        sh = 1 << p
        unit = (1 << sh) - 1                     # pattern of period 2 sh: sh ones, then sh zeros
        period = 2 * sh
        _LOW[(p, m)] = _rep_bits(unit, period, (1 << m) // period)
    return _LOW[(p, m)]


def _translate(table, e_mask, m):
    """table is a 2^m-bit integer (bit y = value at y); return the table of y -> value at y XOR e_mask."""
    for p in range(m):
        if (e_mask >> p) & 1:
            sh = 1 << p
            low = _low_mask(p, m)
            table = ((table & low) << sh) | ((table >> sh) & low)
    return table


def protocol_test(cases=None, verbose=False):
    """End-to-end test of the scheme of proof.md §1 with the counted circuits, at small (m, D, w).

    For each case and two pseudo-random databases of n0 = w C(m, D) bits: builds the stored table f_t(y) for all y
    (directly from the definition f_t(y) = XOR_{T subset y, |T| = D} a^t_T), and for EVERY index i < n0 (or a
    deterministic sample of indices for the largest case) and EVERY coin string z in {0,1}^m, forms both queries
    q1 = z and q2 = z XOR 1_S, both servers' answers (the blocks at q_j XOR 1_E for E in the ball, in order), and
    evaluates build_reconstruct on them (bit-sliced over z), asserting that the output equals x_i.  Also asserts
    that the built reconstruction circuit has exactly GR_formula(m, D, w) gates feeding its output.  (The query
    circuit build_query is tested exhaustively by small_case_test; here the client state v = 1_S is formed from the
    directly enumerated colex subset.)"""
    if cases is None:
        cases = [(6, 3, 4, None), (7, 3, 8, None), (8, 3, 4, None), (9, 3, 2, None), (10, 5, 4, None),
                 (11, 5, 2, None), (14, 7, 2, 256)]
    checked = 0
    for m, D, w, sample in cases:
        r = (D - 1) // 2
        ball = ball_sets(m, r)
        c, v_w, c_w, A_w, B_w, out = build_reconstruct(m, D, w)
        assert c.size([out]) == GR_formula(m, D, w), ("GR", m, D, w, c.size([out]), GR_formula(m, D, w))
        subsets = colex_subsets(m, D)
        n0 = w * len(subsets)
        full = (1 << (1 << m)) - 1
        z_cols = [0] * m                                       # bit z of z_cols[p] = z_p
        for zv in range(1 << m):
            for p in range(m):
                if (zv >> p) & 1:
                    z_cols[p] |= 1 << zv
        for seed in (1, 2):
            h = (0xD1B54A32D192ED03 * (seed + 7 * m + 131 * D + 17 * w)) & ((1 << 64) - 1)
            x = []
            for _ in range(n0):
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                x.append((h >> 33) & 1)
            # stored tables: tab[t] has bit y = f_t(y)
            tab = [0] * w
            for y in range(1 << m):
                ys = [p for p in range(m) if (y >> p) & 1]
                if len(ys) < D:
                    continue
                for T in combinations(ys, D):
                    rank = sum(comb(ct, t + 1) for t, ct in enumerate(T))
                    for t in range(w):
                        if x[w * rank + t]:
                            tab[t] ^= 1 << y
            idx_list = range(n0) if sample is None else sorted({(k * 2654435761 + seed) % n0 for k in range(sample)})
            for i in idx_list:
                cpy, rank = i % w, i // w
                S = subsets[rank]
                smask = sum(1 << p for p in S)
                cols = {}
                for p in range(m):
                    cols[v_w[p]] = full if p in S else 0
                for j in range(len(c_w)):
                    cols[c_w[j]] = full if (cpy >> j) & 1 else 0
                for e_idx, E in enumerate(ball):
                    emask = sum(1 << p for p in E)
                    for t in range(w):
                        cols[A_w[e_idx][t]] = _translate(tab[t], emask, m)            # f_t(z XOR 1_E)
                        cols[B_w[e_idx][t]] = _translate(tab[t], emask ^ smask, m)    # f_t(z XOR 1_S XOR 1_E)
                outs, _ = evaluate_sliced(c, [cols[u] for u in c.inputs] + [full], [out])
                got = outs[0] & full
                assert got == (full if x[i] else 0), ("protocol", m, D, w, seed, i)
                checked += 1 << m
    if verbose:
        print("protocol_test executions checked:", checked)
    return checked


def _protocol_columns(m, D, w, seeds, c, v_w, c_w, A_w, B_w):
    """Bit-sliced input columns of build_reconstruct over ALL executions (every index, every z, each database seed),
    concatenated; returns (columns in c.inputs order, expected output column, width)."""
    r = (D - 1) // 2
    ball = ball_sets(m, r)
    subsets = colex_subsets(m, D)
    n0 = w * len(subsets)
    blk = 1 << m
    full = (1 << blk) - 1
    cols = {u: [] for u in c.inputs}
    want = []
    for seed in seeds:
        h = (0xD1B54A32D192ED03 * (seed + 7 * m + 131 * D + 17 * w)) & ((1 << 64) - 1)
        x = []
        for _ in range(n0):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            x.append((h >> 33) & 1)
        tab = [0] * w
        for y in range(blk):
            ys = [p for p in range(m) if (y >> p) & 1]
            for T in combinations(ys, D):
                rank = sum(comb(ct, t + 1) for t, ct in enumerate(T))
                for t in range(w):
                    if x[w * rank + t]:
                        tab[t] ^= 1 << y
        for i in range(n0):
            cpy, rank = i % w, i // w
            S = subsets[rank]
            smask = sum(1 << p for p in S)
            for p in range(m):
                cols[v_w[p]].append(full if p in S else 0)
            for j in range(len(c_w)):
                cols[c_w[j]].append(full if (cpy >> j) & 1 else 0)
            for e_idx, E in enumerate(ball):
                emask = sum(1 << p for p in E)
                for t in range(w):
                    cols[A_w[e_idx][t]].append(_translate(tab[t], emask, m))
                    cols[B_w[e_idx][t]].append(_translate(tab[t], emask ^ smask, m))
            want.append(full if x[i] else 0)

    def cat(chunks):
        out = 0
        for ch in reversed(chunks):
            out = (out << blk) | ch
        return out
    width = blk * len(want)
    return [cat(cols[u]) for u in c.inputs], cat(want), width


def reconstruct_removable_scan(cases=((6, 3, 4, (1, 2, 3)), (7, 3, 2, (1, 2, 3)), (8, 3, 8, (1, 2, 3)),
                                      (10, 5, 2, (1,)))):
    """Exhaustive single-gate replacement scan of build_reconstruct (rules §5 kind 3, the {0, 1, a, ~a, b, ~b}
    standard): for every gate feeding the output and every replacement of its output by a constant, one of its two
    inputs, or a negation of one of them, re-evaluates the circuit on ALL executions (every index, every coin string
    z, the given pseudo-random databases) and records the gate if the output never changes.  Also asserts the
    unmodified circuit outputs x_i on every execution.  Returns the list of removable (case, gate, replacement)
    (expected empty) and the number of gates scanned."""
    found, scanned = [], 0
    for m, D, w, seeds in cases:
        c, v_w, c_w, A_w, B_w, out = build_reconstruct(m, D, w)
        columns, want, width = _protocol_columns(m, D, w, seeds, c, v_w, c_w, A_w, B_w)
        mask = (1 << width) - 1
        base = {ZERO: 0, ONE: mask}
        for wire, col in zip(c.inputs, columns):
            base[wire] = col
        reach, stack = set(), [out]
        while stack:
            u = stack.pop()
            if u < 0 or u in reach:
                continue
            reach.add(u)
            nd = c.nodes[u]
            if nd[0] == "g":
                stack += [nd[2], nd[3]]
            elif nd[0] == "not":
                stack.append(nd[1])

        ref = dict(base)                                   # unmodified values of every node
        for i, nd in enumerate(c.nodes):
            if nd[0] == "g":
                ref[i] = _slice(nd[1], ref[nd[2]], ref[nd[3]], mask)
            elif nd[0] == "not":
                ref[i] = ~ref[nd[1]] & mask

        def run(override_node, override_val):
            """Output with node override_node's value replaced; nodes before it keep their values (topological)."""
            val = dict(ref)
            val[override_node] = override_val(val)
            for i in range(override_node + 1, len(c.nodes)):
                nd = c.nodes[i]
                if nd[0] == "g":
                    val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
                elif nd[0] == "not":
                    val[i] = ~val[nd[1]] & mask
            return val[out]
        assert ref[out] == want, ("reconstruct", m, D, w)
        gates = [u for u in sorted(reach) if c.nodes[u][0] in ("g", "not")]
        for g in gates:
            nd = c.nodes[g]
            ins = [nd[2], nd[3]] if nd[0] == "g" else [nd[1]]
            reps = [("0", lambda val: 0), ("1", lambda val: mask)]   # the {0, 1, a, ~a, b, ~b} replacements
            for a in ins:
                reps.append(("in%d" % a, lambda val, a=a: val[a]))
                reps.append(("not_in%d" % a, lambda val, a=a: ~val[a] & mask))
            for name, fn in reps:
                if run(g, fn) == want:
                    found.append(((m, D, w), g, name))
            scanned += 1
    return found, scanned


# ----------------------------------------------------------------------------- the cost theorem (§5)
def point(m, D, w=W):
    if D % 2 == 0 or D < 3 or 2 * D > m:
        raise ValueError("needs odd D with 3 <= D <= m/2")
    r = (D - 1) // 2
    v = V(m, r)
    server = dict(S=w * 2 ** m, R=v, B=v, U=w * v, GA=m, GP=w * Z(m, D), Cq=m, Ca=w * v)
    GR = GR_formula(m, D, w)
    return dict(family="finite-differences", variant="fd-table-4KiB", params=dict(m=m, D=D, k=w),
                source_stated=True, n0=w * comb(m, D), servers=[dict(server), dict(server)],
                GQ=Q(m, D), GR=GR, kc="perfect", kp="perfect")


# The native points this submission declares: for each grid size n = 10^9..10^24, the instance whose padded or
# copied form has the fewest server work W within S <= 16 n, and the one with the fewest W within the storage cap
# (31 distinct instances).
PARAMS = [(16, 5), (20, 7), (23, 5), (23, 9), (27, 11), (29, 5), (29, 7), (32, 13), (33, 9), (35, 15), (36, 9),
          (36, 15), (40, 17), (41, 11), (41, 17), (43, 13), (45, 19), (46, 13), (51, 15), (52, 23), (53, 17),
          (53, 23), (56, 17), (56, 25), (60, 19), (61, 27), (64, 21), (65, 29), (66, 21), (70, 23), (74, 25)]


# Eight further instances (proof.md §6): the parts of the nominated direct sums at n = 10^11, and (6, 3), whose
# copies serve 10^11 at S = 3.2 n.
PARAMS_SUMS = [(27, 5), (31, 7), (22, 7), (24, 9), (26, 9), (7, 3), (11, 5), (6, 3)]
PARAMS = PARAMS + [pd for pd in PARAMS_SUMS if pd not in PARAMS]

# Nominated direct sums (rules §5.3), (n, X, a, Y, b) with a n_X + b n_Y >= n:
#   10^11: 6 copies of (27, 5) + 1 copy of (31, 7)   -- the headline: fewest W found within the cap 10^14 (S = 967.6 n)
#   10^11: 3 copies of (22, 7) + 2 copies of (24, 9)  -- fewest W found within S <= 16 n             (S = 15.1 n)
#   10^11: 48663 copies of (7, 3) + 2919 of (11, 5)   -- fewest W found within S <= 4 n              (S = 3.99998 n)
NOMINATIONS = [
    dict(n=10 ** 11, X="m27D5", a=6, Y="m31D7", b=1),
    dict(n=10 ** 11, X="m22D7", a=3, Y="m24D9", b=2),
    dict(n=10 ** 11, X="m7D3", a=48663, Y="m11D5", b=2919),
]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(m, D, w) for m, D in PARAMS]


def nominations(k=None):
    return [dict(nm) for nm in NOMINATIONS if k is None or nm["n"] == 10 ** k]
# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            Wv = W * s["R"] + s["GA"]
            print(p["params"], "n0=%.3g" % p["n0"], "W=%.4g" % Wv, "S=%.4g" % s["S"],
                  "C=%.4g" % (s["Cq"] + s["Ca"]), "L=%.4g" % (p["GQ"] + p["GR"]),
                  "P=%.4g" % (s["S"] + s["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "protocol_test":
        checked = protocol_test()
        found, scanned = reconstruct_removable_scan()
        assert not found, ("removable gates in build_reconstruct", found[:8])
        print(_json.dumps({"mode": "protocol_test", "passed": True, "checked": checked,
                           "reconstruct_gates_scanned": scanned, "reconstruct_removable": len(found),
                           "GR_29_7": GR_formula(29, 7)}))
    elif mode == "small_case_test":
        checked = small_case_test()
        checked_protocol = protocol_test()
        out = {"mode": "small_case_test", "passed": True, "checked": checked, "protocol_checked": checked_protocol}
        bcr = globals().get("branch_coverage_report")
        if callable(bcr):
            rows = bcr()
            out["branches_covered"] = all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0)
            out["branch_coverage"] = rows
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"m{p['params']['m']}D{p['params']['D']}",
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        noms = [{"n": str(nm["n"]), "X": nm["X"], "a": str(nm["a"]), "Y": nm["Y"], "b": str(nm["b"])}
                for nm in nominations(k)]
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": noms}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
