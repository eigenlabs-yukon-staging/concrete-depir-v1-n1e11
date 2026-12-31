# Two-server cube PIR (CGKS, `d = 3`) with exact concrete costs

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the classic two-server cube scheme of Chor,
> Goldreich, Kushilevitz and Sudan: the database is a 3-dimensional array, eight virtual XOR-servers are
> simulated by two real servers via the covering code `{000, 111}` of `{0,1}^3`, and each real server answers its
> own subcube query and the three subcubes at Hamming distance one. Every cost below is exact for the circuits
> described. `costs.py` evaluates the cost theorem (§5), lists the native point (§6), builds the client circuits gate
> by gate, and tests the whole protocol end to end at small parameters.
>
> **Headline at `n = 10^11`:** `(ℓ1, ℓ2, ℓ3) = (4000, 5000, 5000)`, `n0 = 10^11` (served as is, rules §5.1), with
> `W = 500,079,992,144`, `S = 100,000,000,000`, `C = 28,000`, `L = 71,652`, `P = 100,000,000,000`, perfect
> correctness and perfect privacy.

Notation. `w = 32768` (one block). `[ℓ] = {0, …, ℓ−1}`. For `T ⊆ [ℓ]`, `1_T ∈ {0,1}^ℓ` is its indicator vector, and
`e_t = 1_{{t}}`. All arithmetic on bits is over F₂; ⊕ is XOR. `iw(N) = max(1, bitlength(N − 1))` is the number of
wires of an index below `N` (rules §3). `D(N, m)` is the reference divider of rules §5.

## 0. The theorem

**Theorem.** Let `ℓ1, ℓ2, ℓ3 ≥ 2` be integers and `n0 = ℓ1·ℓ2·ℓ3`, and put `Λ = ℓ1 + ℓ2 + ℓ3`. There is a two-server
PIR scheme for databases of `n0` bits, with perfect correctness and perfect one-server privacy, whose circuits have,
for each server `j ∈ {1, 2}` (the two servers are identical),

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `n0` |
| `R_j` (read nodes) | `⌈n0 / w⌉` |
| `B_j` (distinct blocks read) | `⌈n0 / w⌉` |
| `U_j` (distinct stored bits used) | `n0` |
| `G_A,j` (answer gates) | `ℓ1ℓ3(2ℓ2 − 1) + ℓ1ℓ2(2ℓ3 − 1) + ℓ1(2ℓ3 − 1) + ℓ3(2ℓ1 − 1) + ℓ2(2ℓ1 − 1)` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j`, `C_a,j` (message lengths) | `Λ`, `Λ` |

and, for the client,

    G_Q = Q(ℓ1, ℓ2, ℓ3),        G_R = 3Λ − 1,

where `Q(ℓ1, ℓ2, ℓ3)` is the number of gates of the query circuit of §4.3 that feed an output, a procedure-defined
count (rules §3, §8) computed exactly by `costs.py` (`Q`, by building the circuit with `build_query`). Hence

    W = w·⌈n0/w⌉ + G_A,   S = n0,   C = 2Λ,   L = Q(ℓ1, ℓ2, ℓ3) + 3Λ − 1,   P = n0,

with error bounds `ε_c = ε_p = 0` (perfect).

## 1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `iw(n0)` binary wires. Write `i = (i1·ℓ2 + i2)·ℓ3 + i3` with
`i1 ∈ [ℓ1]`, `i2 ∈ [ℓ2]`, `i3 ∈ [ℓ3]` (mixed radix; the map is a bijection `[n0] → [ℓ1]×[ℓ2]×[ℓ3]`).

**Stored structure (both servers identical).** `DS_j = x`: bit position `p` of the structure holds `x_p`. Write
`x[a][b][c] = x_{(a·ℓ2 + b)·ℓ3 + c}`. So `S_j = n0` and block `t` holds positions `[t·w, (t+1)·w)`; positions at or
beyond `n0` in the last block are not stored and read as zeros (rules §3). Preprocessing is the identity
(no gates; `P_j = S_j = n0`).

**Query.** The client draws three uniform strings `z_k ∈ {0,1}^{ℓ_k}` (`Λ` fair coins) and sends

    q_1 = (z_1, z_2, z_3)    to server 1,
    q_2 = (z_1 ⊕ e_{i1}, z_2 ⊕ e_{i2}, z_3 ⊕ e_{i3})    to server 2.

It keeps the one-hot vectors `(e_{i1}, e_{i2}, e_{i3})` as its state.

**Answer.** Server `j` reads its query as indicator vectors `s_1 ∈ {0,1}^{ℓ1}`, `s_2 ∈ {0,1}^{ℓ2}`,
`s_3 ∈ {0,1}^{ℓ3}` of sets `T_1, T_2, T_3`, reads all `⌈n0/w⌉` blocks, and sends the three "face sums"

    P1(a) = ⊕_{b ∈ T_2, c ∈ T_3} x[a][b][c]   (a ∈ [ℓ1]),
    P2(b) = ⊕_{a ∈ T_1, c ∈ T_3} x[a][b][c]   (b ∈ [ℓ2]),
    P3(c) = ⊕_{a ∈ T_1, b ∈ T_2} x[a][b][c]   (c ∈ [ℓ3]),

`Λ` bits in the order `P1 | P2 | P3`.

**Reconstruction.** With `A = (P1, P2, P3)` from server 1 and `B = (P1', P2', P3')` from server 2, the client outputs

    P1(i1) ⊕ P2(i2) ⊕ P3(i3) ⊕ P1'(i1) ⊕ P2'(i2) ⊕ P3'(i3).

## 2. Correctness

Fix the database, the index and the coins; let `T_k = supp(z_k)` and `T'_k = T_k △ {i_k}` (the sets of server 2).
For `σ ∈ {0,1}^3` let `T_k^{σ_k}` be `T_k` if `σ_k = 0` and `T'_k` if `σ_k = 1`, and
`A_σ = ⊕_{a ∈ T_1^{σ_1}, b ∈ T_2^{σ_2}, c ∈ T_3^{σ_3}} x[a][b][c]`.

**Lemma 1.** `⊕_{σ ∈ {0,1}^3} A_σ = x[i1][i2][i3] = x_i`.

*Proof.* The coefficient of `x[a][b][c]` in the left side is
`Π_{k} ([a_k ∈ T_k] ⊕ [a_k ∈ T'_k]) = Π_k [a_k = i_k]` (writing `(a_1, a_2, a_3) = (a, b, c)`), because `T_k` and
`T_k △ {i_k}` differ exactly in `i_k`. ∎

**Lemma 2.** `A_{100} = A_{000} ⊕ P1(i1)`, `A_{010} = A_{000} ⊕ P2(i2)`, `A_{001} = A_{000} ⊕ P3(i3)`, and
`A_{011} = A_{111} ⊕ P1'(i1)`, `A_{101} = A_{111} ⊕ P2'(i2)`, `A_{110} = A_{111} ⊕ P3'(i3)`.

*Proof.* `A_{100}` sums over `T'_1 × T_2 × T_3`, and `T'_1 = T_1 △ {i1}`, so it differs from `A_{000}` exactly by the
terms with `a = i1`, whose sum is `P1(i1)` (server 1's `P1` uses `T_2, T_3`). The other five identities are the same
argument; for the last three, server 2's face sums use `T'_1, T'_2, T'_3`, and `T_k = T'_k △ {i_k}`. ∎

By Lemmas 1 and 2, `x_i = 4·A_{000} ⊕ 4·A_{111} ⊕ P1(i1) ⊕ P2(i2) ⊕ P3(i3) ⊕ P1'(i1) ⊕ P2'(i2) ⊕ P3'(i3)`, and
`4·A = 0` over F₂. This is the client's output, for every database, index and coin string: correctness is perfect.

## 3. Privacy

Server `j`'s view is its structure (the database, independent of the index), and its query; servers use no coins,
and the blocks read (all of them, at constant addresses) and the answer are functions of these. `q_1 = (z_1, z_2,
z_3)` is uniform on `{0,1}^Λ`, and for every fixed index `q_2 = q_1 ⊕ (e_{i1}, e_{i2}, e_{i3})` is uniform too. So
for every database and every two indices each server's view has exactly the same distribution: privacy is perfect.

## 4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3).
`costs.py` uses the challenge's gate builder (`Circuit`, identical to `checkers/reference_circuits.py`), which folds
constant inputs, single-argument tables, `f(x, x)` and `f(x, ¬x)`, and merges identical gates; every count is the
number of gates feeding an output.

### 4.1 Preprocessing: `G_P,j = 0`

`DS_j = x` bit for bit. Every stored bit is used: every position below `n0` is read (all blocks are read) and its
wire feeds two AND gates of §4.2, on every execution. So `U_j = n0` and no stored bit is padding.

### 4.2 Answer: `R_j = B_j = ⌈n0/w⌉`, `U_j = n0`, `G_A,j` as in §0

**Reads.** One read node per block `t ∈ [⌈n0/w⌉]`, at the constant address `t` (offset of zero wires, base `t`).
They address pairwise distinct blocks, so `B_j = R_j = ⌈n0/w⌉`. Bit `x[a][b][c]` is output wire
`p − w·⌊p/w⌋` of read node `⌊p/w⌋`, `p = (a·ℓ2 + b)·ℓ3 + c`. The read output wires at positions `≥ n0` (last block)
are not used.

**Gates.** With the query wires `s_1, s_2, s_3` (§1), the circuit (`build_answer` in `costs.py`) computes, each sum
as a left-to-right chain whose first term is an AND and every further term an AND followed by an XOR into the
running sum:

1. `Y(a, c) = ⊕_{b ∈ [ℓ2]} (s_2[b] ∧ x[a][b][c])` for all `(a, c)`: `ℓ1ℓ3(2ℓ2 − 1)` gates;
2. `Z(a, b) = ⊕_{c ∈ [ℓ3]} (s_3[c] ∧ x[a][b][c])` for all `(a, b)`: `ℓ1ℓ2(2ℓ3 − 1)` gates;
3. `P1(a) = ⊕_{c} (s_3[c] ∧ Y(a, c))`: `ℓ1(2ℓ3 − 1)` gates;
4. `P3(c) = ⊕_{a} (s_1[a] ∧ Y(a, c))`: `ℓ3(2ℓ1 − 1)` gates;
5. `P2(b) = ⊕_{a} (s_1[a] ∧ Z(a, b))`: `ℓ2(2ℓ1 − 1)` gates.

These equal the face sums of §1: `P1(a) = ⊕_c s_3[c] ⊕_b s_2[b] x[a][b][c]`, `P3(c) = ⊕_a s_1[a] ⊕_b s_2[b]
x[a][b][c]`, `P2(b) = ⊕_a s_1[a] ⊕_c s_3[c] x[a][b][c]`. The answer is the concatenation `P1 | P2 | P3` (wiring),
`C_a,j = Λ`. Summing the five lines gives `G_A,j` of §0.

**Exactness.** Every gate has two non-constant inputs (`ℓ_k ≥ 2`, so no sum has a single term that could be a bare
wire; each AND has a query wire and a data or partial-sum wire), and no two gates compute the same function of the
same inputs (each AND has a distinct pair of inputs, each XOR consumes a distinct AND output), so nothing folds or
merges, and every gate feeds an output. `protocol_test` asserts `build_answer`'s gate count equals the formula at
every small case.

**No padding (rules §5).** Kind 1: every stored bit feeds gates (above). Kind 2: every answer bit `P_k(t)` is used by
the client when `i_k = t`, and no two answer bits are equal on every execution (different face sums are different
linear forms of the database); every query bit is used. Kind 3: each AND `s ∧ v` (a query wire `s` and a data or partial-sum
wire `v`) equals neither a constant, nor `s`, nor `v`, nor a negation of either, on every execution: the query bits
are uniform and independent of the database, and `v` is a non-zero linear form of the database (a data bit, or a
masked sum that contains a data bit with a non-zero coefficient for suitable query bits), so the pair `(s, v)` takes
all four values on some executions; each XOR depends on both of its inputs. A change of a gate's value also reaches
an output: every path from a gate to an output passes only through XORs (which propagate any change) and through
ANDs whose other input is a query bit that is independent of the database and of the other query bits on the path,
so setting those query bits to 1 propagates the change to an answer bit `P_k(t)`. Kind 4: no two read nodes address the same block. Kind 5: none. As a
mechanical check, `removable_scan_small()` scans the built answer circuit at
`(ℓ1, ℓ2, ℓ3) ∈ {(2,2,2), (3,2,2), (2,3,5), (3,4,3), (5,2,3)}` over every query string and the databases
"all zero", "all one", every unit vector, every complemented unit vector and four pseudo-random ones, replacing each
gate by `{0, 1, a, ¬a, b, ¬b}`: no gate is removable.

### 4.3 Query: `G_Q = Q(ℓ1, ℓ2, ℓ3)` (procedure-defined)

`build_query(ℓ1, ℓ2, ℓ3)` takes the index (`iw(n0)` wires) and the coins `z_1, z_2, z_3`, and builds:

1. **Index split (reference dividers).** `(i1, r) = divmod_constant(i, ℓ2ℓ3)` on the `iw(n0)` index wires, and then
   `(i2, i3) = divmod_constant(r, ℓ3)` on the `iw(ℓ2ℓ3)` remainder wires (the remainder output of the first divider
   has exactly `bitlength(ℓ2ℓ3 − 1) = iw(ℓ2ℓ3)` wires); `i1` is taken on its low `iw(ℓ1)` wires. `divmod_constant` is
   the challenge's reference divider (rules §5 `D`), copied verbatim from `checkers/reference_circuits.py`. For every
   valid index `i < n0`, `i1 = ⌊i/(ℓ2ℓ3)⌋ < ℓ1`, so the truncation of `i1` is exact (dropping a wire is wiring; a gate
   feeding only dropped wires does not feed an output and is not counted). The two instances are, node for node, the
   reference circuits `D(n0, ℓ2ℓ3)` (input: the index wires) and `D(ℓ2ℓ3, ℓ3)` (input: the remainder wires): we
   checked this with the protected checker's own `verify_exempt_refs` (from `checkers/depir_point.py`, which rebuilds
   the reference DAG and matches it operand by operand) at the headline and at every small case. At the headline they
   have `726 = D(10^11, 2.5·10^7)` and `364 = D(2.5·10^7, 5000)` gates, all feeding outputs.
2. **One-hot decoders.** For each `k`, `build_decoder(i_k, ℓ_k)` outputs `ℓ_k` literals `d_k[t] = [i_k = t]`,
   `t ∈ [ℓ_k]`, correct for every `i_k < ℓ_k` (values `≥ ℓ_k` never occur). It is the recursive split decoder
   (`_decoder_raw`): on `κ = iw(ℓ)` bits, a 1-bit decoder is the pair of literals `(¬v, v)` (no gate); otherwise the
   low `⌊κ/2⌋` bits are fully decoded, the high bits are decoded to `⌈ℓ / 2^{⌊κ/2⌋}⌉` values, and output `t` is one
   AND of the literals for the high and low parts of `t` (negations absorbed into the AND's truth table). It is
   followed by **restricted-range repair** (`repair_restricted`): in increasing gate order, the first gate and the
   first replacement in the order `(0, 1, a, ¬a, b, ¬b)` that leaves every decoder output unchanged on every valid
   value `[0, ℓ)` is substituted (consumers rewired; a negated input absorbed into the consumers' truth tables), and
   passes are repeated until none applies. The repaired circuit is re-emitted through the shared gate builder. Since
   every substitution preserves every output on every valid value, the decoder computes `[i_k = t]` for every valid
   `i_k`; at the end no single gate is replaceable (rules §5 kind 3) on the valid range. At the headline the decoders
   have `4,175` (`ℓ = 4000`, no repair applies) and `5,194` (`ℓ = 5000`) gates. For `ℓ = 5000` the repair removes two
   of the raw decoder's 5,196 gates: deep in the high part (`5000 = 78·64 + 8`, `78 = 9·8 + 6`, `9 = 2·4 + 1`) there is
   a 2-bit sub-decoder whose valid values are only `0, 1, 2`, so its "value 1" AND `¬b_1 ∧ b_0` equals the input
   `b_0` and its "value 2" AND `b_1 ∧ ¬b_0` equals the input `b_1` on every valid value; both are replaced by those
   input wires.
3. **Queries and state.** `q_1 = (z_1, z_2, z_3)` (wiring); `q_2[k][t] = z_k[t] ⊕ d_k[t]` (one XOR, or XNOR when the
   literal is negated): `Λ` gates. The state is `d` (wires, with compile-time polarities).

`Q(ℓ1, ℓ2, ℓ3)` is the number of gates of this circuit that feed `q_2` or `d`. At the headline,
`Q(4000, 5000, 5000) = 726 + 364 + 4,175 + 2·5,194 + 14,000 = 29,653`.

**Pseudocode** (the code in `costs.py` is this, gate for gate):

    build_query(ℓ1, ℓ2, ℓ3):
        i  ← iw(ℓ1ℓ2ℓ3) input wires;  z_k ← ℓ_k coin wires (k = 1, 2, 3)
        (i1, r)  ← divmod_constant(i, ℓ2·ℓ3);   r ← r[0 : iw(ℓ2ℓ3)]
        (i2, i3) ← divmod_constant(r, ℓ3);      i1 ← i1[0 : iw(ℓ1)]
        for k in 1..3:
            d_k ← build_decoder(i_k, ℓ_k)                       # ℓ_k literals (wire, polarity)
            q2_k[t] ← XOR(z_k[t], d_k[t])  (XNOR if d_k[t] is negated),  t < ℓ_k
        outputs: q1 = z (wiring), q2, state d

    build_decoder(v, ℓ):                                         # v has κ = iw(ℓ) wires, valid values [0, ℓ)
        raw ← decoder_raw(v, ℓ) on a scratch circuit
        repeat: for each gate g reachable from the outputs, in increasing creation order:
                    for r in (0, 1, a, ¬a, b, ¬b) of g (a, b its inputs):
                        if every output literal is unchanged on every v ∈ [0, ℓ) when g is replaced by r:
                            rewire g's consumers and outputs to r (negation absorbed into tables); next g
                until a full pass makes no replacement
        re-emit the reachable gates through the shared builder, absorbing every negation into truth tables
        return the ℓ output literals

    decoder_raw(v, ℓ):                                           # κ = len(v), requires ℓ > 2^(κ−1)
        if κ = 1: return (¬v0, v0)[0:ℓ]                           # literals, no gate
        κl ← ⌊κ/2⌋;  Lo ← decoder_raw(v[0:κl], 2^κl);  Hi ← decoder_raw(v[κl:κ], ⌈ℓ / 2^κl⌉)
        return [ AND(Hi[t >> κl], Lo[t mod 2^κl]) for t in 0..ℓ−1 ]   # literal polarities in the AND's table

**What the circuit computes, and tests.** For every valid index `i` and coins `z`, the outputs are `q_2 = z ⊕ (e_{i1},
e_{i2}, e_{i3})` and `d = (e_{i1}, e_{i2}, e_{i3})`. `protocol_test()` checks this exhaustively (every index, every
coin string) at the small cases `(2,2,2), (3,2,2), (2,3,5), (3,4,3), (4,3,5), (5,5,4), (3,6,7), (7,3,2)`, which run
the same `build_query` code (both dividers, decoders with and without repairs, 1-bit decoders with negated literals,
XNOR outputs). `listed_query_test()` checks, at the listed point, each decoder exhaustively on `[0, ℓ_k)` (and that
it has no single-gate removable gate there), and the full query circuit on 4,096 deterministic indices (including
`0`, `n0 − 1` and all part boundaries) with pseudo-random coins.

**No padding (kind 3).** The two divider instances are, node for node, the challenge's reference circuit `D`, which
rules §5 exempts from the kind-3 scan (on the restricted input ranges `[0, n0)` and `[0, ℓ2ℓ3)` some of their gates
are single-gate removable, which is why the exemption is needed; the protected checker's `exempt_refs` mechanism
verifies exactly such embedded instances). The decoders are repaired to a fixpoint (above). Each output XOR depends on both inputs (coins are
uniform). `removable_scan_small()` scans the whole built query circuit (dividers exempt) at the scan cases over every
index and every coin string: no gate is removable.

### 4.4 Reconstruction: `G_R = 3Λ − 1`

Inputs: the state `d` (`Λ` wires, polarities known), `A` and `B` (`Λ` wires each). For every position `t` (over the
three parts), `y_t = A_t ⊕ B_t` (`Λ` XORs) and `m_t = d_t ∧ y_t` (`Λ` ANDs, a negated literal absorbed in the table);
the output is the XOR chain of the `m_t` (`Λ − 1` XORs). Since `d` is one-hot in each part, this is
`⊕_k (A_k(i_k) ⊕ B_k(i_k))`, the output of §1. All gates have distinct non-constant inputs: `G_R = 3Λ − 1` exactly
(`protocol_test` asserts it). Every gate is needed (the scan below), e.g. `m_t` is `0` when `t ≠ i_k` and `y_t`
otherwise, and `y_t` takes value 1 on some executions with `t ≠ i_k`.
`removable_scan_small()` scans the built reconstruction circuit over every execution (every index, every coin
string) on six databases: none removable.

### 4.5 End-to-end test

`protocol_test()` runs the whole protocol (query circuit, both answer circuits on the actual database, reconstruction
circuit) for every index and every coin string at the 8 small cases above on two pseudo-random databases each, and
asserts that the output is `x_i` (20,766,720 executions), and that the gate counts equal `GA_formula`, `GR_formula`
and `Q`.

## 5. The cost theorem

Collecting §4, each server has `S_j = n0`, `R_j = B_j = ⌈n0/w⌉`, `U_j = n0`, `G_A,j` as in §0, `G_P,j = 0`,
`C_q,j = C_a,j = Λ`; the client has `G_Q = Q(ℓ1, ℓ2, ℓ3)` and `G_R = 3Λ − 1`; both errors are zero. The servers are
identical, so each maximum in the scored costs is that server's value:

    W = w·⌈n0/w⌉ + G_A,   S = n0,   C = 2Λ,   L = Q(ℓ1, ℓ2, ℓ3) + 3Λ − 1,   P = n0.

These are exact values for the circuits described. `costs.py` evaluates exactly these expressions (`point`).

## 6. Native point

`costs.py` declares one instance, `(ℓ1, ℓ2, ℓ3) = (4000, 5000, 5000)`, with `n0 = 10^11` exactly. At the grid size
`n = 10^11` it is served as is (rules §5.1, `n0 ≥ n`):

| Quantity | Value |
|---|---:|
| `S_j` | 100,000,000,000 |
| `R_j = B_j` | 3,051,758 |
| `U_j` | 100,000,000,000 |
| `G_A,j` | 400,079,986,000 |
| `G_P,j` | 0 |
| `C_q,j = C_a,j` | 14,000 |
| `G_Q` | 29,653 |
| `G_R` | 41,999 |

so `W = 32,768·3,051,758 + 400,079,986,000 = 500,079,992,144`, `S = 10^11`, `C = 28,000`, `L = 71,652`,
`P = 10^11`. The factorisation `10^11 = 4000·5000·5000` minimises `ℓ1 + ℓ2 + ℓ3` (hence `C`) among the parameter
choices with `n0 = n` exactly (so `S = n`); choices with `n0` slightly above `n` can have a slightly smaller sum
(e.g. `Λ = 13,925`), at `S > n`.
No direct sums are nominated.

## 7. Relation to published work

- **Source.** B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information Retrieval*, J. ACM 45(6), 1998
  (FOCS 1995): the `2^d`-server XOR cube scheme and its two-server simulation by a covering code; for `d = 3` with
  the code `{000, 111}` of radius 1 this is their `O(n^{1/3})` two-server scheme. Here each real server sends only
  the three face-sum vectors (`Λ` bits), since the sums `A_{000}` and `A_{111}` cancel (Lemma 2).
- **What is new here.** The explicit circuits (two face-sum passes for the server, reference dividers and repaired
  one-hot decoders for the client) and their exact gate counts under rules revision 6.4, and the parameter choice
  `(4000, 5000, 5000)` for `n = 10^11`.
- **Trade-off.** The point trades server work (`W ≈ 5n`: one read of every block and two passes of masked sums over
  the database) for very small communication (`C = 28,000` bits) and client work (`L = 71,652` gates), with
  `S = P = n`. By contrast, finite-difference schemes (Henzinger–Ragavan) with sublinear `W` need `S` of hundreds of
  times `n` and communicate whole 4 KiB blocks.
