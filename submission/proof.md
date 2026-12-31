# Two-server cube PIR with precomputed subset-sum tables (exact concrete costs)

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the two-server cube scheme of Chor,
> Goldreich, Kushilevitz and Sudan (`d = 3`, covering code `{000, 111}`): each server answers with three face sums of
> the database cube. The servers do not store the database as is. Instead they store **subset-sum tables** (the
> "four Russians" idea). For every chunk of `g` consecutive values of one cube coordinate, the table lists the XOR
> over every one of the `2^g` subsets of the chunk. A server reads the entries selected by its query bits, using the
> query bits directly as read addresses. This replaces each pass of `2` gates per database bit by about `2/g` per
> database bit (one read bit and one XOR per bit of each entry). Communication and client are those of the cube
> scheme. Every cost below is exact for the circuits described. `costs.py` evaluates the cost theorem (§5), lists the
> native points (§6), builds every circuit gate by gate (preprocessing, answer with its read nodes, query,
> reconstruction), and tests the whole protocol end to end.
>
> **Headline at `n = 10^11`:** `(ℓ1, ℓ2, ℓ3) = (4776, 5112, 4096)`, with chunks of widths 12 and 13, served by padding
> (`n0 = 100,003,479,552 ≥ n`). Costs: `W = 32,006,195,552`, `S = 99,986,435,997,696`, `C = 27,968`, `L = 70,844`,
> `P = 199,756,901,744,640`, perfect correctness and perfect privacy.

Notation:
- `w = 32768` (one block). `[ℓ] = {0, …, ℓ−1}`. For `T ⊆ [ℓ]`, `1_T ∈ {0,1}^ℓ` is its indicator vector, and
  `e_t = 1_{{t}}`.
- All arithmetic on bits is over F₂; ⊕ is XOR.
- `iw(N) = max(1, bitlength(N − 1))` is the number of wires of an index below `N` (rules §3). `D(N, m)` is the
  reference divider of rules §5.

## 0. The theorem

**Parameters.**
- Integers `ℓ1, ℓ2 ≥ 2` and `ℓ3 = 2^t ≥ 2`, with `w | ℓ1ℓ3` and `w | ℓ2ℓ3`.
- `n0 = ℓ1ℓ2ℓ3`, `Λ = ℓ1 + ℓ2 + ℓ3`, and entry sizes `E_A = ℓ1ℓ3`, `E_B = ℓ2ℓ3` (whole numbers of blocks).
- A partition of `[ℓ2]` into `k_A` chunks of consecutive values (pass A), and a partition of `[ℓ1]` into `k_B`
  chunks (pass B). Each partition is given either by a single width `g` (chunks of `g`, the last one shorter if `g`
  does not divide the length) or by an explicit list of positive widths summing to the length (`chunks` in
  `costs.py`). A chunk's width is written `g`.

**Theorem.** There is a two-server PIR scheme for databases of `n0` bits with perfect correctness and perfect
one-server privacy. The two servers are identical. For each server `j`:

| Quantity | Value |
|---|---|
| `S_j` | `E_A·Σ_{A chunks} 2^{g} + E_B·Σ_{B chunks} 2^{g}` |
| `R_j = B_j` | `(k_A·E_A + k_B·E_B) / w` |
| `U_j` | `w·R_j` |
| `G_A,j` | `(k_A − 1)·E_A + (k_B − 1)·E_B + ℓ1(2ℓ3 − 1) + ℓ3(2ℓ1 − 1) + ℓ2(2ℓ3 − 1)` |
| `G_P,j` | `E_A·Σ_{A chunks} (2^{g} − g − 1) + E_B·Σ_{B chunks} (2^{g} − g − 1)` |
| `C_q,j`, `C_a,j` | `Λ`, `Λ` |

For the client:

    G_Q = Q(ℓ1, ℓ2, ℓ3),        G_R = 3Λ − 1.

`Q(ℓ1, ℓ2, ℓ3)` is the number of gates of the query circuit of §4.3 that feed an output. It is a procedure-defined
count (rules §3, §8), computed exactly by `costs.py` (`Q`, which builds the circuit with `build_query`). The error
bounds are `ε_c = ε_p = 0`.

## 1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `iw(n0)` binary wires. Write `i = (i1·ℓ2 + i2)·ℓ3 + i3` with
`i1 ∈ [ℓ1]`, `i2 ∈ [ℓ2]`, `i3 ∈ [ℓ3]`, and `x[a][b][c] = x_{(a·ℓ2 + b)·ℓ3 + c}`.

**Stored structure.** Both servers store the same `DS`.
- *Pass A tables.* For each chunk `K = [s, s + g)` of `[ℓ2]` and each `μ ∈ {0,1}^g`, the entry is
  `T^A_K[μ] ∈ {0,1}^{E_A}` with bit `a·ℓ3 + c` equal to `⊕_{u < g, μ_u = 1} x[a][s + u][c]`.
- *Pass B tables.* For each chunk `K = [s, s + g)` of `[ℓ1]` and each `μ`, the entry is `T^B_K[μ] ∈ {0,1}^{E_B}`
  with bit `b·ℓ3 + c` equal to `⊕_{u < g, μ_u = 1} x[s + u][b][c]`.
- *Layout* (`layout` in `costs.py`). The tables are stored one after the other, all pass A chunks in order and then
  all pass B chunks. The table of a chunk of width `g` starting at block `base` occupies `2^g·E/w` blocks. Block
  `base + r·2^g + μ` holds bits `[r·w, (r + 1)·w)` of entry `μ`, for `r ∈ [E/w]` and `μ ∈ [2^g]`, writing `μ` as the
  integer `Σ_u μ_u 2^u`. Every block is full (`w | E`), so there are no gaps, and `S_j` is as in §0.
- The entry `μ = 0` is the zero vector. It is stored, because a query whose chunk bits are all zero reads it (§4.2).
  Skipping it would need address arithmetic, which costs gates. Its stored bits are used in the sense of rules §5
  kind 1 (§4.2).

**Query.** The client draws three uniform strings `z_k ∈ {0,1}^{ℓ_k}` (`Λ` fair coins). It sends
`q_1 = (z_1, z_2, z_3)` to server 1 and `q_2 = (z_1 ⊕ e_{i1}, z_2 ⊕ e_{i2}, z_3 ⊕ e_{i3})` to server 2, and keeps
`(e_{i1}, e_{i2}, e_{i3})` as its state.

**Answer.** Server `j` reads its query as `s_1 ∈ {0,1}^{ℓ1}`, `s_2 ∈ {0,1}^{ℓ2}` and `s_3 ∈ {0,1}^{ℓ3}`, the
indicator vectors of `T_1, T_2, T_3`, and computes:
- `Y = ⊕_{A chunks K} T^A_K[s_2|_K]`, so `Y(a, c) = ⊕_{b ∈ T_2} x[a][b][c]`;
- `Z = ⊕_{B chunks K} T^B_K[s_1|_K]`, so `Z(b, c) = ⊕_{a ∈ T_1} x[a][b][c]`;
- `P1(a) = ⊕_{c ∈ T_3} Y(a, c)`, `P2(b) = ⊕_{c ∈ T_3} Z(b, c)` and `P3(c) = ⊕_{a ∈ T_1} Y(a, c)`.

Here `s|_K` denotes the `g` query bits of chunk `K`. It sends `P1 | P2 | P3` (`Λ` bits).

**Reconstruction.** With `(P1, P2, P3)` from server 1 and `(P1', P2', P3')` from server 2, the client outputs
`P1(i1) ⊕ P2(i2) ⊕ P3(i3) ⊕ P1'(i1) ⊕ P2'(i2) ⊕ P3'(i3)`.

## 2. Correctness

**Tables.** For every query, `Y(a, c) = ⊕_K ⊕_{u: s_2[s_K + u] = 1} x[a][s_K + u][c] = ⊕_{b ∈ T_2} x[a][b][c]`,
because the chunks partition `[ℓ2]`. In the same way, `Z(b, c) = ⊕_{a ∈ T_1} x[a][b][c]`.

**Face sums.** Hence the answer is the cube scheme's triple of face sums:
- `P1(a) = ⊕_{b ∈ T_2, c ∈ T_3} x[a][b][c]`;
- `P2(b) = ⊕_{a ∈ T_1, c ∈ T_3} x[a][b][c]`;
- `P3(c) = ⊕_{a ∈ T_1, b ∈ T_2} x[a][b][c]`.

**Output.** Let `T_k = supp(z_k)`, `T'_k = T_k △ {i_k}`, and `A_σ = ⊕ x[a][b][c]` over
`T_1^{σ_1} × T_2^{σ_2} × T_3^{σ_3}` (with `T^0 = T` and `T^1 = T'`).
- **Lemma 1.** `⊕_σ A_σ = x_i`. The coefficient of `x[a_1][a_2][a_3]` is
  `Π_k([a_k ∈ T_k] ⊕ [a_k ∈ T'_k]) = Π_k [a_k = i_k]`.
- **Lemma 2.** The three neighbours of `A_{000}` and of `A_{111}` differ from them by single face sums:
  - `A_{100} = A_{000} ⊕ P1(i1)`, `A_{010} = A_{000} ⊕ P2(i2)`, `A_{001} = A_{000} ⊕ P3(i3)`;
  - `A_{011} = A_{111} ⊕ P1'(i1)`, `A_{101} = A_{111} ⊕ P2'(i2)`, `A_{110} = A_{111} ⊕ P3'(i3)`.

  Changing `T_k` to `T_k △ {i_k}` toggles exactly the terms with `a_k = i_k`.

Summing Lemma 2 over the eight `σ`, each of `A_{000}` and `A_{111}` appears four times and cancels, so by Lemma 1
`x_i = P1(i1) ⊕ P2(i2) ⊕ P3(i3) ⊕ P1'(i1) ⊕ P2'(i2) ⊕ P3'(i3)`. That is the client's output, so correctness is perfect.

## 3. Privacy

Server `j`'s view consists of its structure (a function of the database), its query, and whatever its circuit
computes from them. That includes the read addresses, which are functions of the query (§4.2). Servers use no coins.
`q_1` is uniform on `{0,1}^Λ`, and for every fixed index so is `q_2 = q_1 ⊕ (e_{i1}, e_{i2}, e_{i3})`. So each
server's view has the same distribution for every two indices, and privacy is perfect.

## 4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1). Wires, fan-out and constants are free (rules §3).
`costs.py` uses the challenge's gate builder (`Circuit`, identical to `checkers/reference_circuits.py`), which folds
constant and degenerate gates and merges identical ones. Every count is the number of gates feeding an output.

### 4.1 Preprocessing: `G_P,j` as in §0

`build_preprocess` outputs the `S_j` stored bits in layout order. For each chunk (width `g`) and each entry `μ`:
- `μ = 0`: the zero vector (constant wires, no gate);
- `μ = e_u`: the database bits of coordinate `s + u` themselves (wires, no gate);
- `|μ| ≥ 2`: `T[μ] = T[μ − low(μ)] ⊕ T[low(μ)]` bit by bit, where `low(μ)` is the lowest set bit. That is one XOR per
  entry bit.

Per chunk this gives `(2^g − g − 1)·E` gates.
- Every such XOR has two distinct non-constant inputs: `T[μ − low(μ)]` and `T[low(μ)]` are XORs over disjoint
  non-empty sets of database bits.
- No two XORs have the same input pair, so nothing folds or merges.
- Every XOR feeds a stored bit.

Summing over chunks gives `G_P,j`, and `P_j = S_j + G_P,j`. `protocol_test` asserts the count, and that the produced
`DS` equals the definition of §1 computed independently (`ds_direct`), at every small case. `mid_case_test` asserts
the count at the real block size.

### 4.2 Answer: `R_j`, `B_j`, `U_j`, `G_A,j` as in §0

**Read nodes.** For pass A chunk `K = [s, s + g)` with table base `base_K`, and each `r ∈ [E_A/w]`, there is one read
node. Its address is offset `s_2[s], …, s_2[s + g − 1]` (the `g` query wires, least significant first, a `g`-bit
unsigned number `μ`) plus the constant base `base_K + r·2^g`.
- It reads block `base_K + r·2^g + μ`, which is bits `[r·w, (r + 1)·w)` of `T^A_K[μ]` (§1).
- The address lies in `[base_K + r·2^g, base_K + (r + 1)·2^g)`, inside the table, hence inside `[0, ⌈S_j/w⌉)`.
- The offset is a vector of query wires holding an unsigned number, with only the constant base added (rules §3). No
  gate computes it.

Pass B is the same, with `s_1` and the `E_B/w` blocks of each `T^B_K`. So `R_j = (k_A E_A + k_B E_B)/w`. The address
ranges of different read nodes are disjoint, so on every execution the read nodes address pairwise distinct blocks:
`B_j = R_j`, and there are no duplicate reads (kind 4).

**Gates** (`build_answer`):
1. `Y = ` XOR, bit by bit, of the `k_A` entries read in pass A: `(k_A − 1)·E_A` XORs. Likewise
   `Z = ` XOR of the `k_B` pass B entries: `(k_B − 1)·E_B` XORs.
2. `P1(a) = ⊕_c (s_3[c] ∧ Y(a, c))`: `ℓ1(2ℓ3 − 1)` gates.
3. `P2(b) = ⊕_c (s_3[c] ∧ Z(b, c))`: `ℓ2(2ℓ3 − 1)` gates.
4. `P3(c) = ⊕_a (s_1[a] ∧ Y(a, c))`: `ℓ3(2ℓ1 − 1)` gates.

Each masked sum is an AND-then-XOR chain. Every gate has two distinct non-constant inputs (read wires, query wires,
or earlier gates), and no two gates share an input pair, so nothing folds or merges and `G_A,j` is exact. Every read
output wire feeds a gate (an XOR of step 1, or an AND of steps 2 to 4 when a pass has one chunk), so `U_j = w·R_j`.
`protocol_test` asserts `G_A,j = GA_formula` at every small case, and `mid_case_test` asserts it at `w = 32768` for
`(ℓ1, ℓ2, ℓ3) = (8, 8, 4096)` with widths 2 (pass A) and 3 (pass B).

**No padding (rules §5).**
- **Kind 1.** Every stored bit is used: entry `μ` of a chunk is read, and its bits feed gates, on every execution
  whose chunk query bits equal `μ`. This includes the zero entry: the test of rules §5 kind 1 and of `U_j` is
  whether a read wire feeds a gate, not what value it carries.
- **Kind 2.** Every query bit feeds a read address (`s_1`, `s_2`) or a gate (`s_1`, `s_3`), and every answer bit
  `P_k(t)` is used by the client when `i_k = t`. Distinct answer bits are distinct linear forms of the database.
- **Kind 3.** Each XOR of step 1 combines two entries that vary independently with the query. Each AND of steps 2 to 4
  takes a query bit and a non-zero linear form of the database. Every path to an output goes only through XORs and
  through ANDs whose other input is an independent query bit.
- **Mechanical check.** `removable_scan_small()` scans the built answer circuit at six small cases, with read
  outputs fetched from the actual `DS` at the query's addresses. It covers every query string and the databases
  "all zero", "all one", every unit vector, every complemented unit vector, and four pseudo-random ones. It also
  scans the preprocessing circuit over the same databases. No gate is single-gate removable in either.
- **Kind 4:** none (above). **Kind 5:** none.

### 4.3 Query: `G_Q = Q(ℓ1, ℓ2, ℓ3)` (procedure-defined)

`build_query(ℓ1, ℓ2, ℓ3)` takes the index (`iw(n0)` wires) and the coins `z_1, z_2, z_3`, and builds:

1. **Index split (one reference divider).** `i3` is the low `t` index wires (`ℓ3 = 2^t`), and `q = ⌊i/ℓ3⌋` is the
   other `iw(n0) − t = iw(ℓ1ℓ2)` wires (wiring). Then `(i1, i2) = divmod_constant(q, ℓ2)`.
   - `divmod_constant` is the challenge's reference divider (rules §5 `D`), copied verbatim from
     `checkers/reference_circuits.py`.
   - For every valid index, `q < ℓ1ℓ2`, `i1 < ℓ1` and `i2 < ℓ2`. `i1` is taken on its low `iw(ℓ1)` wires; dropping
     a wire is wiring.
   - The instance is node for node the reference circuit `D(ℓ1ℓ2, ℓ2)` on the wires of `q`. This was checked
     outside the package with the protected checker's own `verify_exempt_refs` (`checkers/depir_point.py`), at the
     headline and at every small case. `costs.py` does not run this check. At the headline it has
     `364 = D(24,414,912, 5112)` gates.
2. **One-hot decoders.** For each `k`, `build_decoder(i_k, ℓ_k)` outputs `ℓ_k` literals `d_k[t] = [i_k = t]`.
   - The decoder is the recursive split decoder (`_decoder_raw`). On `κ = iw(ℓ)` bits, a 1-bit decoder is the pair of
     literals `(¬v, v)` with no gate. Otherwise the low `⌊κ/2⌋` bits are fully decoded, the high bits are decoded to
     `⌈ℓ / 2^{⌊κ/2⌋}⌉` values, and output `t` is one AND of the literals for the two parts, with negations absorbed.
   - It is followed by an exact restricted-range repair (`repair_restricted`). In increasing gate order, the first
     replacement in the order `(0, 1, a, ¬a, b, ¬b)` that leaves every output unchanged on every valid value
     `[0, ℓ)` is substituted, and passes repeat until none applies. The result is re-emitted through the shared
     builder.
   - Every substitution preserves every output on every valid value, and at the end no gate is single-gate
     replaceable on the valid range.
   - At the headline the decoders have `4,966` gates (`ℓ = 4776`, from 4,968 raw), `5,307` (`ℓ = 5112`, from 5,309
     raw) and `4,272` (`ℓ = 4096`, a full binary decoder, no repair applies).
   - For both repaired decoders the recursion on the high part reaches a 2-bit sub-decoder whose valid values are
     only `0, 1, 2`: `4776 → 75 → 10 → 3` and `5112 → 80 → 10 → 3`. Its "value 1" AND `¬b_1 ∧ b_0` equals the input
     `b_0`, and its "value 2" AND `b_1 ∧ ¬b_0` equals `b_1`, on every valid value. Both are replaced by those wires.
3. **Queries and state.** `q_1 = (z_1, z_2, z_3)` is wiring. `q_2[k][t] = z_k[t] ⊕ d_k[t]` is one XOR (XNOR when the
   literal is negated), `Λ` gates in all. The state is `d`.

`Q(ℓ1, ℓ2, ℓ3)` is the number of gates of this circuit that feed `q_2` or `d`. At the headline,
`Q(4776, 5112, 4096) = 364 + 4,966 + 5,307 + 4,272 + 13,984 = 28,893`.

**Pseudocode** (the code in `costs.py` is this, gate for gate):

    build_query(ℓ1, ℓ2, ℓ3):                                     # ℓ3 = 2^t
        i  ← iw(ℓ1ℓ2ℓ3) input wires;  z_k ← ℓ_k coin wires (k = 1, 2, 3)
        i3 ← i[0 : t];  q ← i[t : ]                              # wiring
        (i1, i2) ← divmod_constant(q, ℓ2);  i1 ← i1[0 : iw(ℓ1)]
        for k in 1..3:
            d_k ← build_decoder(i_k, ℓ_k)
            q2_k[t] ← XOR(z_k[t], d_k[t])  (XNOR if d_k[t] is negated)
        outputs: q1 = z (wiring), q2, state d

    build_decoder(v, ℓ):                                         # valid values [0, ℓ)
        raw ← decoder_raw(v, ℓ) on a scratch circuit
        repeat: for each gate g reachable from the outputs, in increasing creation order:
                    for r in (0, 1, a, ¬a, b, ¬b) of g:
                        if every output literal is unchanged on every v ∈ [0, ℓ) when g is replaced by r:
                            rewire g's consumers and outputs to r (negation absorbed); next g
                until a full pass makes no replacement
        re-emit the reachable gates through the shared builder; return the ℓ output literals

    decoder_raw(v, ℓ):                                           # κ = len(v), requires ℓ > 2^(κ−1)
        if κ = 1: return (¬v0, v0)[0:ℓ]
        κl ← ⌊κ/2⌋;  Lo ← decoder_raw(v[0:κl], 2^κl);  Hi ← decoder_raw(v[κl:κ], ⌈ℓ / 2^κl⌉)
        return [ AND(Hi[t >> κl], Lo[t mod 2^κl]) for t in 0..ℓ−1 ]

**Tests.**
- `protocol_test()` checks `q_2 = z ⊕ (e_{i1}, e_{i2}, e_{i3})` and `d = (e_{i1}, e_{i2}, e_{i3})` exhaustively, for
  every index and every coin string, at 9 small cases.
- `listed_query_test()` checks each headline decoder exhaustively on `[0, ℓ_k)`, including that it has no
  single-gate removable gate there. It also checks the full headline query circuit on 4,096 deterministic indices
  with pseudo-random coins.
- `removable_scan_small()` scans the query circuit at the scan cases over every index and every coin string, with
  the reference divider exempt (rules §5): no gate is removable.

### 4.4 Reconstruction: `G_R = 3Λ − 1`

For every position `t`, the client computes `y_t = A_t ⊕ B_t` (`Λ` XORs) and `m_t = d_t ∧ y_t` (`Λ` ANDs), then
XORs all the `m_t` together (`Λ − 1` XORs). Since `d` is one-hot in each part, this equals
`⊕_k (A_k(i_k) ⊕ B_k(i_k))`, the output of §1. All gates have distinct non-constant inputs, so `G_R = 3Λ − 1` exactly
(`protocol_test` asserts it). `removable_scan_small()` scans the reconstruction circuit over every execution on the
scan databases: none removable.

### 4.5 End-to-end tests

**`protocol_test()`.** It runs the whole protocol for every index and every coin string, on two pseudo-random
databases, at 11 small cases `(ℓ1, ℓ2, ℓ3, pass A widths, pass B widths, w)`:
`(2,2,2,1,1,2)`, `(3,2,2,2,1,2)`, `(2,3,2,2,2,2)`, `(3,3,4,2,2,4)`, `(5,3,2,2,3,2)`, `(3,5,4,3,2,4)`, `(4,3,2,3,4,1)`,
`(2,5,2,5,2,2)`, `(6,2,2,4,6,4)`, `(5,4,2,(1,3),(2,3),2)` and `(4,5,2,(2,1,2),(1,1,2),2)`.
- Each run builds `DS` with the preprocessing circuit, then evaluates the query circuit, both answer circuits (each
  read node fetching the block of `DS` at its computed address), and the reconstruction circuit.
- The cases cover remainder chunks in both passes, explicit mixed widths, passes with a single chunk, width-1
  chunks, entries of several blocks, and `w = 1`.
- It asserts that the output is `x_i` (1,055,744 executions), and that the gate counts equal `GA_formula`,
  `GP_formula`, `GR_formula` and `Q`, with `S_formula` and `R_formula` matching the layout.

**`mid_case_test()`.** At the real `w = 32768`, it builds the preprocessing and answer circuits of
`(8, 8, 4096, 2, 3)` and asserts their gate counts. It then runs the protocol with real read addresses at 6
(index, coins) pairs. The whole `small_case_test` mode takes about 63 s and 320 MB.

## 5. The cost theorem

Collecting §4, each server has `S_j`, `R_j = B_j`, `U_j`, `G_A,j` and `G_P,j` as in §0, and `C_q,j = C_a,j = Λ`. The
client has `G_Q = Q(ℓ1, ℓ2, ℓ3)` and `G_R = 3Λ − 1`. Both errors are zero. The servers are identical, so

    W = w·R_j + G_A,j,   S = S_j,   C = 2Λ,   L = Q(ℓ1, ℓ2, ℓ3) + 3Λ − 1,   P = S_j + G_P,j.

These are exact values for the circuits described. `costs.py` evaluates exactly these expressions (`point`).

## 6. Native point

`costs.py` declares the headline instance `(ℓ1, ℓ2, ℓ3) = (4776, 5112, 4096)`, with these chunks:
- `E_A = 19,562,496` (597 blocks) and `E_B = 20,938,752` (639 blocks).
- Pass A has `k_A = 405` chunks: 153 of width 12, then 252 of width 13 (`153·12 + 252·13 = 5112`).
- Pass B has `k_B = 384` chunks: 216 of width 12, then 168 of width 13 (`216·12 + 168·13 = 4776`).
- `n0 = 100,003,479,552 ≥ 10^11`, so the point serves `n = 10^11` by padding (rules §5.1).

| Quantity | Value |
|---|---:|
| `S_j = E_A·(153·2^12 + 252·2^13) + E_B·(216·2^12 + 168·2^13)` | 99,986,435,997,696 |
| `R_j = B_j = 405·597 + 384·639` | 487,161 |
| `U_j = w·R_j` | 15,963,291,648 |
| `G_A,j = 404·E_A + 383·E_B + 39,120,216 + 39,120,896 + 41,872,392` | 16,042,903,904 |
| `G_P,j = E_A·(153·(2^12 − 13) + 252·(2^13 − 14)) + E_B·(216·(2^12 − 13) + 168·(2^13 − 14))` | 99,770,465,746,944 |
| `C_q,j = C_a,j` | 13,984 |
| `G_Q` | 28,893 |
| `G_R` | 41,951 |

So the scored costs are:
- `W = 32,768·487,161 + 16,042,903,904 = 32,006,195,552`;
- `S = 99,986,435,997,696`, within the cap `max(1000n, 10^14) = 10^14` (rules §4.3);
- `C = 27,968`;
- `L = 28,893 + 41,951 = 70,844`;
- `P = 199,756,901,744,640`.

The protected `depir_point` checker reproduces all five from the declared per-server values.

**Further native points (same dimensions, uniform chunk widths `g` in both passes).** `costs.py` also declares
the instances `(4776, 5112, 4096, g, g)` for `g = 2, …, 11`. These are smaller tables with more server work. All have
`n0 = 100,003,479,552`, `C = 27,968` and `L = 70,844` (the client does not depend on the chunks). They are served by
padding, and their per-server values follow from §0 exactly as above:

| `g` | `R_j` | `G_A,j` | `W` | `S` | `P` |
|---|---:|---:|---:|---:|---:|
| 2 | 3,051,864 | 100,083,091,808 | 200,086,571,360 | 400,013,918,208 | 500,017,397,760 |
| 3 | 2,034,576 | 66,748,598,624 | 133,417,584,992 | 533,351,890,944 | 800,027,836,416 |
| 4 | 1,525,932 | 50,081,352,032 | 100,083,091,808 | 800,027,836,416 | 1,350,046,973,952 |
| 5 | 1,221,615 | 40,109,492,576 | 80,139,372,896 | 1,279,780,257,792 | 2,319,523,676,160 |
| 6 | 1,017,288 | 33,414,105,440 | 66,748,598,624 | 2,133,407,563,776 | 4,033,473,675,264 |
| 7 | 872,844 | 28,680,964,448 | 57,282,316,640 | 3,655,950,925,824 | 7,083,293,540,352 |
| 8 | 762,966 | 25,080,482,144 | 50,081,352,032 | 6,400,222,691,328 | 12,575,437,553,664 |
| 9 | 678,405 | 22,309,587,296 | 44,539,562,336 | 11,372,366,659,584 | 22,522,496,385,024 |
| 10 | 611,106 | 20,104,333,664 | 40,129,055,072 | 20,465,259,773,952 | 40,710,487,867,392 |
| 11 | 555,570 | 18,284,530,016 | 36,489,447,776 | 37,205,816,770,560 | 74,193,421,664,256 |

`g = 1` is omitted: it has the same `S` as `g = 2` and twice the `W`.

**Parameter choice.**
- *Dimensions.* `ℓ3 = 4096` makes `i3` free (wiring) and makes `E_A`, `E_B` whole blocks as soon as `8 | ℓ1, ℓ2`.
  `(4776, 5112)` attains the minimum `Λ = 13,984` subject to `ℓ1ℓ2·4096 ≥ 10^11` and `8 | ℓ1, ℓ2`.
- *Chunk widths.* `W ≈ 2·(k_A E_A + k_B E_B)` falls with the number of chunks, while each chunk of width `g` costs
  `2^g·E` storage.
  - We searched partitions using two widths `g < h` (`10 ≤ g ≤ 15`) in each pass, plus at most one remainder chunk.
    The partition above has the fewest `W` found within the cap `10^14`.
  - Uniform widths do worse: `(12, 13)` gives `W = 32,157,780,320` at `S = 9.71·10^13`; `(12, 12)` gives
    `W = 3.341·10^10`; `(13, 13)` gives `S = 1.26·10^14`, over the cap.

## 7. Relation to published work

- **Scheme.** B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information Retrieval*, J. ACM 45(6), 1998:
  the `d = 3` cube scheme with the covering code `{000, 111}`.
- **Tables.** The subset-sum tables are the classic "four Russians" precomputation (Arlazarov, Dinic, Kronrod,
  Faradzev, 1970) applied to the server's masked sums. Precomputation that trades server storage for server time in
  PIR goes back to Beimel, Ishai and Malkin, *Reducing the servers' computation in private information retrieval:
  PIR with preprocessing* (CRYPTO 2000), whose schemes are of this kind.
- **What is new here.** The concrete instantiation under rules revision 6.4. Beimel–Ishai–Malkin already index
  precomputed subset sums by query bits; here that lookup is realised in this challenge's read model, with the query
  bits used directly as read offsets, so no address arithmetic is needed. The exact counts of every circuit, the block-aligned layout, the tests,
  and the parameter choice for `n = 10^11`.
- **Trade-off.** Relative to the plain cube scheme (`W ≈ 5n`, `S = n`), the tables cut `W` by a factor of about 15.6,
  at storage near the cap. `C` and `L` stay at the cube scheme's `≈ 2.8·10^4` and `≈ 7·10^4`.
