# Split full download at the storage floor, with a `2n + O(√n)` selector

> Written against `rules.md` revision 6.4, sections 2 to 8. The two servers each store one half of the database and
> send all of it; the client selects its bit with a selector of `2n0 + O(√n0)` gates instead of the
> `3(n0 − 1)`-gate multiplexer tree. Every cost below is exact for the circuits described. `costs.py` evaluates the
> cost theorem (§4), lists the native point (§5), builds the reconstruction circuit gate by gate, and tests the
> whole protocol exhaustively at small sizes.
>
> **Headline at `n = 10^11`:** native point `n0 = 10^11`, block width `l = 19`: `W = 50,000,003,072`,
> `S = 50,000,000,000` (the storage floor `⌈n/2⌉`), `C = 50,000,000,000`, `L = 200,000,907,459`,
> `P = 50,000,000,000`, perfect correctness and perfect privacy.

Notation. `w = 32768`. `iw(N) = max(1, bitlength(N − 1))` is the number of index wires below `N` (rules §3).
For an integer `k ≥ 0`, `Dec(k)` is defined by `Dec(0) = Dec(1) = 0` and
`Dec(k) = 2^k + Dec(⌊k/2⌋) + Dec(⌈k/2⌉)` for `k ≥ 2`. `M(k, 1) = 3(k − 1)` is the reference multiplexer tree of
rules §5.

## 0. The theorem

**Theorem.** Let `n0 ≥ 2` and `l ≥ 1` be integers with `2^l ≤ n0` and `n0 mod 2^l ≠ 1`, and put
`h1 = ⌈n0/2⌉`, `h2 = n0 − h1` and `H = ⌈n0 / 2^l⌉`. There is a two-server PIR scheme for databases of `n0` bits
with perfect correctness and perfect privacy, and with these costs:

| Quantity | server 1 | server 2 |
|---|---|---|
| `S_j` | `h1` | `h2` |
| `R_j = B_j` | `⌈h1/w⌉` | `⌈h2/w⌉` |
| `U_j` | `h1` | `h2` |
| `G_A,j`, `G_P,j`, `C_q,j` | `0` | `0` |
| `C_a,j` | `h1` | `h2` |

and, for the client,

    G_Q = 0,    G_R = Dec(l) + (2·n0 − H) + 3·(H − 1).

`costs.py` declares the instance `n0 = 10^11` with `l = best_l(n0) = 19`, the admissible `l` that minimises `G_R`.

## 1. The scheme

- **Storage.** Server 1 stores `x[0 : h1]` and server 2 stores `x[h1 : n0]`, each bit at its own position, as is.
  There is no preprocessing (`G_P,j = 0`, `P_j = S_j`). Block `t` of server `j` holds positions `[t·w, (t+1)·w)`, and
  positions past `S_j` are not stored.
- **Query.** The client sends nothing (`C_q,j = 0`) and uses no coins. Its state is the index `i` (`iw(n0)` wires),
  so `G_Q = 0`.
- **Answer.** Server `j` reads all `⌈S_j/w⌉` of its blocks with read nodes at constant addresses `0, 1, …` (no
  address wires) and outputs every stored bit as is (`C_a,j = S_j`, no gates).
- **Reconstruction.** The client receives `A = x[0:h1]` and `B = x[h1:n0]` and forms `X = A | B = x` (wiring). It then
  outputs `X[i]` using the circuit of §3.

## 2. Correctness and privacy

The client's input to the reconstruction circuit is the whole database and the index, and the circuit outputs
`x_i` for every `i < n0` and every database (§3). So correctness is perfect.

Each server's view is its stored half of the database: it receives no message, uses no coins, reads at constant
addresses, and its answer is a function of the database. That view is identical for every index, so privacy is
perfect.

## 3. The reconstruction circuit: `G_R = Dec(l) + (2 n0 − H) + 3(H − 1)`

A gate is any function of at most two input bits (cost 1). Wires, fan-out and constants are free (rules §3).
`costs.py` (`build_reconstruct`) uses the challenge's gate builder (`Circuit`, the same as
`checkers/reference_circuits.py`), which folds constant and degenerate gates and merges identical ones. `G_R` is the
number of gates that feed the output.

Write `i = a·2^l + b` with `b = i mod 2^l` (the low `l` index wires) and `a = ⌊i / 2^l⌋` (the next `iw(H)` index
wires). For a valid index, `a ≤ ⌊(n0 − 1)/2^l⌋ = H − 1`, so `a < H`. Its bit-length is at most `iw(n0) − l`, so these
wires exist, padded with constant zeros where `iw(H) > iw(n0) − l`, which only happens when `H = 1`. Block `a`
consists of the positions `a·2^l + b` with `b < c_a`, where `c_a = min(2^l, n0 − a·2^l)`. So `c_a = 2^l` for
`a < H − 1`, and the last block has `c_{H−1} ≥ 2` bits: if `H > 1` then `c_{H−1} ≡ n0 (mod 2^l)` unless it is
`2^l`, and `n0 mod 2^l ≠ 1`.

1. **Decoder, `Dec(l)` gates.** `_decoder_raw` turns the `l` low index wires into `2^l` signed literals
   `e_b = [i mod 2^l = b]`. On `k` bits:
   - for `k = 1` the literals are `¬v_0` and `v_0`, with no gate;
   - for `k ≥ 2` the low `⌊k/2⌋` bits and the high `⌈k/2⌉` bits are decoded recursively, each fully (all
     `2^{⌊k/2⌋}` and `2^{⌈k/2⌉}` values), and output `t` is one AND of the high literal for `t ≫ ⌊k/2⌋` and the low
     literal for `t mod 2^{⌊k/2⌋}`, with the literal polarities absorbed into the AND's truth table.

   This gives `2^k` new gates per level plus the two sub-decoders, so `Dec(k)` gates. All of them are distinct ANDs of
   distinct literal pairs, each the indicator of one value, so nothing folds or merges, and every one feeds an
   output (block 0 uses every `e_b` because `2^l ≤ n0`). For `l ≥ 2` every `e_b` is a gate, so no negated literal
   remains. For `l = 1` the literals are `¬v_0` and `v_0`, and the negation is absorbed in step 2.
2. **Block sums, `2 n0 − H` gates.** For each block `a`, the circuit computes
   `y_a = ⊕_{b < c_a} (e_b ∧ X[a·2^l + b])` as a left-to-right chain: the first term is one AND, and each further
   term is one AND followed by one XOR into the running sum. That is `2c_a − 1` gates per block, and
   `Σ_a (2c_a − 1) = 2n0 − H`. Every AND has a distinct data wire, and every XOR consumes a distinct AND. For every
   valid `i`, `y_a = X[a·2^l + (i mod 2^l)]` when `i mod 2^l < c_a`, which always holds for `a = ⌊i/2^l⌋`.
3. **Block selection, `3(H − 1)` gates.** `out = build_mux_tree([[y_0], …, [y_{H−1}]], a-wires)`, using the
   reference multiplexer tree `M(H, 1)` of rules §5, copied verbatim from `checkers/reference_circuits.py`.
   - Its inputs `y_a` are distinct gates, so none of its `3(H − 1)` gates folds or merges.
   - For every valid index, `a < H` and the tree outputs `y_a = X[i] = x_i`.
   - The instance is node for node the reference circuit `M(H, 1)` (inputs `y_0, …, y_{H−1}`, then the
     `bitlength(H − 1)` low wires of `a`). This was checked with the protected checker's own `verify_exempt_refs`
     (from `checkers/depir_point.py`) for every admissible `(n0, l)` with `n0 ≤ 14` and for several `l` at
     `n0 ∈ {100, 1000, 4099, 65536, 100003, 300007}`: 95 instances, all verified.

Summing: `G_R = Dec(l) + (2n0 − H) + 3(H − 1)`. `costs.py` asserts that the built circuit has exactly this many
gates feeding the output, for every admissible `l` at `n0 = 2, …, 16`, and for `best_l(n0)` and its admissible
neighbours at `n0 ∈ {100, 1000, 4099, 65536, 100003, 300007}`.

## 4. The cost theorem, and no padding

**Costs.** Collecting §1 and §3:

    W = max_j (w·⌈S_j/w⌉ + 0) = w·⌈h1/w⌉,   S = h1,   C = max_j (0 + C_a,j) = h1 (the board takes the larger server),
    L = G_Q + G_R = Dec(l) + (2n0 − H) + 3(H − 1),   P = max_j (S_j + 0) = h1.

These match what the protected `depir_point` checker computes from the declared per-server values (§5).

**No padding (rules §5).**
- **Kind 1.** Every stored bit is read and sent, and the client uses it: `X[p]` feeds the AND of its block sum.
- **Kind 2.** Every answer bit is used, and no answer bit is a fixed function of others, since the bits are
  independent database bits. There are no query bits.
- **Kind 3.** No single gate outside the exempt reference tree `M` can be replaced by `{0, 1, a, ¬a, b, ¬b}` without
  changing the output on some execution:
  - A decoder gate `e_b` (for `l ≥ 2`) is 1 only for `i mod 2^l = b`. Replacing it changes `e_b ∧ X[b]` in block 0
    for some index with `a = 0` and some database, and that block's sum is then selected.
  - A block AND `e_b ∧ X[p]` differs from each candidate replacement on some valid execution. Take an index in block
    `a` with low part `b` (the AND is 1 when `X[p] = 1`). Or take low part `b' ≠ b`, `b' < c_a`, which exists since
    `c_a ≥ 2`; there the AND is 0 while `X[p]` may be 1. The change reaches `y_a` through XORs, and `y_a` is the
    output for those indices.
  - Each XOR depends on both inputs.

  The restriction `n0 mod 2^l ≠ 1` is exactly what excludes the one-bit last block, whose AND would equal its data
  bit on every execution where it matters. `costs.py` (`protocol_and_scan_test`) checks this mechanically. For every
  admissible `(n0, l)` with `n0 ≤ 16` (27 cases), it scans every gate outside `M` over every database and every
  index: none is removable.
- **Kinds 4 and 5.** Each server's read nodes address pairwise distinct blocks (constants `0, 1, …`), and there are
  no hints or unused copies.

**End-to-end test.** For every admissible `(n0, l)` with `2 ≤ n0 ≤ 16`, `protocol_and_scan_test` runs the whole
protocol (server answers `x[0:h1]` and `x[h1:n0]`, then the reconstruction circuit) on every database in
`{0,1}^{n0}` and every index, bit-sliced, and asserts that the output is `x_i`. That is 6,203,144 executions.
`size_formula_test` evaluates the circuit at the larger sizes above on pseudo-random databases at sampled indices
(1,251 checks).

## 5. Native point

`n0 = 10^11`, `l = 19` (`H = ⌈10^11/2^19⌉ = 190,735`, last block `10^11 mod 2^19 = 452,608` bits):

| Quantity | Value |
|---|---:|
| `S_1 = S_2 = U_j = C_a,j` | 50,000,000,000 |
| `R_j = B_j` | 1,525,879 |
| `G_A,j`, `G_P,j`, `C_q,j`, `G_Q` | 0 |
| `Dec(19)` | 525,992 |
| `2n0 − H` | 199,999,809,265 |
| `3(H − 1)` | 572,202 |
| `G_R` | 200,000,907,459 |

So `W = 32,768 · 1,525,879 = 50,000,003,072`, `S = 5·10^10`, `C = 5·10^10`, `L = 200,000,907,459` and `P = 5·10^10`.

**Choice of `l`.** `G_R − 2n0` is 1,026,249 for `l = 18`, 907,459 for `l = 19` and 1,241,549 for `l = 20`, so
`l = 19` minimises it. The point is served as is (rules §5.1, `n0 = n`), and `S = ⌈n/2⌉` is exactly the storage floor
of rules §4.3.

## 6. Relation to known results

- **Full download.** The full-download scheme is the folklore baseline that rules §4.2 cites, with a multiplexer tree
  of `3(n − 1)` gates. Splitting the database between the two servers keeps privacy perfect, because neither server
  receives anything, and halves the storage and server work.
- **The selector.** The selector is the standard construction for the multiplexer (storage-access) function: decode
  the low half of the address, take masked sums per block, then select among blocks. It uses `2n + O(√n)` gates.
  Lower bounds of the form `2n − O(1)` are known for this function over the full binary basis (W. J. Paul, 1977), so
  the leading term `2n0` cannot be improved by a constant factor.
- **What is new here.** The exact gate count under rules revision 6.4, with the selector built from the reference
  multiplexer tree. This gives `L = 2n + 907,459`, a 33.3% reduction from `3(n − 1)`.
- **Position.** This is an extreme point: `S`, `P` and `W` are as small as the rules allow for a scheme that reads
  every block it stores, while `C` and `L` are linear in `n`.
