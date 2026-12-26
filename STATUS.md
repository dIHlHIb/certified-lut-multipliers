# Partial Lean proof

Lean checks the 49 BitVec circuit equations and proves site optimality for the 29 selected tiles.

| Claim of the README and paper | Coverage |
|---|---|
| Each of the 29 tiles returns the whole selected sum | **PROVED in full** for all 128 inputs of each mask, by `tile_N_correct` in [Tiles.lean](lean/Tiles.lean) |
| `mul33_*`, `mul42_*`, `direct33_*`, `direct42_*` return the full product in all four sign cases | **PROVED in full** for all 64 inputs of each, by the sixteen theorems in [Products.lean](lean/Products.lean) |
| `mul43_uu`, `mul53_uu`, `mul63_uu`, `mul44_ss` return the full product | **PROVED in full** for all inputs, by the four theorems in [Wide.lean](lean/Wide.lean) |
| Construction of `n×3` products at 4+3(n−3) sites for every n ≥ 3 | **PROVED in part**: only the function for n = 4, 5 and 6. The count and general n are not in Lean |
| Three sites suffice for every selected tile | **PROVED**. `tile_N_minimum` gives explicit sites and ports, with witness depths 2 for 28 masks and 3 for mask 15624 |
| Three sites are necessary for each selected tile | **PROVED** by `lower` and the 29 separating test lists |
| Minimum depths, counts for full products and the wider designs | Outside Lean |
| Attainable-pair search, table of set counts, one-level matching | **NOT covered** |
| Synthesis comparisons, public tile data, prior costs | **NOT covered** |

## Reading the statements

* `lut init i0 … i5` returns bit i0 + 2·i1 + … + 32·i5 of the 64-bit INIT word. This is the paper's O6, and O5 when the last address bit is 0. A single-output LUT6 uses the same function. In every dual instance I5 is tied high in the Verilog, so the Lean text passes 0 for O5 and 1 for O6.
* Each circuit is a definition with one `let` per output wire. The `let` order allows only earlier wires as inputs, so there are no loops. Comments name the instances. The last line joins the output bits with bit zero lowest.
* `selected a b c x y` adds (x AND a)·y₀, 2·(x AND b)·y₁ and 4·(x AND c)·y₂ in eight bits. The largest possible value is 15·7 = 105, so nothing wraps. The mask rows in [tiles.tsv](tiles.tsv) list x₀ first. Lean literals list the highest bit first, so the digits appear reversed. The six output bits are extended with zeros before the comparison. The theorem therefore also says that the sum fits in six bits.
* A product theorem extends both operands to the output width, with zeros for `u` and with the sign for `s`, and multiplies modulo that power of two. The output width is the sum of the operand widths, so every product fits and the equation gives the exact integer product.
* All 49 functional identities are unconditional and quantify over all operand values.
* In [Model.lean](lean/Model.lean) a site makes two outputs available from earlier wires. O5 reads address bit five as zero. O6 uses the selected sixth input. Constants, inputs and earlier wires are available for arbitrary reuse. Out-of-range pins mean a constant zero. There are no carry resources or free inverters.
* [Optimal.lean](lean/Optimal.lean) proves `MinimumThree` for each of the 29 masks. Every three-site witness reduces to the corresponding definition in Tiles.lean. The checked depth follows the connected pins. The lower bound uses only that the seven primary wires, two constants and six output wires have pairwise distinct signatures on the supplied tests. A circuit with k sites supplies 9+2k wires including inputs and constants. Depth optimality and the stronger relaxation allowing arbitrary free inversions are separate paper arguments.

The match between the Lean definitions and the Verilog is not itself a theorem. [translate.py](translate.py) rebuilds the three circuit files Products.lean, Tiles.lean and Wide.lean from `extra.v`, `products.v` and `tiles.tsv` and requires them to be identical. `check.sh` runs it first. The binary model of the LUT primitives is an assumption, and hardware behavior is outside the proof.

## Rebuilding and trust

`sh check.sh` compares the translation, rejects proof holes and added axioms in the sources, builds in a fresh temporary directory and compares the reports with [AXIOMS.txt](AXIOMS.txt). Nothing is downloaded.

All 49 original circuit identities are proved by exhaustive evaluation in the Lean kernel (`decide +kernel`, 5,888 input rows in total). They depend only on `propext` and `Quot.sound`. **No named theorem depends on `Lean.ofReduceBool`.** Beside each original theorem an anonymous `example` states the same equation and proves it with `bv_decide`, which replays a SAT certificate and does use `Lean.ofReduceBool`. These examples are a second check and nothing depends on them. They are skipped by default. `sh check.sh --sat` includes them and needs the SAT solver shipped with Lean.

The additional proofs also use `Classical.choice`. The formalization used AI extensively. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.
