# Partial Lean proof

Lean checks what the circuits compute. It does not check that they are the smallest.

| Claim of the README and paper | Coverage |
|---|---|
| Each of the 29 tiles returns the whole selected sum | **PROVED in full** for all 128 inputs of each mask, by `tile_N_correct` in [Tiles.lean](lean/Tiles.lean) |
| `mul33_*`, `mul42_*`, `direct33_*`, `direct42_*` return the full product in all four sign cases | **PROVED in full** for all 64 inputs of each, by the sixteen theorems in [Products.lean](lean/Products.lean) |
| `mul43_uu`, `mul53_uu`, `mul63_uu`, `mul44_ss` return the full product | **PROVED in full** for all inputs, by the four theorems in [Wide.lean](lean/Wide.lean) |
| Construction of `n×3` products at 4+3(n−3) sites for every n ≥ 3 | **PROVED in part**: only the function for n = 4, 5 and 6. The count and general n are not in Lean |
| Three sites suffice for each tile, four for 3×3 and 4×2, and the other site and level counts | **NOT covered**. The definitions follow the netlists instance by instance, but no theorem counts sites or levels |
| Three sites are necessary for each tile, four for 3×3 and 4×2, and the minimum depths | **NOT covered** |
| Attainable-pair search, table of set counts, one-level matching | **NOT covered** |
| Synthesis comparisons, public tile data, prior costs | **NOT covered** |

## Reading the statements

* `lut init i0 … i5` returns bit i0 + 2·i1 + … + 32·i5 of the 64-bit INIT word. This is the paper's O6, and O5 when the last address bit is 0. A single-output LUT6 uses the same function. In every dual instance I5 is tied high in the Verilog, so the Lean text passes 0 for O5 and 1 for O6.
* Each circuit is a definition with one `let` per output wire. The `let` order allows only earlier wires as inputs, so there are no loops. Comments name the instances. The last line joins the output bits with bit zero lowest.
* `selected a b c x y` adds (x AND a)·y₀, 2·(x AND b)·y₁ and 4·(x AND c)·y₂ in eight bits. The largest possible value is 15·7 = 105, so nothing wraps. The mask rows in [tiles.tsv](tiles.tsv) list x₀ first. Lean literals list the highest bit first, so the digits appear reversed. The six output bits are extended with zeros before the comparison. The theorem therefore also says that the sum fits in six bits.
* A product theorem extends both operands to the output width, with zeros for `u` and with the sign for `s`, and multiplies modulo that power of two. The output width is the sum of the operand widths, so every product fits and the equation gives the exact integer product.
* There are no hypotheses. Every theorem ranges over all values of both operands.

The match between the Lean definitions and the Verilog is not itself a theorem. [translate.py](translate.py) rebuilds all three Lean files from `extra.v`, `products.v` and `tiles.tsv` and requires them to be identical. `check.sh` runs it first. The binary model of the LUT primitives is an assumption, and hardware behavior is outside the proof.

## Rebuilding and trust

`sh check.sh` compares the translation, rejects proof holes and added axioms in the sources, builds in a fresh temporary directory and compares the reports with [AXIOMS.txt](AXIOMS.txt). Nothing is downloaded.

All 49 theorems are proved by exhaustive evaluation in the Lean kernel (`decide +kernel`, 5,888 input rows in total). They depend only on `propext` and `Quot.sound`. **No named theorem depends on `Lean.ofReduceBool`.** Beside each theorem an anonymous `example` states the same equation and proves it with `bv_decide`, which replays a SAT certificate and does use `Lean.ofReduceBool`. These examples are a second check and nothing depends on them. They are skipped by default. `sh check.sh --sat` includes them and needs the SAT solver shipped with Lean.

As with the paper, the formalization and its review used AI systems extensively. No human expert or journal has reviewed this work.
