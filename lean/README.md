# LUT proof guide

Author dIHlHIb. AI-assisted work without human review.

Run `sh check.sh` from the package root with Python 3 and Lean 4.19.0. This compares the three translated files with the netlists, builds the Lean modules sequentially, and compares all named axiom reports to [AXIOMS.txt](../AXIOMS.txt). The optional SAT examples are omitted in the default build.

Products.lean, Tiles.lean and Wide.lean give the circuit identities. Model.lean evaluates a list of sites in reverse topological order. The initial wire addresses 0 and 1 are constants, 2 through 5 are x bits and 6 through 8 are y bits. Each site appends O5 then O6. The six output ports are listed low bit first.

In Optimal.lean each `tile_N_minimum` gives a concrete three-site implementation, its structural output depth and the site lower bound for every implementation in the model. The test lists only separate wires for the lower bound. Functional equality on all inputs comes from the corresponding theorem in Tiles.lean. [Claims.lean](Claims.lean) adds the missing minimality statements in the same model. [Core.lean](Core.lean) collects the proofs for all masks and both product shapes.

## How the lower bounds work

1. [Trace.lean](Trace.lean) reads a circuit in execution order. Its `Good` predicate records two facts. O5 depends on at most five earlier wires of smaller depth. When both ports are used, their common five pins and the selector also come from smaller depths than O6. In particular, O5 and O6 agree on every row where the selector is low.
2. [PinProof.lean](PinProof.lean) proves `reject_sound`. For each possible selector, a low row on which the two demands disagree excludes that selector. Otherwise a list of row pairs forces common pins. Rows that differ on O5, or differ on O6 while agreeing on the selector, must be distinguished. If no already chosen pin distinguishes the rows, the checker tries every available wire that does. A sixth required pin is impossible. This works with arbitrary INIT contents, repeated pins, constants and a live selector.
3. [Demands.lean](Demands.lean) uses short tests to distinguish the six outputs from one another and from inputs. Each demand gets charged to one usable port. For depth one, each output is assigned weight one or two. The checker excludes all pairs whose total weight exceeds two. Each site pays for at most two weight units, whether it serves one demand or two, so a weight total of nine forces at least five sites even with unused ports.
4. At three sites, six distinct demands leave no spare port. [Audit.lean](Audit.lean) checks every ordered pair of remaining bits. A branch either has a pin exclusion or continues with those bits available. In the depth-two exclusion for 15624, only bits 0, 1 and 2 may be reused. Before omitting a new wire, the checker proves it cannot be shallow in that branch. For O5 it checks a five-pin obstruction even if O6 is deeper. For O6 it rules out the whole pair at depth one.
5. Each `Proof_*.lean` includes its row data. The eight product proofs also supply unrestricted and one-layer site lists and evaluate their packed output on all rows. The theorem `core_optima` depends only on these proofs and their imports. No search program or outside theorem is assumed. To regenerate the proof files run `python3 -B certificates.py` in the repository root. The ordinary check uses the committed certificates directly.

Author dIHlHIb. AI-made, no human review.
