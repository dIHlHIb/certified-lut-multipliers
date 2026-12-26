# LUT proof guide

Author dIHlHIb. AI-assisted work without human review.

Run `sh check.sh` from the package root with Python 3 and Lean 4.19.0. This compares the three translated files with the netlists, builds the five Lean modules sequentially, and compares all named axiom reports to [AXIOMS.txt](../AXIOMS.txt). The optional SAT examples are omitted in the default build.

Products.lean, Tiles.lean and Wide.lean give the circuit identities. Model.lean evaluates a list of sites in reverse topological order. The initial wire addresses 0 and 1 are constants, 2 through 5 are x bits and 6 through 8 are y bits. Each site appends O5 then O6. The six output ports are listed low bit first.

In Optimal.lean each `tile_N_minimum` gives a concrete three-site implementation, its structural output depth and the site lower bound for every implementation in the model. The test lists only separate wires for the lower bound. Functional equality on all inputs comes from the corresponding theorem in Tiles.lean. See [STATUS.md](../STATUS.md) for the remaining depth and full-product questions.
