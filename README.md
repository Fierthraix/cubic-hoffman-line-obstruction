# Infinitely many connected regular graphs outside the Hoffman line class

[Question 5.2(ii) of Yu](https://arxiv.org/pdf/1105.5490#page=14) asks for infinitely many regular examples. The following construction gives an affirmative answer. In fact infinitely many connected cubic examples have least adjacency eigenvalue in [−43/18,−2) and admit no fat Hoffman extension of least eigenvalue at least −1−√2.

Use a cap on vertices 0 through 8 with triangles 012 and 678 and edges 03, 14, 25, 34, 35, 46, 57. Vertex 8 has degree two and every other vertex has degree three. Denote its adjacency matrix by A. Place any number k≥0 of cells in a chain between two copies of the cap. A cell consists of two triangles linked by two disjoint edges, leaving a degree-two port on each triangle. Join consecutive pieces by one edge between available ports. The result is connected, cubic and has order 18+6k.

The vector (−2,1,1,2,−2,−2,0,0,0) already gives a strictly negative direction at shift 2. The sixth leading principal minor of 2I+A is −5, forcing least eigenvalue below −2. The leading principal minors of 12I+5A−5e₈e₈ᵀ are
 12, 119, 1078, 9961, 55632, 230159, 1371108, 7316596, 4794272.
This matrix is positive definite. In the quadratic form of the graph's adjacency matrix, bound each edge between pieces by 2xy ≥ −x²−y². For a stronger rational bound, [YuCap.lean](YuCap.lean) writes the form of 43I+18A−18e₈e₈ᵀ as the sum of nine positive multiples of real squares. Thus the cap bound after the edge charge is at least −43/18 times the squared norm. On cells, each triangle costs at most one squared norm, and the matching edges and port charges together cost at most one more. Thus the least eigenvalue is at least −43/18, which exceeds −12/5.

A necessary condition for being a {H₂,H₅,H₇,H₉}-line graph is a binary incidence matrix C of the slim vertices with the fat vertices, each row nonzero, for which (1+√2)I+A_G−CCᵀ is positive semidefinite. Indeed, the special matrices of the four fat Hoffman summands have least eigenvalue at least −1−√2, those of sums are block diagonal by the Hoffman sum rule, and restricting to the chosen slim rows preserves the inequality by [Yu, §2.1, Theorem 2.3 and Figure 1](https://arxiv.org/pdf/1105.5490#page=6). This argument also covers induced subgraphs of the slim graph of a larger sum.

Restrict to the nine vertices of one cap, and let c be a column containing a 1 in row 4, using zero-based labels. The other columns contribute positive semidefinite outer products. Since 29/12>1+√2, it follows that 29I+12A−12ccᵀ is positive definite. Yet the maximum determinant of this matrix over the 256 possible vectors c is −3457632715. This is a contradiction. All stated determinants follow by the [short integer computation](experiments/Yu.py).

## Complete Lean theorem

The main declaration [Yu.question_5_2_ii](YuLine.lean) quantifies over all natural k. It produces a finite type of cardinality 18+6k and a Mathlib simple graph on that type. The graph is connected and regular of degree three, satisfies [InWindow](YuSpectrum.lean) and fails [IsLine](YuLine.lean). The strictly increasing orders give infinitely many pairwise nonisomorphic examples. InWindow uses the least member of the real spectrum of the actual adjacency matrix.

**Matching the source definition.** In [Figure 1 on page 8](https://arxiv.org/pdf/1105.5490#page=8), the small dots are slim vertices and the large dots are fat vertices. Here is the correspondence to the two arrays in [YuBlocks.lean](YuBlocks.lean). Slots are numbered starting at zero.

| Piece | Slim slots in order | Slim edges | Sets of neighboring fat labels |
|---|---|---|---|
| H₂ | apex | none | {0,1} |
| H₅ | left, middle, right | 12 | {0}, {0}, {0} |
| H₇ | right, top, bottom | 01, 02, 12 | {1}, {0}, {0} |
| H₉ | top left, top right, bottom right, bottom left | 01, 03, 23 | {0}, {1}, {1}, {2} |

Each piece has up to four slim slots and three fat slots. Padded slim slots cannot be selected. Unused fat slots can use extra labels. The embedding into the slim slots selects an arbitrary induced subgraph. Each piece has its own injective assignment of fat labels into a single finite pool. Different pieces may reuse labels. For vertices in different pieces, adjacency must equal their number of common fat neighbors, so this number is automatically zero or one. These are the conditions of Yu's sum rule on selected vertices. Every induced subgraph allowed by Yu yields such data, by numbering the summands and fat vertices of the ambient sum. The proof only needs this direction. Constraints between omitted vertices are immaterial.

**Proof map.**

1. [YuCap.lean](YuCap.lean) proves both local form bounds. [YuObstruction.lean](YuObstruction.lean) proves the contradiction independently of determinants. For each of the 256 binary columns through vertex 4, one of sixteen explicit integer vectors x satisfies 29 ‖x‖² + 12 xᵀAx < 12 (cᵀx)². The kernel checks all choices. The proof transports the witnesses to the reals and compares 29/12 with 1+√2.
2. [YuChain.lean](YuChain.lean) gives the cell inequality and a recursive formula. [YuPiece.lean](YuPiece.lean) proves the gluing rule and connectedness. [YuModels.lean](YuModels.lean) identifies the actual neighbor sets with the quadratic forms. [YuAssembly.lean](YuAssembly.lean) assembles arbitrarily long chains, verifies the degrees, and extends witnesses by zero.
3. [YuSpectrum.lean](YuSpectrum.lean) proves the spectral interpretation in Mathlib. [YuResult.lean](YuResult.lean) rules out any binary incidence matrix C with no empty rows and positive semidefinite shifted special matrix.
4. [YuBlocks.lean](YuBlocks.lean) proves the four local inequalities. [YuPull.lean](YuPull.lean) proves nonnegativity after restricting a block sum. [YuLine.lean](YuLine.lean) derives the fat extension inequality from the incidence and adjacency rules, and concludes the theorem.

## Reproduction

Use the pinned Lean 4.36.0 toolchain and Lean Pool manifest. Run `lake build` and then `lake env lean Audit.lean`. The Python script is an optional cross-check. No Python result or external graph enumeration is needed by the formal proof. Mathematical priority remains unverified.

