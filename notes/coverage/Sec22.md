# Section 22, Drawings of the exceptional triangulations (TeX lines 4236 to 4286)
`Intro/Drawings.lean` (namespace `KeplerHand.Drawings`). Each drawing is entered as its line segments, in the order of the TikZ source. The
triangles of the pieces it is cut into are computed from the segments and compared with the face list that the proof uses. All agree.

| Printed | Lean | Status |
|---|---|---|
| Figure "split", with A1 joined to the outer hexagon | `split_drawing` = `splitFaces` | agrees |
| six outer, eleven middle, five inner faces | `split_counts` | proved |
| outer: two each of ACX, ABC, ABE | `split_outer_faces` | proved |
| inner: two BDE, two ABE, one DDE | `split_inner_faces` | proved |
| the eleven give the remaining faces | `split_middle_faces` | proved |
| A2C1 separates A2C1X and A2C1B3 | `split_A2C1` | proved |
| X, B on the two sides of every AC edge | `split_AC` | proved |
| ring figure, fan, x = 1 | `fan_drawing` = `ringFanFaces` | agrees |
| ring figure, opposite ears, x = 1 | `ears1_drawing` = `ringEars1Faces` | agrees |
| ring figure, opposite ears, x = 2 | `ears2_drawing` = `ringEars2Faces` | agrees |
| labels H, M, X of the three figures, A labeled H | `ring_labels` = `labFan`, `labEars1`, `labEars2` | agree |
| common disk with the path v = 2, v = 3 | `path2_drawing` = `hex2Faces`, `path3_drawing` = `hex3Faces` | agree |
| insertion: a vertex inside PQY joined to its corners | `inserted_eq` | proved |
| M removed, D joined to E, new faces DES0, DES3 | `opposite_new` | proved |
| "the pair excluded by the two-sevens estimate" | `pair_drawing`, `pair_degrees` (P and Q have degree 7, the new vertex 3), `pair_excess` (H = 4), `pair_edges`, `pair_excluded` | proved |

Wording: this last graph has H = 4 and is the first row of (F8), not the graph of Section 21's or Section 7's "degree-three insertion" (H = 3, `insertionFaces`). The text uses the
same name for both. Suggested: "For the graph with two sevens in the first row of (F8), add a vertex ...".
