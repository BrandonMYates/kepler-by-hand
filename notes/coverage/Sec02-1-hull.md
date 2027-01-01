# Section 2.1, the opening and the paragraph "The triangulation" (TeX lines 300 to 312)
`HT` = Intro/HullText.lean. The triangles come from a small tilt of the support values, not from the diagonals of a flat face (see DIFFERENCES.md).
Every statement of the paragraph is proved for them, about the hull of the directions themselves.

| Printed | Lean | Status |
|---|---|---|
| directions distinct, pair dots below .686 | `HT.dirs_distinct` | proved |
| a sphere point is no convex combination of others | `HT.not_mem_hull_others` | proved |
| the vertices of the hull are exactly the n directions | `HT.extreme_points` | proved |
| a supporting plane meets the sphere in a circle | `HT.plane_circle` | proved |
| the diagonals from one vertex cut a face into triangles | `HT.hull_paragraph`, `cover` | the outcome is proved (the triangles make up the boundary, no new vertices); the choice of the triangles differs |
| two triangles meet in a common edge, a vertex or not at all | `Paragraph.meet` | proved |
| every edge in exactly two triangles | `Paragraph.edge_two` | proved |
| simple: at most one edge between two vertices | built into `SphereTri` (an edge is a set of two vertices) | by definition |
| radial projection is a homeomorphism of the boundary to the sphere | `HT.radial` | proved |
| no plane of a triangle contains the origin; third vertex off the plane of an edge and the origin | `Paragraph.indep` | proved |
| the third vertices on opposite sides | `Paragraph.opposite` | proved |
| 3f = 2e, n-e+f = 2, f = 2n-4 | `Intro.three_faces`, `Intro.euler`, `Paragraph.count` | proved |
| the plane of each triangle supports the hull, also in the coplanar case | `Paragraph.support` | proved |
| open hemisphere, small circle of angular radius below arccos(.63) | `HT.small_circle` | proved |
| supporting planes farther than .63 | `IsHullTri.support` | proved |
