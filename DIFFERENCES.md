# Where the Lean argument differs from the printed one


**How the statements are written**
- Balls are open in Lean and closed in the paper. The volumes are the same.
- Theorems 4.1 and 9.1 and Lemma 3.1 are stated for a triangulation `T` with `IsHullTri p T`. That structure contains the supporting planes, the height bound, the angle sums and the
  signed-angle inequality of Section 2.1, and `hullTriExists` proves that such a triangulation exists.
- Theorem 23.1(b) is stated for one turn around a bond, given by its lengths and angles (`Vol.Turn`). `Vol.cellsExist` proves that the cells of every finite set form such turns.
- Lemma 10.1 assumes D > 0, which holds in the whole printed range (`corner_dets`).
- Corollary F and Section 24 are stated for balls of radius 1.

**The arguments.** The numbered statements are the same in every case. Where the printed steps are proved beside the ones in use, the `coverage/` lists name them. "Ch N" is the old Chapter N, now Section N.

**Different argument**
- Section 2.1, hull triangulation: the paper cuts flat faces by diagonals, Lean tilts the supporting planes to choose the triples. Formula (2.1) comes from linear algebra, not from volume and circumradius (the printed route is proved too,
  in `Hull/Printed.lean`).
- Introduction, Euler's formula: from the hull, not by deleting edges until a tree is left. Section 2.1: the count 2n-4 comes from the hull as well, and that the two
  triangles at an edge lie on opposite sides comes from their normals, not from overlapping projections.
- Ch 2 App. A: a side of a cycle is a set of vertices, connected with connected complement, not a region bounded by a curve. The two sides
  of a cycle and (A1) are proved from Euler's formula. Two ears come from a direct count, not from the dual tree.

**Formerly different, now as printed** (apart from the small differences below): Section 3 from "An HL side free", Section 4 with H = 5 and all of "Four units of
excess", Sections 7.1, 7.2 and 7.3 with (2.12) and (I2), and the derivative sign in Section 23.2.

**Small differences in method, by chapter**
- Ch 3: a minimum of two branches is touched from above by one smooth branch, in place of downward jumps of the derivative. Angle caps are used
  through cosines.
- Ch 5, a degree-three vertex: the pentagon is excluded by its inner degree sum, not by the lemma on ears; adjacent exceptions by the
  chordless four-cycle statement; the icosahedron is read off from its links.
- Ch 4: X and T are not adjacent by a degree count, not by small disks. The ear of the pentagon (r = 1) is found by closing links. (F8) is checked for
  all 21 edges, not 7 and the symmetries. With a seven, Lean keeps more ordinary vertices in the set. In the pentagon the order of counting differs.
- Ch 6: incidences and markings are read off the two printed face lists by the kernel.
- Ch 7 §3: the lifts are dropped in another order. §2: chord and tangent bounds are checked after squaring or cubing.
- Ch 8 §2: t ≥ .26 for .27, F > .54 from the bound of Chapter 3. The printed numbers are right.
- Ch 8 §3: near the end of the z interval the HH dot is bounded by .592 and the gain by .462p. §§5, 6: order of two reductions; Y'(.35) evaluated directly.
- Ch 9 to 11: where a line below names a difference, the printed form is proved as well (`coverage/Sec09.md` to `Sec11.md`).
- Ch 9 §4: the last comparison uses vertex bounds rounded at 10⁻⁷, not 10⁻⁹. §7: 33 ordered faces, not 18 up to symmetry.
- Ch 9 §8: the sign of the price comes from δᵢ ≥ -.25, not δᵢ > -.681; (D) is applied to four linear branches directly.
- Ch 10, 11: clipped angles are compared at the ends of a motion only, so no absolute continuity is needed. Ch 16: the same on subpaths.
- Ch 13, 14: averages are used as derivative comparisons (the two printed integral formulas are proved too, in `Ch13/Integrals.lean`). Ch 15: G is replaced by a rational upper bound.
- Ch 17 to 19: the printed steps are proved too, see `coverage/Sec17a.md`, `Sec18.md`, `Sec19.md`. In use are the following.
- Ch 18, 19: the midpoint inequality by algebra; cosines by interval arithmetic, not series; monotonicity of (F-q)/x² in place of Rolle.
- Ch 23: Schläfli's formula with area vectors, not unit normals; the octahedron as four tetrahedra; critical lengths 2.4635, 2.6508
  in place of rounded ones; divided differences in place of second derivatives in §6. §7: tetrahedra exist on the whole box 4 ≤ s ≤ 7.6 by
  a direct estimate; concavity of log det through successive heights; the solid angle is the angle excess.
- Section 23.1: independent corners come from Carathéodory's theorem, not from the lemma on small spheres.
- Opening, density: the dilation of the union is handled by |U_t| ≤ t³|U|.
- Single numbers everywhere: interval arithmetic in the kernel, in place of hand series. π comes from Mathlib's bounds
  and A_* through arctan (the printed Machin and cosine sums are proved too, in `Numerics/Paper.lean`).

**Section 24**
- 24.4, six long edges: the paper gets at least 14 closed walks from Euler's formula for each component. Lean gets them by linear algebra: a function on the 20 triangles
  that agrees across each of the six long edges is constant along the walks, and there are at least 20-6 independent ones.
- 24.4, the covering bound .48 comes from concavity in each variable, not from the sign of the derivative.
- Lemma 24.1: the bound for corners also covers three unequal distances. The sectors with R ≥ ρ₀ are taken together. The printed argument for the corners is proved beside it.
- Lemma 24.2: the subsequence comes from the Arzelà-Ascoli theorem, not from a diagonal choice written out.
- Corollary E: the isoperimetric inequality is proved for unions of equal balls, through the Brunn-Minkowski inequality.
- Theorem 24.3(a) works with o(R³) in place of O(R²). The printed count is proved beside it.
