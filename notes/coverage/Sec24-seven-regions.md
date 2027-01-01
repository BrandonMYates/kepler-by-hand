# Section 24, Theorem 24.1, "Seven long edges: the regions"
Result: `Shell.not_seven : NotSeven` (Cons/ShellNotSeven.lean), no hypotheses, three standard axioms. The count: Cons/ShellCount.lean.
Printed step -> Lean name
- k = 7, 23 contacts: `sum_nbrC` (46 ends of contacts) in Cons/ShellCorners.lean
- N_2 = 0: fourteen triangles with one long side, six triangles; N_2 = 1: seven triangles: `sum_longSides`, `counts` (Cons/ShellSeven.lean)
- N_2 = 0: every long edge is the diagonal of a quadrilateral: `good` in `no_two`
- quadrilateral angles g(y), g(x), g(y), g(x), between 1.62 and 2.17: `two_ends` (Cons/ShellFaces.lean), `Good.angles`, `regions`
- the pentagon o a b c d with triangles oab, obc, ocd, long edges ob, oc: in `no_pent`; five quadrilaterals are the ten triangles `c10`
- (eq:shellpent): `pent` in `no_pent`
- x, y > .12: `xy12` in `no_pent`, from `pentDots`; the table and the four ranges: Cons/ShellAreaPent.lean
- pentagon angles at a, d (1.62 to 1.76), b, c (2.42 to 2.65), o (3.10 to 3.26): end of `no_pent`
- a and d distinct, since the angle at o is less than 2 pi: `had`; the other corners distinct: `hnd`
- each point is a corner of regions whose two sides there are contacts; as many contacts as corners: `card_corners`
Figure 24.1 (left): the pentagon above. Presentation only: the regions are recorded by their corners at each point (structure `Regions`),
not as separate polygons. No gap found in the paper's text.
