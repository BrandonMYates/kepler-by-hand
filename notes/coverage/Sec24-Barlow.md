# Section 24, "Twelve contacts at every ball" (Theorem 24.2). Files Cons/BarlowGeo, Cons/Barlow, Cons/BarlowPrinted
Namespace KeplerHand.Cons.Barlow. `barlow_of_shell : ThirteenBound → ShellTheorem → BarlowTheorem`; three standard axioms.
With Theorem 24.1 put in: `barlow_final : ThirteenBound → BarlowTheorem` (Cons/BarlowFinal.lean); `main_thirteenBound` in Main.lean supplies the rest.

| Printed | Lean |
|---|---|
| Definition of a Barlow packing | `IsBarlow` (Contracts/Cons.lean) |
| Theorem 24.2 | `BarlowTheorem`; proved in `barlowTheorem`, `barlow_of_shell` |
| Corollary 24.1 (b) applied to the neighbors | `cor1b`, used in `bonds` |
| dot products 1/2 or below 1 - 1.26^2/2 < .207 | `half_inner`, `bonds` (IsShell), `printed_dot` |
| exactly four centers at distance 2 from both v and w | `Around`, `bonds` |
| circle of radius √3 about the midpoint, in the perpendicular plane | `on_circle` |
| two gaps A and two gaps B, in some order | `Around.gaps`; dots of the gaps: `gap_dots` |
| chord 2√3 sin(θ/2) equals 2 at θ = A, and only there | `chord_eq` |
| two of the four touch exactly when separated by one gap A | `Around.gaps` |
| a cap: at most one on each side, above the centroid at height √(8/3) | `Cap`, `cap_pos` |
| A + B = π: the opposite position is the reflection of the third corner | `opp_iff`, `gap_dots`, `Around.gaps` |
| two caps, reflected triangle present and without caps; and conversely | `reflect_caps` |
| alternating gaps: the reflected corner is again a center | `reflect_alt` |
| repeated reflection gives the whole lattice | `lattice_of_reflect`, `exists_layer` |
| 2A < π < 3A, 2B > π | `semicircle` |
| exactly one of the two triangles on an edge has a cap on a given side | `one_cap` |
| the capped triangles are those of one orientation; next layer | `next_layer` |
| this continues in both directions | `exists_seq`, `barlow_of_bonds` |
| ½√(8/3), 2/√3, √(2/3 + 4/3) = √2 | `covering_radius`, `stack_near`, `lattice_near` |
| no room for further centers | end of `barlow_of_bonds` |
| Figure `fig:shell`, right half: positions 70.53, 180, 250.53 and 289.47 degrees | `figure_angles` |

Missing: nothing. The left half of `fig:shell` (pentagon) belongs to "Seven long edges".

Presentation differences, same argument:
- Gaps are carried by the dot products (1/2, 0, -1/2, -1/3) and by "opposite centers add to v + w", not by angles. The angles are in BarlowPrinted.
- `one_cap`: with gaps A, A the two caps are on the two sides, with alternating gaps the two caps are reflections of each other. This replaces
  "the semicircle consists of one gap A and one gap B". That both triangles cannot have a cap on the same side follows from their distance 2/√3 < 2.
