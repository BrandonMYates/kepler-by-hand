# Section 24.4, "Covering" and "Triangulation" (lines 4852 to 4865; namespace KeplerHand.Shell)
Files: Cons/ShellCover.lean, Cons/ShellTri.lean, Cons/ShellTriPrinted.lean. Nothing is missing.
| Printed | Lean |
|---|---|
| every unit vector has dot > 1/2 with one of the twelve | `shellCovers` |
| quotient (1/2-xy)/sqrt((1-x^2)(1-y^2)), below .48 | `cosine_lt` |
| its derivative in x has the sign of x/2-y | `quot_deriv` |
| the angle exceeds pi/3; at most five dots > m | `near_card` |
| f(t) = (1+t)(t+1/2)^2(t-m); five Legendre coefficients | `f`, `f_expand` |
| sum of f >= 13^2(5123/12000) | `sum_f_ge` |
| f <= 0 on [-1,m]; f <= f(1/2) < .44 | `f_nonpos`, `f_le`, `f_half` |
| at most 24+5 pairs above m; 13f(1)+58(.44); 309101/12000 > 58(.44) | inside `shellCovers`; `margin` |
| supporting planes at h > 1/2 | `IsShellTri.support` |
| triangulated as in 2.1, projected | `shellTriExists`; `Hull.triangulation` with h0 = 1/2 |
| 30 edges, 20 triangles | `card_edges_twelve`, `card_faces_twelve` |
| every contact is an edge; every contact triangle a face | `IsShellTri.contact_edge`, `.contact_face` |
| 2+2x >= 4h^2 (*) | `two_corners` (>=), `two_corners_eq` (equality occurs) |
| 3+2(x+y+z) >= 9h^2 | `three_corners` |
| (eq:shellrange) | `IsShellTri.dot_gt`, `.sum_gt`, `.height`, `.height_gt`; `range_of_corners` |
| two contacts: (1-x)(1+3x) > 0, x > -1/3 | `two_contacts`, `IsShellTri.third_gt` |

(*) Equality can occur. For half of a square of contacts x = 0 and h^2 = 1/2, so both sides are 2. This happens in the cuboctahedron.
The conclusion x > -1/2 is not affected, because h > 1/2.
