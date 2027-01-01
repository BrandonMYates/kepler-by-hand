# Section 24, Theorem 24.1: "Six long edges", "The quadrilaterals are squares", the theorem
Files Cons/ShellReturn, ShellTurn, ShellDart, ShellEuler, ShellWalks, ShellSix (namespace KeplerHand.Shell.W), ShellSixMarked, ShellTheorem (KeplerHand.Shell).

| Printed | Lean |
|---|---|
| Theorem 24.1 | `shellTheorem : Cons.ShellTheorem`; the four contacts at a point: `shellAround` |
| "Hence k = 6" | `shell_six` |
| 24 contacts, four at every point | `card_contacts` (48 ordered), `card_at` |
| the walks, turning into the next arc on a fixed side | `step`, `nx`, `Orb`, `wk` |
| at least 24 - 12 + 2 = 14 walks | `walks_ge` (other route, see DIFFERENCES.md) |
| lengths add to 48 and are at least three | `walk_data`, `per_ge` |
| a gap A lies on a walk of length three; such a walk turns only through A | `per_three` |
| f_k, t, r, x_i | `fk`, `fk 3`, `rr`, `xn` |
| (eq:shellwalks) t = 4f - 48 + r >= 8 + r, x_3 - x_1 = 3t - 24 >= 3r | `shellwalks` |
| a point with three triangles has one more gap, equal to C | `four_count`, `at_point` |
| not on a walk of length four; the diagonals are not contacts; angles below 2.17 | `walk_data` (sixth part), `quad_of_four` |
| cos C = -23/27, sin C = 10 sqrt2/27; the two displayed formulas | `cos_gapC`, `sin_gapC`, `marked_c`, `marked_d` |
| -7/18, -47/81, 233/1458; two arcs give at least -1/2 | `one_marked`, `two_marked`, `three_marked`, `two_arcs` |
| length five, length six, length k >= 7 | `walk_five`, `walk_six`, `marks_five`, `marks_six`, `marks_lt` |
| r = 0, no marked corner, x_3 = x_1 = 0, t = 8, f = 14, six walks of length four | `count_all` |
| every point has two triangles and two quadrilaterals | `count` |
| the contact graph is connected | `contacts_connected` |
| 12(2 pi) - 24A = 24B, the sum of the quadrilateral angles | `quad_total` |
| the sum for one quadrilateral is at most 4B - .06x^2 | `quad_four` (`two_gaps` for two corners) |
| all diagonal dot products vanish, all angles equal B | `squares` |

Missing: nothing found. Euler's formula for a component of the contact graph is not stated on its own.
