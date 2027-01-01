module

public import KeplerHand.VolLong.Defs
public import KeplerHand.Numerics

/-! Table at the end of Chapter 23, section 7. The definitions are unfolded to one closed real expression
(squared lengths, `√`, `arccos`, `π`), which `num_bound` compares with the tabulated number by interval
arithmetic in the kernel.

Rows `A₂` with the long edge `x = ℓ_max`; the other long edge is `ℓ₋`, `P`, `ℓ_max` (letters `m`, `P`, `x`).
`cA2G` is the bound for `G`, `cA2T` the one for `G + 0.05 θ`. Units of `10⁻⁶`: more than 2 if both edges
are `P`, more than 27 otherwise. -/

@[expose] public section

open Real
namespace KeplerHand.Vol.Long
set_option maxHeartbeats 2000000

lemma cA2G_xm : 0.000027 < lowA2 0.0138 (ptA2 (2.726 ^ 2) (2.463 ^ 2)) := by
  simp only [lowA2, tanTh, solid, shortBd, dDe, De, th, Ws, ptA2, βA2, rot, Fin.sum_univ_six,
    Pi.sub_apply, Matrix.cons_val]
  num_bound

lemma cA2T_xm : 0.000027 < lowA2 0.07458 (ptA2 (2.726 ^ 2) (2.463 ^ 2))
    + 0.05 * tanTh βA2 (ptA2 (2.726 ^ 2) (2.463 ^ 2)) := by
  simp only [lowA2, tanTh, solid, shortBd, dDe, De, th, Ws, ptA2, βA2, rot, Fin.sum_univ_six,
    Pi.sub_apply, Matrix.cons_val]
  num_bound

lemma cA2G_xP : 0.000027 < lowA2 0.0138 (ptA2 (2.726 ^ 2) (2.52 ^ 2)) := by
  simp only [lowA2, tanTh, solid, shortBd, dDe, De, th, Ws, ptA2, βA2, rot, Fin.sum_univ_six,
    Pi.sub_apply, Matrix.cons_val]
  num_bound

lemma cA2T_xP : 0.000027 < lowA2 0.07458 (ptA2 (2.726 ^ 2) (2.52 ^ 2))
    + 0.05 * tanTh βA2 (ptA2 (2.726 ^ 2) (2.52 ^ 2)) := by
  simp only [lowA2, tanTh, solid, shortBd, dDe, De, th, Ws, ptA2, βA2, rot, Fin.sum_univ_six,
    Pi.sub_apply, Matrix.cons_val]
  num_bound

lemma cA2G_xx : 0.000027 < lowA2 0.0138 (ptA2 (2.726 ^ 2) (2.726 ^ 2)) := by
  simp only [lowA2, tanTh, solid, shortBd, dDe, De, th, Ws, ptA2, βA2, rot, Fin.sum_univ_six,
    Pi.sub_apply, Matrix.cons_val]
  num_bound

lemma cA2T_xx : 0.000027 < lowA2 0.07458 (ptA2 (2.726 ^ 2) (2.726 ^ 2))
    + 0.05 * tanTh βA2 (ptA2 (2.726 ^ 2) (2.726 ^ 2)) := by
  simp only [lowA2, tanTh, solid, shortBd, dDe, De, th, Ws, ptA2, βA2, rot, Fin.sum_univ_six,
    Pi.sub_apply, Matrix.cons_val]
  num_bound

end KeplerHand.Vol.Long
