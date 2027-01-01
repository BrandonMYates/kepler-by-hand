module

public import KeplerHand.VolLong.Defs
public import KeplerHand.Numerics

/-! Table at the end of Chapter 23, section 7. The definitions are unfolded to one closed real expression
(squared lengths, `√`, `arccos`, `π`), which `num_bound` compares with the tabulated number by interval
arithmetic in the kernel.

Row `A₃`, one corner (long edges meet in `A`): more than 3260, in units of `10⁻⁶`.
`cStar` is the base point, `cStar_j` the corner with squared length number `j` (order `AC AB BC AD CD BD`)
increased. All six are computed, without using the symmetry. -/

@[expose] public section

open Real
namespace KeplerHand.Vol.Long
set_option maxHeartbeats 2000000

lemma cStar : 0.003260 < lowStar βStar := by
  simp only [lowStar, cornerStar, budStar, massStar, solid, shortBd, dDe, De, th, Ws, βStar, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `AC` increased -/
lemma cStar_0 : 0.003260 < lowStar (cornerStar 0) := by
  simp only [lowStar, cornerStar, budStar, massStar, solid, shortBd, dDe, De, th, Ws, βStar, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `AB` increased -/
lemma cStar_1 : 0.003260 < lowStar (cornerStar 1) := by
  simp only [lowStar, cornerStar, budStar, massStar, solid, shortBd, dDe, De, th, Ws, βStar, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `BC` increased -/
lemma cStar_2 : 0.003260 < lowStar (cornerStar 2) := by
  simp only [lowStar, cornerStar, budStar, massStar, solid, shortBd, dDe, De, th, Ws, βStar, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `AD` increased -/
lemma cStar_3 : 0.003260 < lowStar (cornerStar 3) := by
  simp only [lowStar, cornerStar, budStar, massStar, solid, shortBd, dDe, De, th, Ws, βStar, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `CD` increased -/
lemma cStar_4 : 0.003260 < lowStar (cornerStar 4) := by
  simp only [lowStar, cornerStar, budStar, massStar, solid, shortBd, dDe, De, th, Ws, βStar, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `BD` increased -/
lemma cStar_5 : 0.003260 < lowStar (cornerStar 5) := by
  simp only [lowStar, cornerStar, budStar, massStar, solid, shortBd, dDe, De, th, Ws, βStar, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- Row `A₃`, one corner (long edges meet in `A`): more than 3260. -/
theorem cornersStar : CornersStar := by
  refine ⟨cStar, fun j => ?_⟩
  fin_cases j
  · exact cStar_0
  · exact cStar_1
  · exact cStar_2
  · exact cStar_3
  · exact cStar_4
  · exact cStar_5

end KeplerHand.Vol.Long
