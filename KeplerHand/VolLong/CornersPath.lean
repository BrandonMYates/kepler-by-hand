module

public import KeplerHand.VolLong.Defs
public import KeplerHand.Numerics

/-! Table at the end of Chapter 23, section 7. The definitions are unfolded to one closed real expression
(squared lengths, `√`, `arccos`, `π`), which `num_bound` compares with the tabulated number by interval
arithmetic in the kernel.

Row `A₃`, path `A B C D`: more than 23, in units of `10⁻⁶`.
`cPath` is the base point, `cPath_j` the corner with squared length number `j` (order `AC AB BC AD CD BD`)
increased. All six are computed, without using the symmetry. -/

@[expose] public section

open Real
namespace KeplerHand.Vol.Long
set_option maxHeartbeats 2000000

lemma cPath : 0.000023 < lowPath βPath := by
  simp only [lowPath, cornerPath, budPath, massPath, solid, shortBd, dDe, De, th, Ws, βPath, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `AC` increased -/
lemma cPath_0 : 0.000023 < lowPath (cornerPath 0) := by
  simp only [lowPath, cornerPath, budPath, massPath, solid, shortBd, dDe, De, th, Ws, βPath, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `AB` increased -/
lemma cPath_1 : 0.000023 < lowPath (cornerPath 1) := by
  simp only [lowPath, cornerPath, budPath, massPath, solid, shortBd, dDe, De, th, Ws, βPath, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `BC` increased -/
lemma cPath_2 : 0.000023 < lowPath (cornerPath 2) := by
  simp only [lowPath, cornerPath, budPath, massPath, solid, shortBd, dDe, De, th, Ws, βPath, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `AD` increased -/
lemma cPath_3 : 0.000023 < lowPath (cornerPath 3) := by
  simp only [lowPath, cornerPath, budPath, massPath, solid, shortBd, dDe, De, th, Ws, βPath, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `CD` increased -/
lemma cPath_4 : 0.000023 < lowPath (cornerPath 4) := by
  simp only [lowPath, cornerPath, budPath, massPath, solid, shortBd, dDe, De, th, Ws, βPath, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- `BD` increased -/
lemma cPath_5 : 0.000023 < lowPath (cornerPath 5) := by
  simp only [lowPath, cornerPath, budPath, massPath, solid, shortBd, dDe, De, th, Ws, βPath, rot,
    Fin.sum_univ_six, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Matrix.cons_val, Fin.reduceEq,
    ite_true, ite_false]
  num_bound

/-- Row `A₃`, path `A B C D`: more than 23. -/
theorem cornersPath : CornersPath := by
  refine ⟨cPath, fun j => ?_⟩
  fin_cases j
  · exact cPath_0
  · exact cPath_1
  · exact cPath_2
  · exact cPath_3
  · exact cPath_4
  · exact cPath_5

end KeplerHand.Vol.Long
