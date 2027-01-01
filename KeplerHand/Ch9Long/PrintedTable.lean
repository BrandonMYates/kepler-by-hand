module

public import KeplerHand.Ch9Long.Deriv
public import KeplerHand.Ch9Long.Data
public import KeplerHand.Numerics.Tactic

/-! Chapter 9, section 9, Table 1: the other half of "rounded down in millionths". `High F c` says that the four
functionals `L, I, J, R` of `F` are below `c`; here `c` is the printed entry plus one millionth. With `lowIi` in
TableA/B/C every printed entry is the exact value rounded down. Nothing depends on this file. -/

@[expose] public section

namespace KeplerHand.Ch9.LongPrinted
open KeplerHand.Long KeplerHand.Ch9.LongCheck
set_option linter.all false

def High (F : ℝ → ℝ) (c : Fin 4 → ℝ) : Prop := ∃ d, HasDerivAt F d (1 / 2) ∧ F 0 < c 0 ∧
  4 * (F (1 / 2) - d / 2) - 2 * F 0 + F 1 < 3 * c 1 ∧
  4 * (F (1 / 2) + d / 2) - 2 * F 1 + F 0 < 3 * c 2 ∧ F 1 < c 3

theorem high00 : High (dev 0 0 0) ![(128389) / 1000000, (403016) / 1000000, (646839) / 1000000, (971049) / 1000000] := by
  refine ⟨_, dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high01 : High (dev 1 0 0) ![(-44165) / 1000000, (-144676) / 1000000, (-241479) / 1000000, (-437915) / 1000000] := by
  refine ⟨_, dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high02 : High (dev 2 0 0) ![(-44165) / 1000000, (-144676) / 1000000, (-241479) / 1000000, (-437915) / 1000000] := by
  refine ⟨_, dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high10 : High (dev 0 1 0) ![(202003) / 1000000, (466024) / 1000000, (704314) / 1000000, (1032711) / 1000000] := by
  refine ⟨_, dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high11 : High (dev 1 1 0) ![(-229418) / 1000000, (-309749) / 1000000, (-399014) / 1000000, (-585600) / 1000000] := by
  refine ⟨_, dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high12 : High (dev 2 1 0) ![(-10376) / 1000000, (-147122) / 1000000, (-270011) / 1000000, (-495739) / 1000000] := by
  refine ⟨_, dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high20 : High (dev 0 0 1) ![(322414) / 1000000, (572444) / 1000000, (801140) / 1000000, (1141875) / 1000000] := by
  refine ⟨_, dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high21 : High (dev 1 0 1) ![(-214521) / 1000000, (-328817) / 1000000, (-440210) / 1000000, (-660183) / 1000000] := by
  refine ⟨_, dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high22 : High (dev 2 0 1) ![(-214521) / 1000000, (-328817) / 1000000, (-440210) / 1000000, (-660183) / 1000000] := by
  refine ⟨_, dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high30 : High (fun f => dev 0 0 0 f + mixInc 0 0.065 0 0 f) ![(163407) / 1000000, (430410) / 1000000, (670251) / 1000000, (991989) / 1000000] := by
  refine ⟨_, (dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix0_deriv _ _ _ _ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high31 : High (fun f => dev 1 0 0 f + mixInc 1 0.065 1.5 0 f) ![(-132806) / 1000000, (-222062) / 1000000, (-315576) / 1000000, (-505380) / 1000000] := by
  refine ⟨_, (dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix1_deriv _ _ _ _ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high32 : High (fun f => dev 2 0 0 f + mixInc 1 0.065 (-0.5) 1 f) ![(-25561) / 1000000, (-144008) / 1000000, (-253397) / 1000000, (-461378) / 1000000] := by
  refine ⟨_, (dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix1_deriv _ _ _ _ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high40 : High (fun f => dev 0 0 0 f + mixInc 0 0.13 0 0 f) ![(198426) / 1000000, (457803) / 1000000, (693663) / 1000000, (1012930) / 1000000] := by
  refine ⟨_, (dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix0_deriv _ _ _ _ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high41 : High (fun f => dev 1 0 0 f + mixInc 1 0.13 0.5 0.5 f) ![(-114202) / 1000000, (-221394) / 1000000, (-327494) / 1000000, (-528843) / 1000000] := by
  refine ⟨_, (dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix1_deriv _ _ _ _ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high42 : High (fun f => dev 2 0 0 f + mixInc 1 0.13 0.5 0.5 f) ![(-114202) / 1000000, (-221394) / 1000000, (-327494) / 1000000, (-528843) / 1000000] := by
  refine ⟨_, (dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix1_deriv _ _ _ _ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem high03 : High (edgeU 0 0) ![(1) / 1000000, (-7908) / 1000000, (-60607) / 1000000, (89787) / 1000000] := by
  refine ⟨_, edgeU_deriv _ _ _ ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num

theorem high13 : High (fun f => √(1 - (0.13 / 0.87) ^ 2) * edgeU 1 0 f + 0.13 ^ 2 / 2 * edgeU 0 0 f) ![(1) / 1000000, (-5348) / 1000000, (-34679) / 1000000, (103377) / 1000000] := by
  refine ⟨_, ((edgeU_deriv _ _ _ ?_).const_mul _).add ((edgeU_deriv _ _ _ ?_).const_mul _), ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num

theorem high23 : High (edgeU 0 1) ![(1) / 1000000, (-3270) / 1000000, (-12554) / 1000000, (109751) / 1000000] := by
  refine ⟨_, edgeU_deriv _ _ _ ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num

theorem high33 : High (edgeMix 0.065) ![(1) / 1000000, (-6434) / 1000000, (-46232) / 1000000, (97540) / 1000000] := by
  refine ⟨_, edgeMix_deriv _ _ ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num

theorem high43 : High (edgeMix 0.13) ![(1) / 1000000, (-4960) / 1000000, (-31857) / 1000000, (105293) / 1000000] := by
  refine ⟨_, edgeMix_deriv _ _ ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num


end KeplerHand.Ch9.LongPrinted
