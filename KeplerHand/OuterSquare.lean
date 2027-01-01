module

public import KeplerHand.OuterSquare.Match
public import KeplerHand.OuterSquare.Paper

/-! Chapter 15 (`OuterSquare.tex`): the score is nonnegative on the outer square. The numerical
part is in `OuterSquare/Data.lean` and `OuterSquare/Paper.lean`, the interpolation in `OuterSquare/Core.lean`. -/

@[expose] public section

namespace KeplerHand
namespace OuterSq
open Ch9

/-- The third credit is zero. -/
theorem del3 (s r u : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ mm) (r0 : 0 ≤ r) (r1 : r ≤ mm) (u0 : 0 ≤ u) :
    ang ((1+u)/2) (11/27 - s) (11/27 - r) ≤ Astar := by
  unfold mm at s1 r1
  unfold ang Astar
  apply Real.arccos_le_arccos
  set t := 11/27 - s with ht
  set v := 11/27 - r with hv
  have t1 : t ≤ 11/27 := by linarith
  have t2 : -(207/1000) ≤ t := by linarith
  have v1 : v ≤ 11/27 := by linarith
  have v2 : -(207/1000) ≤ v := by linarith
  have ht2 : 0 < 1 - t^2 := by nlinarith
  have hv2 : 0 < 1 - v^2 := by nlinarith
  have hp : 0 < Real.sqrt (1 - t^2) * Real.sqrt (1 - v^2) :=
    mul_pos (Real.sqrt_pos.2 ht2) (Real.sqrt_pos.2 hv2)
  have hle : Real.sqrt (1 - t^2) * Real.sqrt (1 - v^2) ≤ 1 - t*v := by
    nlinarith [sq_nonneg (Real.sqrt (1 - t^2) - Real.sqrt (1 - v^2)), Real.sq_sqrt ht2.le,
      Real.sq_sqrt hv2.le, sq_nonneg (t - v)]
  have htv : t*v ≤ 1/4 := by nlinarith
  rw [div_le_div_iff₀ (by norm_num) hp]
  linarith

theorem score_ge (F : Face) (p : SqP ℝ) (h : Match F p) (s r u : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ mm)
    (r0 : 0 ≤ r) (r1 : r ≤ mm) (u0 : 0 ≤ u) (u1 : u ≤ 0.26) (hG : 0 ≤ Ggap) :
    Rstar p u s r ≤ score F (sqDots (s+5/54) (r+5/54) u) (sqLift u) := by
  have hd3 := del3 s r u s0 s1 r0 r1 u0
  have e1 : (0.5:ℝ) - (s+5/54) = 11/27 - s := by norm_num; ring
  have e2 : (0.5:ℝ) - (r+5/54) = 11/27 - r := by norm_num; ring
  have hg1 : 0 ≤ F.g 0 - F.m 0*u := by nlinarith [h.m0, h.g0]
  have p1 : Ch9.pos ((0.5:ℝ) - (11/27 - s) - 5/54) = s := by
    unfold Ch9.pos; rw [show (0.5:ℝ) - (11/27 - s) - 5/54 = s by norm_num; ring]; exact max_eq_left s0
  have p2 : Ch9.pos ((0.5:ℝ) - (11/27 - r) - 5/54) = r := by
    unfold Ch9.pos; rw [show (0.5:ℝ) - (11/27 - r) - 5/54 = r by norm_num; ring]; exact max_eq_left r0
  have p3 : Ch9.pos ((0.5:ℝ) - (1+u)/2 - 5/54) = 0 := by
    unfold Ch9.pos; exact max_eq_right (by norm_num; linarith)
  have p4 : Ch9.pos ((0.5:ℝ) - (11/27 - r)) = r + 5/54 := by
    unfold Ch9.pos; rw [show (0.5:ℝ) - (11/27 - r) = r + 5/54 by norm_num; ring]
    exact max_eq_left (by linarith)
  have p5 : Ch9.pos ((1+u)/2 - (0.5:ℝ)) = u/2 := by
    unfold Ch9.pos; rw [show (1+u)/2 - (0.5:ℝ) = u/2 by norm_num; ring]
    exact max_eq_left (by linarith)
  have p6 : Ch9.pos (ang ((1+u)/2) (11/27 - s) (11/27 - r) - Astar) = 0 := by
    unfold Ch9.pos; exact max_eq_right (by linarith)
  have p7 : Ch9.pos ((0.5:ℝ) - (1+u)/2) = 0 := by
    unfold Ch9.pos; exact max_eq_right (by norm_num; linarith)
  have p8 : Ch9.pos (11/27 - r - (0.5:ℝ)) = 0 := by
    unfold Ch9.pos; exact max_eq_right (by norm_num; linarith)
  have hM : Real.sqrt (2*((1-(11/27-s))*(1-(11/27-r))*(1-(1+u)/2))) = MixedSquare.MM u s r := by
    unfold MixedSquare.MM; congr 1; ring
  have b1 := mul_le_mul_of_nonneg_left
    (min_le_left Ggap (Ch9.pos (ang (11/27 - s) (11/27 - r) ((1+u)/2) - Astar))) hg1
  have b2 := mul_le_mul_of_nonneg_left
    (min_le_left Ggap (Ch9.pos (ang (11/27 - r) ((1+u)/2) (11/27 - s) - Astar))) h.g1'
  have b3 : min Ggap 0 = 0 := min_eq_right hG
  unfold score scoreWith Rstar MixedSquare.mixR
  rw [Fin.sum_univ_three]
  simp only [del, edgeT, Ch9.trans, sqDots, sqLift, Fin.isValue, Matrix.cons_val, Fin.reduceAdd,
    zero_add, e1, e2, p1, p2, p3, p4, p5, p6, p7, p8, b3, hM]
  rw [← h.c, ← h.P, ← h.w1, ← h.w2, ← h.w3, ← h.s1, ← h.g1, ← h.g2, ← h.m1, ← h.A1, ← h.A2,
    ← h.D1, ← h.D2, ← h.D3, ← h.E1, ← h.E2, ← h.H1, ← h.H2, ← h.L2, ← h.N]
  rw [show 1 + (11/27 - s) - (11/27 - r) - (1+u)/2 = (1-u)/2 + r - s by ring,
    show 1 + (11/27 - r) - (1+u)/2 - (11/27 - s) = (1-u)/2 + s - r by ring]
  rw [← sub_nonneg] at b1 b2 ⊢
  refine (add_nonneg b1 b2).trans_eq ?_
  ring

theorem outerSquareNonneg (hT : AxisTable) (hS : AxisStart) (hL : LiftTable)
    (hM : MixedSquare.MixedSquareBound) (hG : GgapBounds) : OuterSquareNonneg := by
  intro a b c x y u hf u0 u1 x0 x1 y0 y1
  have hm : (mm:ℝ) = 0.707 - 5/54 := by unfold mm; norm_num
  have h1 := Rstar_nonneg hT hS hL hM hG _ (good_par a b c hf).toReal u (x-5/54) (y-5/54) u0 u1
    (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 := score_ge (face a b c) _ (match_par a b c hf) (x-5/54) (y-5/54) u
    (by linarith) (by linarith) (by linarith) (by linarith) u0 u1
    (by have := hG.1; norm_num at this; linarith)
  rw [sub_add_cancel, sub_add_cancel] at h2
  exact h1.trans h2

end OuterSq
end KeplerHand
