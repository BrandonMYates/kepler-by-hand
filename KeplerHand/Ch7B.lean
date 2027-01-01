module

public import KeplerHand.Ch7B.Clip
public import KeplerHand.Ch7B.Lifts
public import KeplerHand.Ch7B.Scalar

/-! Chapter 7 ("The insertion"), Sections 3 and 4: the exterior face.

* `switch_lo`: `Y ≥ (2.46/2.218)³ - 1 > .36` where the coefficient of the second side vanishes.
* `exteriorFace_of`: `ExteriorFace` from `ScalarPos`, the inequality of Section 4.
* `exteriorFace`: the contract `ExteriorFace`, no hypotheses. -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

/-- monotonicity of the `FL` switch: `(K/λ)³ ≥ (2.46/2.218)³` -/
theorem switch_lo {a b Y : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (s : a + b ≤ 0.26) (Y0 : -1 < Y)
    (h : 2.46 + 0.46 * b ≤ lamFL a b * (1 + Y) ^ (1 / 3 : ℝ)) :
    (2.46 / 2.218) ^ 3 - 1 ≤ Y := by
  have q : 0 < (1 + (a + b) / 2) ^ (1 / 3 : ℝ) := by positivity
  have w : 0 < 1 + Y := by linarith
  have c : 1 + 0.3 * ((a + b) / 2) ≤ (1 + (a + b) / 2) ^ (1 / 3 : ℝ) := by
    refine le_cbrt3 (by positivity) ?_
    set u := (a + b) / 2 with hu
    have u0 : 0 ≤ u := by positivity
    have u1 : u ≤ 0.13 := by rw [hu]; linarith
    nlinarith [mul_nonneg u0 (sub_nonneg.2 u1), mul_nonneg (mul_nonneg u0 u0) (sub_nonneg.2 u1)]
  have L : lamFL a b * 2.46 ≤ 2.218 * (2.46 + 0.46 * b) := by
    unfold lamFL
    rw [div_mul_eq_mul_div, div_le_iff₀ q]
    have := mul_le_mul_of_nonneg_left c (show 0 ≤ 2.218 * (2.46 + 0.46 * b) by positivity)
    nlinarith [mul_nonneg a0 b0, mul_nonneg b0 b0]
  have k : 2.46 / 2.218 ≤ (1 + Y) ^ (1 / 3 : ℝ) := by
    by_contra hn
    push Not at hn
    have l0 := (lam_lt a0 b0 s).1
    have := mul_lt_mul_of_pos_left hn l0
    rw [mul_div_assoc', lt_div_iff₀ (by norm_num)] at this
    nlinarith
  have := pow_le_pow_left₀ (by norm_num) k 3
  rw [← rpow_natCast ((1 + Y) ^ (1 / 3 : ℝ)) 3, ← rpow_mul w.le] at this
  norm_num at this ⊢; linarith

/-- Section 3 -/
theorem exteriorFace_of (V : ScalarPos) : ExteriorFace := by
  refine reduce fun a b c h θ φ r a0 b0 c0 s hh h1 C t1 X p Y1 => ?_
  have h0 : 0 < h := by linarith
  have ac := contactBounds a c a0 (by linarith) c0 (by linarith)
  have ab := contactBounds a b a0 (by linarith) b0 (by linarith)
  have X1 := (contactSmall a c a0 c0 (by linarith)).2
  have Y2 := (contactSmall a b a0 b0 (by linarith)).2
  have m1 := mul_nonneg a0 c0
  have m2 := mul_nonneg a0 b0
  have K := (fl_facts a0 (by linarith) c0 (by linarith)).2.2.2.2
  rw [← X] at ac X1 K
  have e1 : edgeTerm (cubeEdge (2.46 + 0.46 * c) (lamFL a c)) (fun _ => 0) h φ =
      (2.46 + 0.46 * c) * circB h φ := by
    unfold edgeTerm; rw [cubeEdge_eq_min, min_eq_left K, add_zero]
  have X0 := ac.2.2.2.2.1
  have X2 : circT h φ - 0.5 ≤ (a + c) / 2 := by linarith [ac.2.1]
  have Y3 : circT h r - 0.5 ≤ (a + b) / 2 := by linarith [ab.2.1]
  unfold scoreC
  rw [e1]
  rcases le_total (2.46 + 0.46 * b) (lamFL a b * (1 + circT h r) ^ (1 / 3 : ℝ)) with q | q
  · -- the coefficient vanishes
    have Y0 := switch_lo a0 b0 (by linarith) (circT_gt h0 h1 r) q
    have H := (circleFormulas h θ φ r h0 h1 C).2.1 0.63 (by norm_num) hh
    have ab1 (x : ℝ) (hx : circT h x ≤ 1) : |circT h x| ≤ 1 :=
      abs_le.2 ⟨(circT_gt h0 h1 x).le, hx⟩
    obtain ⟨T, -, D, t0, -, -, -⟩ := height63 _ _ _ (ab1 θ (by linarith)) (ab1 φ (by linarith))
      (ab1 r (by linarith)) H
    have D' : 0.18 ≤ gramD (circT h θ) (circT h φ) (circT h r) ∨ 0 ≤ circT h θ := by
      rcases le_total (circT h θ) 0 with g | g
      · left
        have u : 0.37 * 0.37 ≤ (1 - circT h φ) * (1 - circT h r) :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
        have := mul_nonneg (neg_nonneg.2 g) (le_trans (by norm_num) u)
        unfold gramM2 at D; linarith
      · exact Or.inr g
    have key := vanishing a0 b0 c0 T D' (by linarith) t1.le X0 X1 X2
      (le_trans (by norm_num) Y0) (Y1.trans Y2) Y3
    rw [Rstar, ang_circ h0 h1 C, (circleFormulas h θ φ r h0 h1 C).2.2.1,
      (circleFormulas h φ r θ h0 h1 C.rot).2.2.1,
      (circleFormulas h r θ φ h0 h1 C.rot.rot).2.2.1] at key
    have e2 : edgeTerm (cubeEdge (2.46 + 0.46 * b) (lamFL a b)) (fun _ => 0) h r =
        (2.46 + 0.46 * b) * circB h r := by
      unfold edgeTerm; rw [cubeEdge_eq_min, min_eq_left q, add_zero]
    rw [e2]; linarith
  · -- the remaining branch
    have key := remaining V a0 b0 c0 s hh h1 C t1 p X0 X1 X2 (Y1.trans Y2)
    have f (x : ℝ) : (1 + circT h x) ^ (1 / 3 : ℝ) * circB h x = Yh h x := by
      unfold Yh; rw [circT_eq]; ring_nf
    have e2 : edgeTerm (cubeEdge (2.46 + 0.46 * b) (lamFL a b)) (fun _ => 0) h r =
        lamFL a b * Yh h r := by
      unfold edgeTerm; rw [cubeEdge_eq_min, min_eq_right q, add_zero, mul_assoc, f]
    rw [e2, mul_assoc 1.79, f]; linarith

end KeplerHand.Ch7B

/-- Sections 3 and 4: the score of the exterior face is nonnegative. -/
theorem KeplerHand.exteriorFace : KeplerHand.ExteriorFace :=
  KeplerHand.Ch7B.exteriorFace_of KeplerHand.Ch7B.scalarPos
