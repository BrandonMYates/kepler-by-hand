module

public import KeplerHand.HexHHM.S6Scalar
public import KeplerHand.Contracts.HexHHM
public import KeplerHand.Trig

/-! Chapter 8, Section 6: assembly. `section6 : Section6`. -/

@[expose] public section

open Real Set
namespace KeplerHand.HexHHM

/-- `Σ` of the dot-dependent terms against `L(Q)`, in circle coordinates: the displayed lower bound
for `R` of Section 6 before the last scalar comparison. `q = Q = x + y`. -/
theorem score_lower {a b c x y q : ℝ} (hL : Lifts a b c) (hq : q = x + y)
    (hx : |x| ≤ 0.765) (hy : |y| ≤ 0.765) (hq0 : 0.586 ≤ q) (hq1 : q ≤ 0.70) :
    Lf q + (b + c) * (0.875 - 0.589 / 2 + 0.26 * (circB 0.63 (π / 2 - q) - Astar)
        + 0.25 * Ys (q / 2)) - 0.106 * (b + c) ^ 2
      + a * (1 - 0.72 * Astar - 0.589 + 0.9 * Ys (q / 2) + 0.589 * 1.10 * (b + c)) ≤
    base a b c - 0.325 * contact (1 + b) (1 + c) + KHH b c * circB 0.63 (π / 2 - q)
      + (lamHM b a * Ys x + 0.589 * circT 0.63 x) + (lamHM c a * Ys y + 0.589 * circT 0.63 y) := by
  obtain ⟨ha, hb, hc, hs⟩ := hL
  have hw : q / 2 + |(x - y) / 2| ≤ 0.765 := by
    have h1 := (abs_le.1 hx).2
    have h2 := (abs_le.1 hy).2
    rcases abs_cases ((x - y) / 2) with h | h <;> linarith [h.1]
  have cost := asymmetry_cost (m := q / 2) (w := (x - y) / 2) (l := 2.25 + 0.45 * a) (b := b) (c := c)
    (by linarith) (by linarith) (by linarith) hw (by linarith) (by linarith) hb hc
  rw [show q / 2 + (x - y) / 2 = x by rw [hq]; ring, show q / 2 - (x - y) / 2 = y by rw [hq]; ring]
    at cost
  have k1 := (contactBounds b a hb (by linarith) ha (by linarith)).2.1
  have k2 := (contactBounds c a hc (by linarith) ha (by linarith)).2.1
  unfold base KHH lamHM Lf
  nlinarith

/-- The last scalar comparison: `R ≥ .0072 - .014 a + (.649 - .591 - .106 (.26)) B > 0`. -/
theorem lower_pos {a B q : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hs : a + B ≤ 0.26) (hq : Qb B ≤ q)
    (hq1 : q ≤ 0.70) :
    0 < Lf q + B * (0.875 - 0.589 / 2 + 0.26 * (circB 0.63 (π / 2 - q) - Astar)
        + 0.25 * Ys (q / 2)) - 0.106 * B ^ 2
      + a * (1 - 0.72 * Astar - 0.589 + 0.9 * Ys (q / 2) + 0.589 * 1.10 * B) := by
  have hB1 : B ≤ 0.26 := by linarith
  have q0 : (0.586:ℝ) ≤ Qb B := by linarith [Qb_anti hB1, Qb_end.1]
  have l1 := L_chord hB hB1
  have l2 := Lf_mono ⟨q0, hq.trans hq1⟩ ⟨q0.trans hq, hq1⟩ hq
  have e1 := mul_le_mul_of_nonneg_left (coeff_B (q0.trans hq) hq1).le hB
  have e2 := mul_le_mul_of_nonneg_left (coeff_a hB hB1 hq hq1).le ha
  nlinarith

/-- The `HH` contact is above its switch: `C = 0` there. -/
theorem FHH_contact {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b + c ≤ 0.26) :
    FHH b c (contact (1 + b) (1 + c)) = KHH b c := by
  have k := (contactBounds b c hb (by linarith) hc (by linarith)).1
  unfold FHH
  refine min_eq_left ?_
  have hK : 0 ≤ KHH b c / 2.66 := by unfold KHH; positivity
  have h4 : (KHH b c / 2.66) ^ 4 ≤ 1 + contact (1 + b) (1 + c) := by
    have h1 : (KHH b c / 2.66) ^ 4 ≤ 1.4522 + 1.072 * ((b + c) / 2) := by
      unfold KHH
      have hB : 0 ≤ b + c := by linarith
      generalize b + c = B at *
      have e1 : ((2.92 + 0.26 * B) / 2.66) ^ 2 ≤ 1.20505 + 0.2171 * B := by
        rw [div_pow, div_le_iff₀ (by norm_num)]; nlinarith [mul_nonneg hB (sub_nonneg.2 hs)]
      calc ((2.92 + 0.26 * B) / 2.66) ^ 4 = (((2.92 + 0.26 * B) / 2.66) ^ 2) ^ 2 := by ring
        _ ≤ (1.20505 + 0.2171 * B) ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
        _ ≤ _ := by nlinarith [mul_nonneg hB (sub_nonneg.2 hs)]
    nlinarith [sq_nonneg (b - c), mul_nonneg hb hc]
  have h5 : KHH b c / 2.66 ≤ (1 + contact (1 + b) (1 + c)) ^ (1 / 4 : ℝ) := by
    have := rpow_le_rpow (by positivity) h4 (by norm_num : (0:ℝ) ≤ 1 / 4)
    rwa [← rpow_natCast, ← rpow_mul hK, show ((4:ℕ):ℝ) * (1 / 4) = 1 by norm_num, rpow_one] at this
  rw [div_le_iff₀ (by norm_num)] at h5
  linarith

/-- An active `HM` edge has dot below `.37`. -/
theorem active_dot {a b X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 0.26) (hX : -1 < X)
    (h : Active b a X) : X < 0.37 := by
  unfold Active at h
  have h1 : KHM b a ≤ 1.1106 * lamHM b a := by unfold KHM lamHM; linarith
  have hl : 0 < lamHM b a := by unfold lamHM; positivity
  have h2 : (1 + X) ^ (1 / 3 : ℝ) ≤ 1.1106 := by
    by_contra hh; push Not at hh
    nlinarith
  have h3 := pow_le_pow_left₀ (rpow_nonneg (by linarith) _) h2 3
  rw [← rpow_natCast, ← rpow_mul (by linarith), show (1 / 3 : ℝ) * ((3:ℕ):ℝ) = 1 by norm_num,
    rpow_one] at h3
  norm_num at h3; linarith

/-- `x < .765` for an active coordinate -/
theorem active_coord {x : ℝ} (hx : |x| < π / 2) (h : circT 0.63 x < 0.37) : |x| ≤ 0.765 := by
  by_contra hh; push Not at hh
  have h1 : cos |x| ≤ cos 0.765 :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) hh.le
  rw [cos_abs] at h1
  have h2 : 0 < cos x := cos_pos_of_mem_Ioo (abs_lt.1 hx)
  have h3 := pow_le_pow_left₀ h2.le h1 2
  have h4 : cos (0.765:ℝ) ^ 2 < 0.5222 := by num_bound
  unfold circT at h
  norm_num at *; linarith

/-- On the bottom section the circle has height `.63`. -/
theorem height_eq {h x y z : ℝ} (h0 : 0 < h) (h1 : h < 1) (H : IsComp z x y)
    (e : 2 * 0.63 ^ 2 * ((1 - circT h z) * (1 - circT h x) * (1 - circT h y))
      = (1 - 0.63 ^ 2) * gramD (circT h z) (circT h x) (circT h y)) : h = 0.63 := by
  rw [(circleFormulas h z x y h0 h1 H).1] at e
  have cz := cos_pos_of_abs H.1
  have cx := cos_pos_of_abs H.2.1
  have cy := cos_pos_of_abs H.2.2.1
  have hp : 0 < 1 - h ^ 2 := by nlinarith
  have k : 0 < 16 * (1 - h ^ 2) ^ 2 * (cos z * cos x * cos y) ^ 2 := by positivity
  have e2 : 16 * (1 - h ^ 2) ^ 2 * (cos z * cos x * cos y) ^ 2 * (h ^ 2 - 0.63 ^ 2) = 0 := by
    unfold circT at e
    linear_combination -e
  have e3 := (mul_eq_zero.1 e2).resolve_left k.ne'
  have e4 : (h - 0.63) * (h + 0.63) = 0 := by linear_combination e3
  rcases mul_eq_zero.1 e4 with e | e <;> linarith

theorem section6 : Section6 := by
  intro a b c t X Y hL hF ht aX aY hbot
  obtain ⟨ha, hb, hc, hs⟩ := id hL
  have ct1 := contactSmall b c hb hc (by linarith)
  have lt1 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 0.26) :
      contact (1 + u) (1 + v) < 1 := by linarith [(contactSmall u v hu hv huv).2]
  obtain ⟨h, z, x, y, hh, h1, H, e1, e2, e3⟩ := circleExists 0.63 t X Y (by norm_num) (by norm_num)
    (hF.ht.trans_lt (lt1 hb hc (by linarith))) (hF.hX.trans_lt (lt1 hb ha (by linarith)))
    (hF.hY.trans_lt (lt1 hc ha (by linarith))) hF.height
  have h0 : 0 < h := by linarith
  have he : h = 0.63 := by
    rw [e1, e2, e3] at hbot; exact height_eq h0 h1 H hbot
  subst he
  have s1 := (circleFormulas _ z x y h0 h1 H).2.2.1
  have s2 := (circleFormulas _ x y z h0 h1 H.rot).2.2.1
  have s3 := (circleFormulas _ y z x h0 h1 H.rot.rot).2.2.1
  rw [← e1, ← e2, ← e3] at s1 s2 s3
  have x1 : |x| ≤ 0.765 := active_coord H.2.1 (by
    rw [← e2]; exact active_dot ha hb (by linarith) (by rw [e2]; exact circT_gt h0 h1 x) aX)
  have y1 : |y| ≤ 0.765 := active_coord H.2.2.1 (by
    rw [← e3]; exact active_dot ha hc (by linarith) (by rw [e3]; exact circT_gt h0 h1 y) aY)
  have hz : z = π / 2 - (x + y) := by linarith [H.2.2.2]
  -- the angle `Q = x + y`
  have hsin : cos z = sin (x + y) := by rw [hz, cos_pi_div_two_sub]
  have hsp : 0 < sin (x + y) := hsin ▸ cos_pos_of_abs H.1
  have pi3 := pi_gt_d2
  have qlt : x + y < π / 2 := by linarith [(abs_le.1 x1).2, (abs_le.1 y1).2]
  have qgt : -(π / 2) < x + y := by linarith [(abs_le.1 x1).1, (abs_le.1 y1).1]
  have hsq : sin (x + y) ^ 2 = (1 - t) / (2 * (1 - 0.63 ^ 2)) := by
    rw [e1, ← hsin]; unfold circT; norm_num
  have qeq : x + y = arcsin √((1 - t) / (2 * (1 - 0.63 ^ 2))) := by
    rw [← hsq, sqrt_sq hsp.le, arcsin_sin qgt.le qlt.le]
  have t1 : t ≤ 0.5 + (b + c) / 2 := by rw [ht]; nlinarith [ct1.1, mul_nonneg hb hc]
  have t0 : 0.5 ≤ t := by
    rw [ht]; exact (contactBounds b c hb (by linarith) hc (by linarith)).2.2.2.2.1
  have q1 : Qb (b + c) ≤ x + y := by
    rw [qeq]; unfold Qb
    refine monotone_arcsin (sqrt_le_sqrt ?_)
    norm_num; linarith
  have q2 : x + y ≤ Qb 0 := by
    rw [qeq]; unfold Qb
    refine monotone_arcsin (sqrt_le_sqrt ?_)
    norm_num; linarith
  have q3 : x + y ≤ 0.70 := by linarith [Qb_zero.2]
  have q4 : 0.586 ≤ x + y := by
    linarith [Qb_end.1, Qb_anti (show b + c ≤ 0.26 by linarith)]
  have low := score_lower hL rfl x1 y1 q4 q3
  have fin := lower_pos ha (by linarith : 0 ≤ b + c) (by linarith) q1 q3
  have f1 : FHH b c t = KHH b c := by rw [ht]; exact FHH_contact hb hc (by linarith)
  have f2 : FHM b a X * sgnAng X Y t = lamHM b a * Ys x := by
    unfold FHM
    rw [min_eq_right aX, s2, e2, circT_eq]; unfold Ys
    rw [show 1 + (2 * circS 0.63 x - 1) = 2 * circS 0.63 x by ring]; ring
  have f3 : FHM c a Y * sgnAng Y t X = lamHM c a * Ys y := by
    unfold FHM
    rw [min_eq_right aY, s3, e3, circT_eq]; unfold Ys
    rw [show 1 + (2 * circS 0.63 y - 1) = 2 * circS 0.63 y by ring]; ring
  unfold score
  rw [f1, f2, f3, s1, hz]
  rw [← ht, ← e2, ← e3] at low
  linarith

end KeplerHand.HexHHM
