module

public import KeplerHand.Contracts.Ch2Loc

/-! Chapter 2, sections 5 to 7: bounds used for (17). `cube_lo`, `cube_hi` are the one-sided bounds
`1 + G(w)` for the cube root, `ref_pos` and `ref_skew` the bounds (9) on `v`, `x` and `q_*`. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2

lemma cube_id {z : ℝ} (hz : 0 ≤ z) : (z ^ (1/3 : ℝ)) ^ 3 = z := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num

lemma cube_lo {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 0.316) :
    1 + (1/3*w - 1/9*w^2) ≤ (1 + w) ^ (1/3 : ℝ) := by
  have h := cube_id (z := 1 + w) (by linarith)
  have hn : 0 ≤ (1 + w) ^ (1/3 : ℝ) := by positivity
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hn ?_
  rw [h]
  nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6,
    mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1), mul_nonneg (pow_nonneg h0 4) (sub_nonneg.2 h1)]

lemma cube_hi {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 0.316) :
    (1 + w) ^ (1/3 : ℝ) ≤ 1 + (1/3*w - 93/1000*w^2) := by
  have h := cube_id (z := 1 + w) (by linarith)
  have hn : 0 ≤ 1 + (1/3*w - 93/1000*w^2) := by nlinarith
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hn ?_
  rw [h]
  have key : 0 ≤ 1/3 - 3*(93/1000) + (1/27 - 2*(93/1000))*w + (3*(93/1000)^2 - 93/1000/3)*w^2
      + (93/1000)^2*w^3 - (93/1000)^3*w^4 := by
    nlinarith [pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1),
      mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg w]
  nlinarith [mul_nonneg (sq_nonneg w) key]

/-- the reference position -/
lemma ref_pos {a b c : ℝ} (h : Lifts a b c) :
    0 ≤ ct c a + ct a b - 1 ∧
    ct c a + ct a b - 1 ≤ a + (b+c)/2 - 11/5*a*((b+c)/2) ∧
    a + (b+c)/2 - 11/5*a*((b+c)/2) ≤ 0.316 := by
  obtain ⟨ha, ha1, hb, hb1, hc, hc1, hs⟩ := h
  have up : ∀ s t : ℝ, 0 ≤ s → s ≤ 0.26 → 0 ≤ t → t ≤ 0.26 →
      ct s t ≤ 1/2 + (s+t)/2 - 11/10*s*t := by
    intro s t hs hs1 ht ht1
    unfold ct contact
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs ht) (sub_nonneg.2 hs1),
      mul_nonneg (mul_nonneg hs ht) (sub_nonneg.2 ht1),
      mul_nonneg (mul_nonneg hs ht) (mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1))]
  have lo : ∀ s t : ℝ, 0 ≤ s → s ≤ 0.26 → 0 ≤ t → t ≤ 0.26 →
      1/2 + (s+t)/2 - 3/2*s*t ≤ ct s t := by
    intro s t hs hs1 ht ht1
    unfold ct contact
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs ht) hs,
      mul_nonneg (mul_nonneg hs ht) ht, mul_nonneg (mul_nonneg hs ht) (mul_nonneg hs ht)]
  have u1 := up c a hc hc1 ha ha1
  have u2 := up a b ha ha1 hb hb1
  have l1 := lo c a hc hc1 ha ha1
  have l2 := lo a b ha ha1 hb hb1
  refine ⟨?_, by linarith, ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hb1), mul_nonneg ha (sub_nonneg.2 hc1)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 0.52 - a - b - c) (by linarith : 0 ≤ 1 - 11/5*a),
      mul_nonneg ha (sub_nonneg.2 ha1)]

/-- the skew parameter `q_*` -/
lemma ref_skew {a b c : ℝ} (h : Lifts a b c) :
    ∃ s : ℝ, (ct a b - ct c a) / (1 - (ct c a + ct a b - 1)) = (b - c) * s ∧ 0 ≤ s ∧
      s * (1 - (b+c)/2) ≤ 1/2 ∧ (1 - 3*a)/2 ≤ s * (1 - (b+c)/2) := by
  obtain ⟨v0, v1, v2⟩ := ref_pos h
  obtain ⟨ha, ha1, hb, hb1, hc, hc1, hs⟩ := h
  set v := ct c a + ct a b - 1 with hv
  have hv1 : 0 < 1 - v := by linarith
  set g := (2*a + a^2)/((1+b)*(1+c)) with hg
  have g0 : 0 ≤ g := by positivity
  have g1 : g ≤ 2*a + a^2 := by
    rw [hg]; apply div_le_self (by positivity); nlinarith [mul_nonneg hb hc]
  have hd : ct a b - ct c a = (b - c) * ((1 - g)/(2*(1+a))) := by
    rw [hg]; unfold ct contact; field_simp; ring
  have hv3 : (b+c)/2 ≤ v := by
    have lo : ∀ s t : ℝ, 0 ≤ s → s ≤ 0.26 → 0 ≤ t → t ≤ 0.26 →
        1/2 + (s+t)/2 - 3/2*s*t ≤ ct s t := by
      intro s t hs hs1 ht ht1
      unfold ct contact
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs ht) hs,
        mul_nonneg (mul_nonneg hs ht) ht, mul_nonneg (mul_nonneg hs ht) (mul_nonneg hs ht)]
    have l1 := lo c a hc hc1 ha ha1
    have l2 := lo a b ha ha1 hb hb1
    nlinarith [mul_nonneg ha (sub_nonneg.2 hb1), mul_nonneg ha (sub_nonneg.2 hc1)]
  have hy : 0 < 1 - (b+c)/2 := by linarith
  have g2 : 0 ≤ 1 - g := by nlinarith
  refine ⟨(1 - g)/(2*(1+a))/(1 - v), by rw [hd]; ring, by positivity, ?_, ?_⟩
  · rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have g3 : 1.25*a ≤ g := by
      rw [hg, le_div_iff₀ (by positivity)]
      have : (1+b)*(1+c) ≤ 1.6 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this ha]
    have e1 := mul_nonneg (sub_nonneg.2 g3) hy.le
    have e2 := mul_nonneg (by linarith : 0 ≤ 1 + a) (sub_nonneg.2 v1)
    nlinarith [mul_nonneg ha (by linarith : 0 ≤ (b+c)/2), mul_nonneg ha (sub_nonneg.2 ha1),
      mul_nonneg (mul_nonneg ha ha) (by linarith : 0 ≤ (b+c)/2),
      mul_nonneg ha (by linarith : 0 ≤ 0.26 - (b+c)/2)]
  · rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have e1 : (1 - 3*a)*(1+a) ≤ 1 - g := by nlinarith
    have e2 : 0 ≤ (1 - 3*a)*(1+a) := by nlinarith
    nlinarith [mul_le_mul e1 (by linarith : 1 - v ≤ 1 - (b+c)/2) hv1.le g2]

end KeplerHand.Ch2C
