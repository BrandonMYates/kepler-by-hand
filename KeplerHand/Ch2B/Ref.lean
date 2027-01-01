module

public import KeplerHand.Contracts.Ch2B

/-! (9) of Chapter 2: the reference position. -/

@[expose] public section

namespace KeplerHand.Ch2B
open KeplerHand.Ch2

theorem ct_expand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ct a b = 0.5 + (a + b) / 2 - (3 + a + b) / (2 * (1 + a) * (1 + b)) * (a * b) := by
  have h1 : (1 + a) ≠ 0 := by positivity
  have h2 : (1 + b) ≠ 0 := by positivity
  unfold ct contact; field_simp; ring

theorem ct_lo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0.5 + (a + b) / 2 - 1.5 * (a * b) ≤ ct a b := by
  rw [ct_expand ha hb]
  have : (3 + a + b) / (2 * (1 + a) * (1 + b)) ≤ 1.5 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg ha hb]
  have := mul_le_mul_of_nonneg_right this (mul_nonneg ha hb)
  linarith

theorem ct_hi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 0.26) (hb' : b ≤ 0.26) :
    ct a b ≤ 0.5 + (a + b) / 2 - 1.1 * (a * b) := by
  rw [ct_expand ha hb]
  have : 1.1 ≤ (3 + a + b) / (2 * (1 + a) * (1 + b)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg ha hb, mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb')]
  have := mul_le_mul_of_nonneg_right this (mul_nonneg ha hb)
  linarith

theorem ct_lin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 0.26) (hb' : b ≤ 0.26) :
    ct a b ≤ 0.63 + 0.216 * a := by
  unfold ct contact
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha hb, mul_nonneg ha (sub_nonneg.2 hb'), mul_nonneg ha (sub_nonneg.2 ha'),
    mul_nonneg hb (sub_nonneg.2 hb'), mul_nonneg (mul_nonneg ha (sub_nonneg.2 ha')) hb,
    mul_nonneg (mul_nonneg ha (sub_nonneg.2 ha')) (sub_nonneg.2 hb')]

/-- the multiplier in `d` -/
noncomputable def gg (a b c : ℝ) : ℝ := (1 - (2 * a + a ^ 2) / ((1 + b) * (1 + c))) / (1 + a)

theorem dd_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ct a b - ct c a = (b - c) / 2 * gg a b c := by
  have h1 : (1 + a) ≠ 0 := by positivity
  have h2 : (1 + b) ≠ 0 := by positivity
  have h3 : (1 + c) ≠ 0 := by positivity
  unfold ct contact gg; field_simp; ring

theorem gg_hi {a b c : ℝ} (h : Lifts a b c) : gg a b c ≤ 1 - 1.7 * a := by
  obtain ⟨ha, ha', hb, hb', hc, hc', hs⟩ := h
  unfold gg
  have h1 : (1 + b) * (1 + c) ≤ 1.5876 := by nlinarith
  have h2 : (2 * a + a ^ 2) / 1.5876 ≤ (2 * a + a ^ 2) / ((1 + b) * (1 + c)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h1
  rw [div_le_iff₀ (by positivity)]
  have h3 : (2 * a + a ^ 2) / 1.5876 = (2 * a + a ^ 2) * (1 / 1.5876) := by ring
  have h4 : (2 * a + a ^ 2) * 0.62 ≤ (2 * a + a ^ 2) * (1 / 1.5876) := by
    apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  nlinarith

theorem gg_lo {a b c : ℝ} (h : Lifts a b c) : 1 - 3 * a ≤ gg a b c := by
  obtain ⟨ha, ha', hb, hb', hc, hc', hs⟩ := h
  unfold gg
  have h1 : 1 ≤ (1 + b) * (1 + c) := by nlinarith
  have h2 : (2 * a + a ^ 2) / ((1 + b) * (1 + c)) ≤ (2 * a + a ^ 2) :=
    div_le_self (by positivity) h1
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem refBounds : RefBounds := by
  intro a b c h
  have hg1 := gg_hi h
  have hg0 := gg_lo h
  obtain ⟨ha, ha', hb, hb', hc, hc', hs⟩ := id h
  have hd := dd_eq (a := a) ha hb hc
  have e1 := ct_lo ha hb
  have e2 := ct_lo hc ha
  have e3 := ct_hi ha hb ha' hb'
  have e4 := ct_hi hc ha hc' ha'
  have v1 : (b + c) / 2 ≤ vv a b c := by
    unfold vv; nlinarith [mul_nonneg ha (sub_nonneg.2 hb'), mul_nonneg ha (sub_nonneg.2 hc')]
  have v2 : vv a b c ≤ xx a b c := by unfold vv xx; nlinarith
  have v3 : xx a b c ≤ 0.26 - 0.072 * a + 1.1 * a ^ 2 := by unfold xx; nlinarith
  have v4 : xx a b c < 0.316 := by nlinarith
  have hy : 0 < 1 - (b + c) / 2 := by linarith
  have hv : 0 < 1 - vv a b c := by linarith
  have g0 : 0 ≤ gg a b c := by linarith
  have g1 : gg a b c ≤ 1 := by linarith
  have hq : |qq b c| = |b - c| / 2 / (1 - (b + c) / 2) := by
    unfold qq; rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * (1 - (b + c) / 2))]
    field_simp
  have hbc : |b - c| ≤ b + c := abs_le.2 ⟨by linarith, by linarith⟩
  have hbc' : |b - c| ≤ 0.52 - (b + c) := abs_le.2 ⟨by linarith, by linarith⟩
  have hbc0 := abs_nonneg (b - c)
  have hda : |ct a b - ct c a| = |b - c| / 2 * gg a b c := by
    rw [hd, abs_mul, abs_of_nonneg g0, abs_div]; norm_num
  have hdb : |ct a b - ct c a| ≤ |b - c| / 2 := by rw [hda]; nlinarith
  have key : gg a b c * (1 - (b + c) / 2) ≤ 1 - vv a b c := by
    unfold xx at v2; nlinarith
  refine ⟨v1, v2, v3, v4, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · unfold qst
    rw [abs_div, abs_of_pos hv, hda, hq, div_le_div_iff₀ hv hy]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ |b - c| / 2)]
  · rw [hq, div_le_iff₀ hy]; linarith
  · rw [hq, div_le_iff₀ hy]; nlinarith
  · intro hcb
    have h0 : 0 ≤ (b - c) / 2 := by linarith
    unfold qst; rw [hd]
    refine ⟨by positivity, ?_⟩
    have : (1 - 3 * a) * qq b c = (b - c) / 2 * (1 - 3 * a) / (1 - (b + c) / 2) := by
      unfold qq; field_simp
    rw [this]
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hg0 h0) hv (by linarith)
  · intro hcb
    unfold qst; rw [hd]
    apply div_nonpos_of_nonpos_of_nonneg _ hv.le
    nlinarith

end KeplerHand.Ch2B
