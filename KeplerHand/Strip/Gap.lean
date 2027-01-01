module

public import KeplerHand.Contracts.Square

/-! Chapter 16, "The remaining gap". -/

@[expose] public section

namespace KeplerHand.Strip

/-- The projection onto the span of the normal and direction 1, in dots: `t` is the dot of
directions 2 and 3, `b ± δ` their dots with direction 1, `κ = 2h²/(1-h²)`. -/
theorem proj {κ t b δ : ℝ} (hκ : 0 < κ) (ht : t < 1) (hδ : δ ^ 2 * (2 + κ) < 1 - t)
    (hD : κ * ((1 - t) * (1 - (b + δ)) * (1 - (b - δ))) ≤ gramD t (b + δ) (b - δ)) :
    2 * b ^ 2 + κ * (1 - b) ^ 2 ≤ 1 + t := by
  have h1 : (1 - t) * (2 * b ^ 2 + κ * (1 - b) ^ 2 - (1 + t)) + δ ^ 2 * (2 * (1 + t) - κ * (1 - t)) ≤ 0 := by
    unfold gramD at hD; nlinarith [hD]
  have ht' : 0 < 1 - t := by linarith
  by_contra hc
  push Not at hc
  have h2 : 0 < (1 - t) * (2 * b ^ 2 + κ * (1 - b) ^ 2 - (1 + t)) := mul_pos ht' (by linarith)
  -- `ε = κ(1-t) - 2(1+t) > 0`
  have hε : 0 < κ * (1 - t) - 2 * (1 + t) := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sq_nonneg δ) (by linarith : 0 ≤ 2 * (1 + t) - κ * (1 - t))]
  -- minimum over `b`
  have h3 : κ * (1 - t) - 2 * (1 + t) ≤ (2 + κ) * (2 * b ^ 2 + κ * (1 - b) ^ 2 - (1 + t)) := by
    nlinarith [sq_nonneg ((2 + κ) * b - κ)]
  have h4 := mul_lt_mul_of_pos_right hδ hε
  have h5 := mul_le_mul_of_nonneg_left h3 ht'.le
  nlinarith

theorem stripGap : Ch9.StripGap := by
  intro x y u h0 h1 hy hy1 hx hx1 ⟨_, hh⟩
  have hb : (1 : ℝ) / 2 * (0.5 - y + (1 + u) / 2) + ((1 + u) / 2 - (0.5 - y)) / 2 = (1 + u) / 2 := by ring
  have hb' : (1 : ℝ) / 2 * (0.5 - y + (1 + u) / 2) - ((1 + u) / 2 - (0.5 - y)) / 2 = 0.5 - y := by ring
  have key := proj (κ := 7938 / 6031) (t := 0.5 - x) (b := 1 / 2 * (0.5 - y + (1 + u) / 2))
    (δ := ((1 + u) / 2 - (0.5 - y)) / 2) (by norm_num) (by linarith)
    (by nlinarith [mul_nonneg h0 hy, mul_nonneg h0 h0, mul_nonneg hy hy]) (by
      rw [hb, hb']
      have : gramD (0.5 - x) ((1 + u) / 2) (0.5 - y) = gramD (0.5 - x) (0.5 - y) ((1 + u) / 2) := by
        unfold gramD; ring
      rw [this]; norm_num at hh ⊢; linarith)
  nlinarith [mul_nonneg h0 hy, mul_nonneg h0 h0, mul_nonneg hy hy, sq_nonneg (u - 0.26)]

end KeplerHand.Strip
