module

public import KeplerHand.Ch3A.Pair

@[expose] public section

open Real Filter Topology
namespace KeplerHand.Supported

/-! ### `HHH` -/

set_option maxHeartbeats 1000000 in
lemma pairHHH {K₁ K₂ τ c₁ c₂ c₃ : ℝ} (k1 : 2.92 ≤ K₁) (k2 : 2.92 ≤ K₂) (τ0 : 0 ≤ τ)
    (τ1 : τ ≤ 0.325) (C1 : c₁ ≤ 0.63) (C2 : c₂ ≤ 0.63) (C3 : c₃ ≤ 0.63) :
    PairCurv 0.63 c₁ c₂ c₃ (FHH K₁) (FHH K₂) (fun t => -τ * (c₁ - t)) (fun t => -τ * (c₂ - t)) := by
  -- the common part
  have key : ∀ {h x y w k : ℝ}, 0.63 ≤ h → h < 1 → IsComp x y w → circT h w ≤ 0.63 → 0 < k →
      |x - y| ≤ π / 2 → 1.30 ^ 2 * (2 * (1 - h ^ 2) / 0.37 - 1) ≤ (k * 2.66 * Rq h) ^ 2 →
      4 * τ * (cos (2 * x) + cos (2 * y)) ≤ k * 2.66 * Rq h * (sin (2 * x) + sin (2 * y)) := by
    intro h x y w k h63 h1 hc tw k0 hxy hk
    obtain ⟨p0, _⟩ := pp h63 h1
    have cw := cos_pos_of_abs hc.2.2.1
    have r0 := Rq_pos (by linarith : 0 < h)
    have e1 : cos (2 * x) + cos (2 * y) = 2 * sin w * cos (x - y) := by
      rw [cos_add_cos, show (2 * x + 2 * y) / 2 = π / 2 - w by linarith [hc.2.2.2],
        cos_pi_div_two_sub]; ring_nf
    have e2 : sin (2 * x) + sin (2 * y) = 2 * cos w * cos (x - y) := by
      rw [sin_add_sin, show (2 * x + 2 * y) / 2 = π / 2 - w by linarith [hc.2.2.2],
        sin_pi_div_two_sub]; ring_nf
    have cd : 0 ≤ cos (x - y) := by
      rw [abs_le] at hxy; exact cos_nonneg_of_neg_pi_div_two_le_of_le hxy.1 hxy.2
    have s1 : (1.30 * sin w) ^ 2 ≤ (k * 2.66 * Rq h * cos w) ^ 2 := by
      have t1 : 0.37 ≤ 2 * (1 - h ^ 2) * cos w ^ 2 := by unfold circT at tw; linarith
      have t2 : sin w ^ 2 ≤ (2 * (1 - h ^ 2) / 0.37 - 1) * cos w ^ 2 := by
        have := sin_sq_add_cos_sq w
        have : 1 ≤ 2 * (1 - h ^ 2) / 0.37 * cos w ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith
        linarith
      calc (1.30 * sin w) ^ 2 = 1.30 ^ 2 * sin w ^ 2 := by ring
        _ ≤ 1.30 ^ 2 * ((2 * (1 - h ^ 2) / 0.37 - 1) * cos w ^ 2) := by gcongr
        _ = (1.30 ^ 2 * (2 * (1 - h ^ 2) / 0.37 - 1)) * cos w ^ 2 := by ring
        _ ≤ (k * 2.66 * Rq h) ^ 2 * cos w ^ 2 := by gcongr
        _ = _ := by ring
    have s2 : 1.30 * |sin w| ≤ k * 2.66 * Rq h * cos w := by
      have := sq_le_sq.1 s1
      rwa [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1.30),
        abs_of_pos (by positivity : 0 < k * 2.66 * Rq h * cos w)] at this
    have s3 : 4 * τ * sin w ≤ k * 2.66 * Rq h * cos w := by
      refine le_trans ?_ s2
      calc 4 * τ * sin w ≤ 4 * τ * |sin w| := by gcongr; exact le_abs_self _
        _ ≤ 1.30 * |sin w| := by gcongr; linarith
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_right s3 cd]
  -- one nonpositive angle
  have neg : ∀ {K K' c c' h x y w : ℝ}, 2.92 ≤ K → 2.92 ≤ K' → 0.63 ≤ h → h < 1 → IsComp x y w →
      circT h x ≤ 0.63 → circT h y ≤ 0.63 → circT h w ≤ 0.63 → x ≤ 0 →
      ∃ κ₁ κ₂, CurvGe (edgeTerm (FHH K) (fun t => -τ * (c - t)) h) x κ₁ ∧
        CurvGe (edgeTerm (FHH K') (fun t => -τ * (c' - t)) h) y κ₂ ∧ 0 < κ₁ + κ₂ := by
    intro K K' c c' h x y w hK hK' h63 h1 hc tx ty tw x0
    obtain ⟨s, rfl⟩ : ∃ s, x = -s := ⟨-x, by ring⟩
    have s0 : 0 ≤ s := by linarith
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := neg_partner h63 h1 s0 hc ty tw
    have ax := abs_lt.1 hc.1
    have ay := abs_lt.1 hc.2.1
    obtain ⟨cc, b, k, S, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := rows h63 h1
    obtain ⟨κ₁, q1, q2⟩ := HH_neg (e := -τ) (c := c) hK h63 h1 hc.1
      (neg_dot h63 h1 hc x0 ty tw) (r10 s s0 (by linarith) n1)
    obtain ⟨κ₂, q3, q4⟩ := HH_pos (e := -τ) (c := c') hK' h63 h1 (by linarith) ay.2 ty r5
      (by linarith) (r9 y (by linarith) ay.2 (sin_sq_le h63 h1 ty))
    refine ⟨κ₁, κ₂, q1, q3, ?_⟩
    have hk := key h63 h1 hc tw r1 (by rw [abs_le]; constructor <;> linarith [hc.2.2.2]) r11
    rw [show 2 * -s = -(2 * s) by ring, cos_neg, sin_neg] at hk
    obtain ⟨p0, _⟩ := pp h63 h1
    have R0 := Rq_pos (by linarith : 0 < h)
    have s2 : sin (2 * s) ≤ 2 * capC h * sin (2 * y) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have := sin2s_le n7 n1 (capC_le h63 h1)
      have : 4 * capC h ^ 2 * (1 - capC h ^ 2) ≤ 4 * capC h ^ 2 * sin (2 * y) ^ 2 := by gcongr
      nlinarith
    have s3 : (b - k) * sin (2 * s) < (cc - k) * sin (2 * y) := by
      have : 2 * capC h * sin (2 * y) ≤ 2 * S * sin (2 * y) := by gcongr
      calc (b - k) * sin (2 * s) ≤ (b - k) * (2 * S * sin (2 * y)) := by
            have : 0 ≤ b - k := by linarith
            gcongr; linarith
        _ = 2 * S * (b - k) * sin (2 * y) := by ring
        _ < _ := by gcongr
    have fin : 0 < (1 - h ^ 2) * (2.66 * Rq h * ((cc - k) * sin (2 * y) - (b - k) * sin (2 * s))
        + (k * 2.66 * Rq h * (-sin (2 * s) + sin (2 * y))
          - 4 * τ * (cos (2 * s) + cos (2 * y)))) := by
      have : 0 < 2.66 * Rq h * ((cc - k) * sin (2 * y) - (b - k) * sin (2 * s)) := by
        have : 0 < (cc - k) * sin (2 * y) - (b - k) * sin (2 * s) := by linarith
        positivity
      apply mul_pos p0; linarith
    linarith
  intro h x₁ x₂ x₃ h63 h1 hc t1 t2 t3
  have t1 : circT h x₁ ≤ 0.63 := by linarith
  have t2 : circT h x₂ ≤ 0.63 := by linarith
  have t3 : circT h x₃ ≤ 0.63 := by linarith
  rcases le_or_gt x₁ 0 with n1 | n1
  · exact neg k1 k2 h63 h1 hc t1 t2 t3 n1
  rcases le_or_gt x₂ 0 with n2 | n2
  · obtain ⟨a, b, A, B, C⟩ := neg (c := c₂) (c' := c₁) k2 k1 h63 h1
      (⟨hc.2.1, hc.1, hc.2.2.1, by linarith [hc.2.2.2]⟩ : IsComp x₂ x₁ x₃) t2 t1 t3 n2
    exact ⟨b, a, B, A, by linarith⟩
  have a1 := abs_lt.1 hc.1
  have a2 := abs_lt.1 hc.2.1
  obtain ⟨cc, b, k, S, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := rows h63 h1
  obtain ⟨κ₁, q1, q2⟩ := HH_pos (e := -τ) (c := c₁) k1 h63 h1 n1 a1.2 t1 r5
      (by linarith) (r9 x₁ n1.le a1.2 (sin_sq_le h63 h1 t1))
  obtain ⟨κ₂, q3, q4⟩ := HH_pos (e := -τ) (c := c₂) k2 h63 h1 n2 a2.2 t2 r5
      (by linarith) (r9 x₂ n2.le a2.2 (sin_sq_le h63 h1 t2))
  refine ⟨κ₁, κ₂, q1, q3, ?_⟩
  have hk := key h63 h1 hc t3 r1 (by rw [abs_le]; constructor <;> linarith) r11
  obtain ⟨p0, _⟩ := pp h63 h1
  have R0 := Rq_pos (by linarith : 0 < h)
  have sa : 0 < sin (2 * x₁) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sb : 0 < sin (2 * x₂) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have fin : 0 < (1 - h ^ 2) * (2.66 * Rq h * ((cc - k) * (sin (2 * x₁) + sin (2 * x₂)))
        + (k * 2.66 * Rq h * (sin (2 * x₁) + sin (2 * x₂))
          - 4 * τ * (cos (2 * x₁) + cos (2 * x₂)))) := by
    have : 0 < 2.66 * Rq h * ((cc - k) * (sin (2 * x₁) + sin (2 * x₂))) := by
      have : 0 < cc - k := by linarith
      positivity
    apply mul_pos p0; linarith
  linarith

end KeplerHand.Supported
