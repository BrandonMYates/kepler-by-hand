module

public import KeplerHand.Contracts.Trig

/-! Proof of the rational angle bound (`angle-ratio.tex`). -/

@[expose] public section

open Real
namespace KeplerHand

theorem Rrat_eq {h : ℝ} (hh : -(1 / 2) ≤ h) :
    Rrat h = 19 / 242 * (6 + 11 * h) - 48 / 121 - 54 / 121 / (6 + 11 * h) := by
  unfold Rrat
  have h1 : 0 < 6 + 11 * h := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = 6 + 11 * h := ⟨_, rfl⟩
  have h2 : h = (w - 6) / 11 := by rw [hw]; ring
  have h3 : 1 + 11 * h / 6 = w / 6 := by rw [hw]; ring
  rw [← hw] at h1 ⊢
  rw [h3, h2]; field_simp; ring

theorem rratMono : RratMono := by
  intro x hx y hy hxy
  rw [Rrat_eq hx.1, Rrat_eq hy.1]
  have h1 : 0 < 6 + 11 * x := by linarith [hx.1]
  have : 54 / 121 / (6 + 11 * y) < 54 / 121 / (6 + 11 * x) := by gcongr
  linarith

theorem rratConcave : RratConcave := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy s t hs ht hst
  have hz := (convex_Icc (-(1 / 2) : ℝ) 1) hx hy hs ht hst
  simp only [smul_eq_mul] at hz ⊢
  rw [Rrat_eq hx.1, Rrat_eq hy.1, Rrat_eq hz.1]
  have h1 : 0 < 6 + 11 * x := by linarith [hx.1]
  have h2 : 0 < 6 + 11 * y := by linarith [hy.1]
  have h3 : 0 < 6 + 11 * (s * x + t * y) := by linarith [hz.1]
  have key : 1 / (6 + 11 * (s * x + t * y)) ≤ s / (6 + 11 * x) + t / (6 + 11 * y) := by
    rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (by positivity)]
    have : t = 1 - s := by linarith
    subst this
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))]
  have e1 : 54 / 121 / (6 + 11 * (s * x + t * y))
      = 54 / 121 * (1 / (6 + 11 * (s * x + t * y))) := by ring
  have e2 : s * (54 / 121 / (6 + 11 * x)) + t * (54 / 121 / (6 + 11 * y))
      = 54 / 121 * (s / (6 + 11 * x) + t / (6 + 11 * y)) := by ring
  have : t = 1 - s := by linarith
  subst this
  nlinarith

theorem trig_cos_Astar : cos Astar = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
theorem trig_sin_Astar : sin Astar = 2 * √2 / 3 := by
  unfold Astar
  rw [Real.sin_arccos, show (1 : ℝ) - (1 / 3) ^ 2 = 2 * (2 / 3) ^ 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring
theorem trig_Astar_lt : Astar < π / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
theorem trig_Astar_gt : π / 3 < Astar := by
  have h : arccos (cos (π / 3)) = π / 3 :=
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  unfold Astar
  rw [← h, Real.cos_pi_div_three]
  exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

theorem angleShift : AngleShift := by
  intro α
  rw [Real.cos_sub, Real.sin_sub, trig_cos_Astar, trig_sin_Astar]
  constructor <;> ring

/-- derivative of `R` -/
theorem Rrat_deriv {h : ℝ} (hh : -(1 / 2) ≤ h) :
    HasDerivAt Rrat ((209 * h ^ 2 + 228 * h + 72) / (2 * (11 * h + 6) ^ 2)) h := by
  have h1 : 0 < 11 * h + 6 := by linarith
  have h2 : 4 * (1 + 11 * h / 6) ≠ 0 := by
    have : 0 < 1 + 11 * h / 6 := by linarith
    positivity
  have hid := hasDerivAt_id h
  have : HasDerivAt (fun h : ℝ => h - h ^ 2 / (4 * (1 + 11 * h / 6))) _ h :=
    hid.sub ((hid.pow 2).div ((((hid.const_mul 11).div_const 6).const_add 1).const_mul 4) h2)
  refine this.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  have h3 : 4 * (1 + 11 * h / 6) = 2 * (11 * h + 6) / 3 := by ring
  rw [h3]
  field_simp
  ring

noncomputable def ratioGap (α : ℝ) : ℝ := (α - Astar) / √2 - Rrat ((1 - 3 * cos α) / 4)

theorem trig_hval_mem (α : ℝ) : -(1 / 2) ≤ (1 - 3 * cos α) / 4 := by
  linarith [Real.cos_le_one α]

theorem ratioGap_deriv (α : ℝ) : HasDerivAt ratioGap
    (1 / √2 - (209 * ((1 - 3 * cos α) / 4) ^ 2 + 228 * ((1 - 3 * cos α) / 4) + 72) /
      (2 * (11 * ((1 - 3 * cos α) / 4) + 6) ^ 2) * (3 * sin α / 4)) α := by
  have h1 : HasDerivAt (fun α : ℝ => (1 - 3 * cos α) / 4) (3 * sin α / 4) α := by
    refine ((((Real.hasDerivAt_cos α).const_mul 3).const_sub 1).div_const 4).congr_deriv ?_
    ring
  have h2 := (Rrat_deriv (trig_hval_mem α)).comp α h1
  exact (((hasDerivAt_id α).sub_const Astar).div_const √2).sub h2

/-- `1 - (1-h)(1+2h) R'² = h³ q(v) / (4 (11h+6)⁴)`, turned into the sign of the derivative. -/
theorem ratio_sign {α h R' : ℝ} (hh : h = (1 - 3 * cos α) / 4)
    (hR : R' = (209 * h ^ 2 + 228 * h + 72) / (2 * (11 * h + 6) ^ 2)) (hs : 0 ≤ sin α) :
    (0 ≤ h ^ 3 * (87362 * (h + 1 / 2) ^ 3 + 15884 * (h + 1 / 2) ^ 2 + 4667 * (h + 1 / 2) / 2 - 2) →
      0 ≤ 1 / √2 - R' * (3 * sin α / 4)) ∧
    (h ^ 3 * (87362 * (h + 1 / 2) ^ 3 + 15884 * (h + 1 / 2) ^ 2 + 4667 * (h + 1 / 2) / 2 - 2) ≤ 0 →
      1 / √2 - R' * (3 * sin α / 4) ≤ 0) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : -(1 / 2) ≤ h := by rw [hh]; exact trig_hval_mem α
  have hw : 0 < 11 * h + 6 := by linarith
  have hR0 : 0 ≤ R' := by
    rw [hR]
    have : 0 ≤ 209 * h ^ 2 + 228 * h + 72 := by nlinarith [sq_nonneg (209 * h + 114)]
    positivity
  set T := R' * (3 * sin α / 4) * √2 with hT
  have hT0 : 0 ≤ T := by positivity
  have hc : cos α = (1 - 4 * h) / 3 := by rw [hh]; ring
  have hsin : sin α ^ 2 = 8 / 9 * ((1 - h) * (1 + 2 * h)) := by
    rw [Real.sin_sq, hc]; ring
  have hT2 : 1 - T ^ 2 =
      h ^ 3 * (87362 * (h + 1 / 2) ^ 3 + 15884 * (h + 1 / 2) ^ 2 + 4667 * (h + 1 / 2) / 2 - 2)
        / (4 * (11 * h + 6) ^ 4) := by
    have : T ^ 2 = R' ^ 2 * ((1 - h) * (1 + 2 * h)) := by
      rw [hT, mul_pow, mul_pow, hsq, div_pow, mul_pow, hsin]; ring
    rw [this, hR]
    obtain ⟨w, hw'⟩ : ∃ w, w = 11 * h + 6 := ⟨_, rfl⟩
    have h3 : h = (w - 6) / 11 := by rw [hw']; ring
    rw [← hw'] at hw ⊢
    rw [h3]; field_simp; ring
  have e : 1 / √2 - R' * (3 * sin α / 4) = (1 - T) / √2 := by rw [hT]; field_simp
  rw [e]
  constructor
  · intro h
    have : 0 ≤ 1 - T ^ 2 := by rw [hT2]; positivity
    have : 0 ≤ 1 - T := by nlinarith
    positivity
  · intro h
    have : 1 - T ^ 2 ≤ 0 := by rw [hT2]; exact div_nonpos_of_nonpos_of_nonneg h (by positivity)
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) h2.le

theorem ratioGap_Astar : ratioGap Astar = 0 := by
  unfold ratioGap; rw [trig_cos_Astar]; norm_num [Rrat]

theorem trig_qpoly_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    87362 * x ^ 3 + 15884 * x ^ 2 + 4667 * x / 2 - 2
      ≤ 87362 * y ^ 3 + 15884 * y ^ 2 + 4667 * y / 2 - 2 := by gcongr

theorem angleRatio : AngleRatio := by
  intro α h0 h1
  suffices 0 ≤ ratioGap α by unfold ratioGap at this; linarith
  have hcont : ∀ s : Set ℝ, ContinuousOn ratioGap s := fun s x _ =>
    (ratioGap_deriv x).continuousAt.continuousWithinAt
  have hA0 : 0 < Astar := lt_trans (by positivity) trig_Astar_gt
  have hAπ : Astar < π := by linarith [trig_Astar_lt, Real.pi_pos]
  have cosle : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ π → cos y ≤ cos x := fun x y hx hxy hy =>
    Real.cos_le_cos_of_nonneg_of_le_pi hx hy hxy
  rcases le_total Astar α with hA | hA
  · have : MonotoneOn ratioGap (Set.Icc Astar π) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont _)
        (fun x _ => (ratioGap_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(ratioGap_deriv x).deriv]
      refine (ratio_sign (h := (1 - 3 * cos x) / 4) rfl rfl
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) hx.2.le)).1 ?_
      have hc := cosle Astar x hA0.le hx.1.le hx.2.le
      rw [trig_cos_Astar] at hc
      have hh : 0 ≤ (1 - 3 * cos x) / 4 := by linarith
      generalize (1 - 3 * cos x) / 4 = h at hh
      have := trig_qpoly_mono (x := 1 / 2) (y := h + 1 / 2) (by norm_num) (by linarith)
      refine mul_nonneg (by positivity) ?_
      norm_num at this ⊢; linarith
    have := this ⟨le_refl _, hAπ.le⟩ ⟨hA, h1⟩ hA
    rwa [ratioGap_Astar] at this
  · set q : ℝ → ℝ := fun h =>
      87362 * (h + 1 / 2) ^ 3 + 15884 * (h + 1 / 2) ^ 2 + 4667 * (h + 1 / 2) / 2 - 2 with hq
    have hneg : ∀ x : ℝ, 0 ≤ x → x ≤ Astar → (1 - 3 * cos x) / 4 ≤ 0 := by
      intro x hx hx'
      have hc := cosle x Astar hx hx' hAπ.le
      rw [trig_cos_Astar] at hc; linarith
    rcases le_total (q ((1 - 3 * cos α) / 4)) 0 with hs | hs
    · have : MonotoneOn ratioGap (Set.Icc 0 α) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont _)
          (fun x _ => (ratioGap_deriv x).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [interior_Icc] at hx
        rw [(ratioGap_deriv x).deriv]
        refine (ratio_sign (h := (1 - 3 * cos x) / 4) rfl rfl
          (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2]))).1 ?_
        have hc := cosle x α hx.1.le hx.2.le h1
        have hq' : q ((1 - 3 * cos x) / 4) ≤ q ((1 - 3 * cos α) / 4) :=
          trig_qpoly_mono (by linarith [trig_hval_mem x]) (by linarith)
        have hn := hneg x hx.1.le (by linarith [hx.2])
        exact mul_nonneg_of_nonpos_of_nonpos (Odd.pow_nonpos (by decide) hn) (hq'.trans hs)
      have := this ⟨le_refl _, h0⟩ ⟨h0, le_refl _⟩ h0
      refine le_trans ?_ this
      unfold ratioGap
      rw [Real.cos_zero]
      have h2 : 1.4 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have h3 : Astar / √2 ≤ 5 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have := trig_Astar_lt; have := Real.pi_lt_d2; norm_num at *; linarith
      have h4 : Rrat ((1 - 3 * 1) / 4) = -(5 / 4) := by norm_num [Rrat]
      rw [h4, zero_sub, neg_div]; linarith
    · have : AntitoneOn ratioGap (Set.Icc α Astar) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont _)
          (fun x _ => (ratioGap_deriv x).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 ≤ x := by linarith [hx.1]
        rw [(ratioGap_deriv x).deriv]
        refine (ratio_sign (h := (1 - 3 * cos x) / 4) rfl rfl
          (Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [hx.2]))).2 ?_
        have hc := cosle α x h0 hx.1.le (by linarith [hx.2])
        have hq' : q ((1 - 3 * cos α) / 4) ≤ q ((1 - 3 * cos x) / 4) :=
          trig_qpoly_mono (by linarith [trig_hval_mem α]) (by linarith)
        have hn := hneg x hx0 hx.2.le
        exact mul_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) hn) (hs.trans hq')
      have := this ⟨le_refl _, hA⟩ ⟨hA, le_refl _⟩ hA
      rwa [ratioGap_Astar] at this

theorem angleHalving : AngleHalving := by
  intro α m h0 h1 hm e X
  have hm0 : 0 < m := by linarith
  have hme : m * e = α - Astar := by simp only [e]; field_simp
  have a1 := trig_Astar_lt
  have a2 := trig_Astar_gt
  have hπ := Real.pi_pos
  have elo : -(Astar / 2) ≤ e := by
    simp only [e]; rw [le_div_iff₀ hm0]; nlinarith
  have ehi : e ≤ (π - Astar) / 2 := by
    simp only [e]; rw [div_le_iff₀ hm0]; nlinarith
  have c1 : (1 - 3 * cos (Astar + e)) / 4 = (X + 2 * √2 * sin e) / 4 := by
    rw [Real.cos_add, trig_cos_Astar, trig_sin_Astar]; simp only [X]; ring
  have c2 : (1 - 3 * cos (Astar - e)) / 4 = (X - 2 * √2 * sin e) / 4 := by
    rw [Real.cos_sub, trig_cos_Astar, trig_sin_Astar]; simp only [X]; ring
  have r1 := angleRatio (Astar + e) (by linarith) (by linarith)
  have r2 := angleRatio (Astar - e) (by linarith) (by linarith)
  rw [c1] at r1
  rw [c2] at r2
  have r1' := mul_le_mul_of_nonneg_left r1 hm0.le
  have r2' := mul_le_mul_of_nonneg_left r2 hm0.le
  have s1 : m * ((Astar + e - Astar) / √2) = (α - Astar) / √2 := by rw [← hme]; ring
  have s2 : m * ((Astar - e - Astar) / √2) = -((α - Astar) / √2) := by rw [← hme]; ring
  rw [s1] at r1'
  rw [s2] at r2'
  exact ⟨r1', by linarith⟩

end KeplerHand
