module

public import KeplerHand.Ch3B.Below
public import KeplerHand.Ch3B.Value

/-! Chapter 3: an `HL` side free. Corner `i` and `j` are `H`, corner `k` is `L`. -/

@[expose] public section

open Real
namespace KeplerHand.Supported
variable {a b c X Y t : ℝ}

/-- the part of the score that moves; `C` is the edge coefficient -/
noncomputable def VHL (a b c C X Y t : ℝ) : ℝ :=
  (1.46 + 0.26 * a + (2.46 + 0.26 * b + 0.72 * c) / 2) * ang t X Y
    + (2.46 + 0.26 * b + 0.72 * c - C) * sgnAng t X Y
    + (0.46 + 0.26 * b - 0.72 * c) / 2 * EE t X Y

theorem skewHL (h : Two a b c X Y) :
    |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| ≤ 0.0344 := by
  have h1 : |(0.46 + 0.26 * b - 0.72 * c) / 2| ≤ 0.2638 :=
    abs_le.2 ⟨by linarith [h.h₁, h.h₂, h.h₃, h.sum], by linarith [h.h₁, h.h₂, h.h₃, h.sum]⟩
  have h2 : |Y - X| ≤ 0.13 := by linarith [h.dy, h.h₁, h.sum]
  rw [abs_mul]
  have h3 : |(0.46 + 0.26 * b - 0.72 * c) / 2| * |Y - X| ≤ 0.2638 * 0.13 := by gcongr
  linarith

theorem VHL_deriv (T : TrigLib) (ht : TriDots t X Y) (C : ℝ) :
    HasDerivAt (fun s => VHL a b c C X Y s)
      ((-(1.46 + 0.26 * a + (2.46 + 0.26 * b + 0.72 * c) / 2)
        + (2.46 + 0.26 * b + 0.72 * c - C) * ((1 + t + X + Y) / (2 * (1 + t)))
        + (0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X) / (1 - t)) / √(gramD t X Y)) t := by
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 ht.pos
  have d1 := T.angDeriv₁ t X Y ht
  have := ((d1.const_mul (1.46 + 0.26 * a + (2.46 + 0.26 * b + 0.72 * c) / 2)).add
    ((B_deriv T ht).const_mul (2.46 + 0.26 * b + 0.72 * c - C))).add
    ((EE_deriv T ht).const_mul ((0.46 + 0.26 * b - 0.72 * c) / 2))
  refine this.congr_deriv ?_
  have h1 : (1 - t) ≠ 0 := by linarith [ht.hi₁]
  have h2 : (1 + t) ≠ 0 := by linarith [ht.lo₁]
  field_simp

theorem ratio_le {t W : ℝ} (h0 : 0 < 1 + t) (h1 : W ≤ 1 + t) : (1 + t + W) / (2 * (1 + t)) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith

/-- without the edge term -/
theorem VHL0_anti (T : TrigLib) (h : Two a b c X Y) {κ : ℝ} (hvt : X + Y - 1 ≤ t) (htκ : t ≤ κ)
    (hκ : κ ≤ 0.63) : VHL a b c 0 X Y κ ≤ VHL a b c 0 X Y t := by
  have hseg := tri_above h hκ
  have hsk := (abs_le.1 (skewHL h)).2
  have := le_of_deriv_nonneg (f := fun s => -VHL a b c 0 X Y s) htκ
    (fun s hs => (VHL_deriv T (hseg s ⟨hvt.trans hs.1, hs.2⟩) 0).neg)
    (fun s hs => by
      have hs1 : 0 < 1 + s := by linarith [h.v0, hs.1]
      have hs2 : s ≤ 0.63 := hs.2.trans hκ
      rw [neg_nonneg]
      apply div_nonpos_of_nonpos_of_nonneg _ (sqrt_nonneg _)
      have h1 : (2.46 + 0.26 * b + 0.72 * c - 0) * ((1 + s + X + Y) / (2 * (1 + s)))
          ≤ (2.46 + 0.26 * b + 0.72 * c - 0) * 1 := by
        rw [show 1 + s + X + Y = 1 + s + (X + Y) by ring]
        apply mul_le_mul_of_nonneg_left (ratio_le hs1 (by linarith [hs.1]))
        linarith [h.h₂, h.h₃]
      have h2 : (0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X) / (1 - s) ≤ 0.093 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith [h.h₁, h.h₂, h.h₃, h.sum])
  linarith

/-- `(1+s)^{1/3}` -/
theorem cube_deriv {s : ℝ} (hs : 0 < 1 + s) :
    HasDerivAt (fun x : ℝ => (1 + x) ^ (1 / 3 : ℝ)) ((1 + s) ^ (1 / 3 : ℝ) / (3 * (1 + s))) s := by
  have := ((hasDerivAt_id s).const_add 1).rpow_const (p := 1 / 3) (Or.inl hs.ne')
  refine this.congr_deriv ?_
  simp only [id]
  rw [rpow_sub_one hs.ne']; field_simp

theorem B_mul_F (T : TrigLib) (ht : TriDots t X Y) (hv : X + Y - 1 ≤ t) :
    sgnAng t X Y * √(gramD t X Y) ≤ t - (X + Y - 1) := by
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 ht.pos
  rw [T.sgnArctan _ _ _ ht, ← le_div_iff₀ hF]
  have : 0 ≤ rdot t X Y / √(gramD t X Y) := by apply div_nonneg _ hF.le; unfold rdot; linarith
  refine (arctan_le_self this).trans (le_of_eq ?_)
  unfold rdot; congr 1; ring

/-- with the edge term, up to the switch `s₁` -/
theorem VHL_anti (T : TrigLib) (h : Two a b c X Y) {l κ : ℝ} (hl : 0 ≤ l) (hvt : X + Y - 1 ≤ t)
    (htκ : t ≤ κ) (hκ : κ ≤ 0.63) (hsw : l * (1 + κ) ^ (1 / 3 : ℝ) ≤ 2.46 + 0.46 * c) :
    VHL a b c (2.46 + 0.46 * c - l * (1 + κ) ^ (1 / 3 : ℝ)) X Y κ
      ≤ VHL a b c (2.46 + 0.46 * c - l * (1 + t) ^ (1 / 3 : ℝ)) X Y t := by
  have hseg := tri_above h hκ
  have hsk := (abs_le.1 (skewHL h)).2
  have hb := h.h₂; have hc := h.h₃
  have key := le_of_deriv_nonneg
    (f := fun s => -(VHL a b c (2.46 + 0.46 * c) X Y s + l * ((1 + s) ^ (1 / 3 : ℝ) * sgnAng s X Y))) htκ
    (fun s hs => by
      have ht := hseg s ⟨hvt.trans hs.1, hs.2⟩
      have hs1 : 0 < 1 + s := by linarith [ht.lo₁]
      exact ((VHL_deriv T ht (2.46 + 0.46 * c)).add
        (((cube_deriv hs1).mul (B_deriv T ht)).const_mul l)).neg)
    (fun s hs => by
      have ht := hseg s ⟨hvt.trans hs.1, hs.2⟩
      have hs1 : 0 < 1 + s := by linarith [ht.lo₁]
      have hs2 : s ≤ 0.63 := hs.2.trans hκ
      have hF : 0 < √(gramD s X Y) := sqrt_pos.2 ht.pos
      have hBF := B_mul_F T ht (hvt.trans hs.1)
      have hq0 : 0 ≤ (1 + s) ^ (1 / 3 : ℝ) := rpow_nonneg hs1.le _
      have hq1 : l * (1 + s) ^ (1 / 3 : ℝ) ≤ 2.46 + 0.46 * c := by
        refine le_trans ?_ hsw
        gcongr; exact hs.2
      rw [neg_nonneg]
      generalize (1 + s) ^ (1 / 3 : ℝ) = q at *
      generalize sgnAng s X Y = B at *
      have h2 : (0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X) / (1 - s) ≤ 0.093 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      obtain ⟨F, hFe⟩ : ∃ F, √(gramD s X Y) = F := ⟨_, rfl⟩
      rw [hFe] at hF hBF ⊢
      obtain ⟨g, hg⟩ : ∃ g, (1 + s + X + Y) / (2 * (1 + s)) = g := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, (0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X) / (1 - s) = m := ⟨_, rfl⟩
      rw [hg, hm]; rw [hm] at h2
      have g1 : g ≤ 1 := by
        rw [← hg, show 1 + s + X + Y = 1 + s + (X + Y) by ring]
        exact ratio_le hs1 (by linarith [hs.1])
      have g2 : g + B * F / (3 * (1 + s)) ≤ 1 := by
        have : B * F / (3 * (1 + s)) ≤ (s - (X + Y - 1)) / (3 * (1 + s)) := by gcongr
        have e : g + (s - (X + Y - 1)) / (3 * (1 + s)) = 1 - (s - (X + Y - 1)) / (6 * (1 + s)) := by
          rw [← hg]; field_simp; ring
        have : 0 ≤ (s - (X + Y - 1)) / (6 * (1 + s)) := div_nonneg (by linarith [hs.1]) (by positivity)
        linarith
      have e : (-(1.46 + 0.26 * a + (2.46 + 0.26 * b + 0.72 * c) / 2)
          + (2.46 + 0.26 * b + 0.72 * c - (2.46 + 0.46 * c)) * g + m) / F
          + l * (q / (3 * (1 + s)) * B + q * (g / F))
          = (-(1.46 + 0.26 * a + (2.46 + 0.26 * b + 0.72 * c) / 2)
          + (0.26 * b + 0.26 * c) * g + m + l * q * (g + B * F / (3 * (1 + s)))) / F := by
        field_simp; ring
      rw [e]
      apply div_nonpos_of_nonpos_of_nonneg _ hF.le
      have k1 : (0.26 * b + 0.26 * c) * g ≤ (0.26 * b + 0.26 * c) * 1 := by gcongr
      have k2 : l * q * (g + B * F / (3 * (1 + s))) ≤ l * q * 1 := by gcongr
      linarith [h.h₁, h.sum])
  unfold VHL at key ⊢
  linarith

theorem lam_v (h : Two a b c X Y) :
    lamHL b c * (X + Y) ^ (1 / 3 : ℝ) ≤ 2.46 + 0.46 * c := by
  have ha := h.h₁; have hb := h.h₂; have hc := h.h₃; have hs := h.sum
  rw [lamHL_mul hb hc h.W0.le]
  have h1 : (X + Y) / (1 + (b + c) / 2) ≤ (1 + a / 3) ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := h.vlin
    have : 1 + a ≤ (1 + a / 3) ^ 3 := by nlinarith [pow_nonneg ha 3, sq_nonneg a]
    have h3 : (1 + a) * (1 + (b + c) / 2) ≤ (1 + a / 3) ^ 3 * (1 + (b + c) / 2) := by gcongr
    have : 0 ≤ a * ((b + c) / 2) := by positivity
    linarith
  have h4 := rpow_le_rpow (div_nonneg h.W0.le (by positivity)) h1 (by norm_num : (0:ℝ) ≤ 1 / 3)
  rw [← rpow_natCast (1 + a / 3) 3, ← rpow_mul (by positivity)] at h4
  norm_num at h4
  have h5 : (2.218 + 0.14 * b + 0.36 * c) * ((X + Y) / (1 + (b + c) / 2)) ^ (1 / 3 : ℝ)
      ≤ (2.218 + 0.14 * b + 0.36 * c) * (1 + a / 3) := by gcongr
  refine h5.trans ?_
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc]

theorem lam_nonneg (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ lamHL b c := by unfold lamHL; positivity

/-- the free `HL` side: the score is at least its value at three contacts -/
theorem VHL_ge (T : TrigLib) (h : Two a b c X Y) (ht0 : -1 < t) (hh : HeightGe 0.63 t X Y)
    (htc : t ≤ contact (1 + b) (1 + c)) :
    VHL a b c 0 X Y (contact (1 + b) (1 + c)) ≤ VHL a b c (CHL b c t) X Y t := by
  have ha := h.h₁; have hb := h.h₂; have hc := h.h₃; have hs := h.sum
  have hκ := (contact_free_le T h.toLifts).2.2
  have hκ0 := contact_lo T hb hc (by linarith)
  have hl := lam_nonneg hb hc
  have hsκ := CHL_contact T hb hc (by linarith)
  have hvκ : X + Y - 1 ≤ contact (1 + b) (1 + c) := by
    have : b * c ≤ 0.0169 := by nlinarith [sq_nonneg (b - c)]
    linarith [h.v1]
  set κ := contact (1 + b) (1 + c) with hκdef
  rcases le_total (X + Y - 1) t with hvt | hvt
  · rcases le_total (2.46 + 0.46 * c) (lamHL b c * (1 + t) ^ (1 / 3 : ℝ)) with hsw | hsw
    · have : CHL b c t = 0 := by unfold CHL; exact max_eq_right (by linarith)
      rw [this]; exact VHL0_anti T h hvt htc hκ
    · have hC : CHL b c t = 2.46 + 0.46 * c - lamHL b c * (1 + t) ^ (1 / 3 : ℝ) := by
        unfold CHL; exact max_eq_left (by linarith)
      -- the switch, by continuity
      have hcont : ContinuousOn (fun s : ℝ => lamHL b c * (1 + s) ^ (1 / 3 : ℝ)) (Set.Icc t κ) := by
        apply ContinuousOn.mul continuousOn_const
        exact ContinuousOn.rpow_const (by fun_prop) (fun _ _ => Or.inr (by norm_num))
      obtain ⟨s, hs1, hs2⟩ := intermediate_value_Icc htc hcont ⟨hsw, hsκ⟩
      simp only at hs2
      have k1 := VHL_anti T h hl hvt hs1.1 (hs1.2.trans hκ) hs2.le
      rw [hs2, sub_self] at k1
      rw [hC]
      exact (VHL0_anti T h (hvt.trans hs1.1) hs1.2 hκ).trans k1
  · refine (VHL0_anti T h le_rfl hvκ hκ).trans ?_
    obtain ⟨hJ, hL, hB, hB0, ht⟩ := below_cube T h hvt ht0 hh
    have hv := tri_v h
    have b0 : sgnAng (X + Y - 1) X Y = 0 := by
      rw [T.sgnArctan _ _ _ hv]; unfold rdot; ring_nf; simp
    have hlv := lam_v h
    have hCge : 2.46 + 0.46 * c - lamHL b c * (1 + t) ^ (1 / 3 : ℝ) ≤ CHL b c t := le_max_left _ _
    -- the skew term, with `κ' = |δd|/(1-v)`
    have hv1' : 0 < 1 - (X + Y - 1) := by linarith [h.v1]
    obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| / (1 - (X + Y - 1)) :=
      ⟨_, rfl⟩
    have hκ1 : κ' ≤ 0.0344 / 0.74 := by
      rw [hκ']; exact div_le_div₀ (by norm_num) (skewHL h) (by norm_num) (by linarith [h.v1])
    have hκ0' : 0 ≤ κ' := by rw [hκ']; positivity
    have hE := le_of_deriv_nonneg
      (f := fun s => -((0.46 + 0.26 * b - 0.72 * c) / 2 * EE s X Y + κ' * ang s X Y)) hvt
      (fun s hs => by
        have hts := tri_below h hvt ht s hs
        exact (((EE_deriv T hts).const_mul ((0.46 + 0.26 * b - 0.72 * c) / 2)).add
          ((T.angDeriv₁ s X Y hts).const_mul κ')).neg)
      (fun s hs => by
        have hts := tri_below h hvt ht s hs
        have hF : 0 < √(gramD s X Y) := sqrt_pos.2 hts.pos
        have h1s : 0 < 1 - s := by linarith [hts.hi₁]
        have : (0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X) / (1 - s) ≤ κ' := by
          rw [div_le_iff₀ h1s]
          have e1 : κ' * (1 - (X + Y - 1)) = |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| := by
            rw [hκ', div_mul_cancel₀ _ hv1'.ne']
          have e2 := mul_le_mul_of_nonneg_left (by linarith [hs.2] : 1 - (X + Y - 1) ≤ 1 - s) hκ0'
          linarith [le_abs_self ((0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X))]
        have e : -((0.46 + 0.26 * b - 0.72 * c) / 2 * ((Y - X) / (1 - s) / √(gramD s X Y))
            + κ' * (-1 / √(gramD s X Y)))
            = (κ' - (0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X) / (1 - s)) / √(gramD s X Y) := by
          field_simp; ring
        rw [e]; exact div_nonneg (by linarith) hF.le)
    unfold VHL
    rw [b0]
    obtain ⟨L, hLe⟩ : ∃ L, ang t X Y - ang (X + Y - 1) X Y = L := ⟨_, rfl⟩
    rw [hLe] at hJ hL hB
    have hZ : ang t X Y = ang (X + Y - 1) X Y + L := by linarith
    rw [hZ] at hE ⊢
    have k1 := mul_nonneg hl hJ
    have k2 : lamHL b c * (X + Y) ^ (1 / 3 : ℝ) * L ≤ (2.46 + 0.46 * c) * L := by gcongr
    have k3 := mul_nonneg (sub_nonneg.2 hCge) (neg_nonneg.2 hB0)
    have k4 : (0.26 * b + 0.26 * c) * -(1.2 * L) ≤ (0.26 * b + 0.26 * c) * sgnAng t X Y := by gcongr
    have k5 : 0 ≤ L * (1.46 + 0.26 * a + (2.46 + 0.26 * b + 0.72 * c) / 2 - (2.46 + 0.46 * c)
        - 1.2 * (0.26 * b + 0.26 * c) - κ') := mul_nonneg hL (by norm_num at hκ1; linarith)
    linarith

end KeplerHand.Supported
