module

public import KeplerHand.Ch3B.FreeHL
public import KeplerHand.Ch3B.FreeHH

/-! Section 3, "An `HL` side free" and "An `HH` side free": the printed intermediate claims,
each as its own statement. Numbers and formulas are those of the text. -/

@[expose] public section

open Real
namespace KeplerHand.Supported
variable {a b c X Y t : ℝ}

/-! ### An `HL` side free. `W_i = 1.46+.26a`, `K = 2.46+.26b+.72c`, `K₀ = 2.46+.46c`. -/
theorem HL_d (h : Two a b c X Y) : |Y - X| ≤ 0.13 := by linarith [h.dy, h.h₁, h.sum]
theorem HL_M (h : Two a b c X Y) : 2.69 ≤ 1.46 + 0.26 * a + (2.46 + 0.26 * b + 0.72 * c) / 2 := by
  linarith [h.h₁, h.h₂, h.h₃]
theorem HL_delta (h : Two a b c X Y) :
    |((1.46 + 0.26 * b) - (1 + 0.72 * c)) / 2| ≤ 0.264 :=
  abs_le.2 ⟨by linarith [h.h₁, h.h₂, h.h₃, h.sum], by linarith [h.h₁, h.h₂, h.h₃, h.sum]⟩
theorem HL_K (h : Two a b c X Y) : 2.46 + 0.26 * b + 0.72 * c ≤ 2.46 + 0.72 * 0.26 := by
  linarith [h.h₁, h.h₂, h.h₃, h.sum]
theorem HL_KK0 (h : Two a b c X Y) :
    2.46 + 0.26 * b + 0.72 * c - (2.46 + 0.46 * c) ≤ 0.26 * 0.26 := by
  linarith [h.h₁, h.h₂, h.h₃, h.sum]

/-- the displayed lower bound for the derivative is positive -/
theorem HL_slope_pos (h : Two a b c X Y) (ht : t ≤ 0.63) :
    0 < 1.46 + 0.26 * a - (2.46 + 0.26 * b + 0.72 * c) / 2
      - |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| / (1 - t) := by
  have : |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| / (1 - t) ≤ 0.093 := by
    rw [div_le_iff₀ (by linarith)]; linarith [skewHL h]
  linarith [HL_K h, h.h₁]

theorem HL_ratio (ht : TriDots t X Y) (hv : X + Y - 1 ≤ t) :
    (2 + t + (X + Y - 1)) / (2 * (1 + t)) ≤ 1 := by
  rw [show 2 + t + (X + Y - 1) = 1 + t + (X + Y) by ring]
  exact ratio_le (by linarith [ht.lo₁]) (by linarith)

/-- `-db/dZ = (2+t+v)/(2(1+t))`, as `b' = -(2+t+v)/(2(1+t)) Z'` -/
theorem HL_dbdZ (T : TrigLib) (ht : TriDots t X Y) :
    HasDerivAt (fun s => ang s X Y) (-1 / √(gramD t X Y)) t ∧
    HasDerivAt (fun s => sgnAng s X Y)
      (-((2 + t + (X + Y - 1)) / (2 * (1 + t))) * (-1 / √(gramD t X Y))) t := by
  refine ⟨T.angDeriv₁ t X Y ht, (B_deriv T ht).congr_deriv ?_⟩
  rw [show 2 + t + (X + Y - 1) = 1 + t + X + Y by ring]; ring

/-- `b cot b · (t - v) = b √D` -/
theorem b_cot (T : TrigLib) (ht : TriDots t X Y) :
    (t - (X + Y - 1)) * (sgnAng t X Y * cot (sgnAng t X Y)) = sgnAng t X Y * √(gramD t X Y) := by
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 ht.pos
  have e : rdot t X Y = t - (X + Y - 1) := by unfold rdot; ring
  rw [T.sgnArctan _ _ _ ht, e]
  rcases eq_or_ne (t - (X + Y - 1)) 0 with h0 | h0
  · rw [h0]; simp
  · have : cot (arctan ((t - (X + Y - 1)) / √(gramD t X Y))) =
        √(gramD t X Y) / (t - (X + Y - 1)) := by
      rw [cot_eq_cos_div_sin, ← inv_div (sin _), ← tan_eq_sin_div_cos, tan_arctan, inv_div]
    rw [this]; field_simp

/-- the second displayed derivative: `(1+t)^{1/3} b` with respect to `Z`, up to sign -/
theorem HL_dqdZ (T : TrigLib) (ht : TriDots t X Y) :
    HasDerivAt (fun s => (1 + s) ^ (1 / 3 : ℝ) * sgnAng s X Y)
      (-((1 + t) ^ (1 / 3 : ℝ) * (1 - (t - (X + Y - 1)) / (1 + t) *
        (1 / 2 - sgnAng t X Y * cot (sgnAng t X Y) / 3))) * (-1 / √(gramD t X Y))) t := by
  have h1 : 0 < 1 + t := by linarith [ht.lo₁]
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 ht.pos
  refine ((cube_deriv h1).mul (B_deriv T ht)).congr_deriv ?_
  have k := b_cot T ht
  generalize sgnAng t X Y * cot (sgnAng t X Y) = g at *
  have e : sgnAng t X Y = (t - (X + Y - 1)) * g / √(gramD t X Y) := by
    rw [k]; field_simp
  rw [e]; field_simp; ring

/-- and it is at most `1` for `t ≥ v` -/
theorem HL_dqdZ_le (T : TrigLib) (ht : TriDots t X Y) (hv : X + Y - 1 ≤ t) :
    1 - (t - (X + Y - 1)) / (1 + t) * (1 / 2 - sgnAng t X Y * cot (sgnAng t X Y) / 3) ≤ 1 := by
  have h1 : 0 < 1 + t := by linarith [ht.lo₁]
  have k := b_cot T ht
  have k2 := B_mul_F T ht hv
  have : 0 ≤ (t - (X + Y - 1)) / (1 + t) * (1 / 2 - sgnAng t X Y * cot (sgnAng t X Y) / 3) := by
    rw [div_mul_eq_mul_div]; apply div_nonneg _ h1.le
    linarith
  linarith

/-- For `C = 0`: `dR/dZ ≥ W_i - K/2 - |δd|/(1-t)`. -/
theorem HL_dR_zero (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) (hv : X + Y - 1 ≤ t) :
    ∃ g, HasDerivAt (fun s => VHL a b c 0 X Y s) (g * (-1 / √(gramD t X Y))) t ∧
      1.46 + 0.26 * a - (2.46 + 0.26 * b + 0.72 * c) / 2
        - |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| / (1 - t) ≤ g := by
  have h1 : 0 < 1 - t := by linarith [ht.hi₁]
  refine ⟨_, (VHL_deriv T ht 0).congr_deriv (by rw [div_eq_mul_inv, ← neg_mul_neg]; congr 1; ring), ?_⟩
  have r := HL_ratio ht hv
  rw [show 2 + t + (X + Y - 1) = 1 + t + X + Y by ring] at r
  have k := mul_le_mul_of_nonneg_left r
    (by linarith [h.h₂, h.h₃] : 0 ≤ 2.46 + 0.26 * b + 0.72 * c - 0)
  have m : (0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X) / (1 - t)
      ≤ |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| / (1 - t) := by gcongr; exact le_abs_self _
  linarith

/-- For `C > 0`, `K - C = λ(1+t)^{1/3} + K - K₀`: the same bound, up to the switch. -/
theorem HL_dR_pos (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) (hv : X + Y - 1 ≤ t)
    (hC : lamHL b c * (1 + t) ^ (1 / 3 : ℝ) ≤ 2.46 + 0.46 * c) :
    ∃ g, HasDerivAt (fun s => VHL a b c (2.46 + 0.46 * c - lamHL b c * (1 + s) ^ (1 / 3 : ℝ)) X Y s)
        (g * (-1 / √(gramD t X Y))) t ∧
      1.46 + 0.26 * a - (2.46 + 0.26 * b + 0.72 * c) / 2
        - |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| / (1 - t) ≤ g := by
  have h1 : 0 < 1 - t := by linarith [ht.hi₁]
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 ht.pos
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 - (t - (X + Y - 1)) / (1 + t) *
    (1 / 2 - sgnAng t X Y * cot (sgnAng t X Y) / 3) := ⟨_, rfl⟩
  have hQ1 : Q ≤ 1 := by rw [hQ]; exact HL_dqdZ_le T ht hv
  have d2 := (HL_dqdZ T ht).const_mul (lamHL b c)
  rw [← hQ] at d2
  refine ⟨1.46 + 0.26 * a + (2.46 + 0.26 * b + 0.72 * c) / 2
      - (0.26 * b + 0.26 * c) * ((1 + t + X + Y) / (2 * (1 + t)))
      - (0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X) / (1 - t)
      - lamHL b c * (1 + t) ^ (1 / 3 : ℝ) * Q, ?_, ?_⟩
  · refine ((VHL_deriv (a := a) (b := b) (c := c) T ht (2.46 + 0.46 * c)).add d2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
    · simp only [VHL, Pi.add_apply]; ring
    · field_simp; ring
  · have r := HL_ratio ht hv
    rw [show 2 + t + (X + Y - 1) = 1 + t + X + Y by ring] at r
    have k := mul_le_mul_of_nonneg_left r
      (by linarith [h.h₂, h.h₃] : 0 ≤ 0.26 * b + 0.26 * c)
    have q0 : 0 ≤ lamHL b c * (1 + t) ^ (1 / 3 : ℝ) :=
      mul_nonneg (lam_nonneg h.h₂ h.h₃) (rpow_nonneg (by linarith [ht.lo₁]) _)
    have k2 := mul_le_mul_of_nonneg_left hQ1 q0
    have m : (0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X) / (1 - t)
        ≤ |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| / (1 - t) := by gcongr; exact le_abs_self _
    linarith

/-- `A ≤ r s²/2 < .11 s` -/
theorem HL_A (h : Two a b c X Y) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 0.589) :
    Ar (rr X Y) s ≤ rr X Y * s ^ 2 / 2 ∧ rr X Y * s ^ 2 / 2 < 0.11 * s := by
  obtain ⟨hr, -, hr8, -⟩ := h.r2
  have hr1 : rr X Y ≤ 0.3536 := n_r1 hr8
  have hA1 := Ar_le hr.le hr8 s0.le (by linarith : s ≤ 0.73)
  have hS0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi s0.le (by linarith [pi_gt_three])
  constructor
  · have := one_sub_sq_div_two_le_cos (x := s)
    have g1 : rr X Y * (1 - cos s) ≤ rr X Y * (s ^ 2 / 2) := by gcongr; linarith
    have : 0 ≤ s * (rr X Y * sin s) ^ 3 / 9 := by positivity
    linarith
  · have : rr X Y * s ^ 2 ≤ 0.3536 * s ^ 2 := by gcongr
    have : 0 ≤ s * (0.589 - s) := mul_nonneg s0.le (by linarith)
    linarith

/-- `λ(1+v)^{1/3} < K₀` -/
theorem HL_lam_lt (h : Two a b c X Y) :
    lamHL b c * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) < 2.46 + 0.46 * c := by
  have ha := h.h₁; have hb := h.h₂; have hc := h.h₃; have hs := h.sum
  rw [show 1 + (X + Y - 1) = X + Y by ring, lamHL_mul hb hc h.W0.le]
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
  refine h5.trans_lt ?_
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc]

/-- the display for `t < v`: `R - R(v) ≥ L{W_i - K/2 - .2(K-K₀) - |δd|/(1-v)} ≥ 0` -/
theorem HL_below (T : TrigLib) (h : Two a b c X Y) (ht0 : -1 < t) (hh : HeightGe 0.63 t X Y)
    (hvt : t ≤ X + Y - 1) :
    let L := ang t X Y - ang (X + Y - 1) X Y
    let G := 1.46 + 0.26 * a - (2.46 + 0.26 * b + 0.72 * c) / 2
        - 0.2 * ((2.46 + 0.26 * b + 0.72 * c) - (2.46 + 0.46 * c))
        - |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| / (1 - (X + Y - 1))
    L * G ≤ VHL a b c (CHL b c t) X Y t - VHL a b c (CHL b c (X + Y - 1)) X Y (X + Y - 1) ∧
      0 ≤ L * G := by
  intro L G
  have ha := h.h₁; have hb := h.h₂; have hc := h.h₃; have hs := h.sum
  obtain ⟨hJ, hL, hB, hB0, ht⟩ := below_cube T h hvt ht0 hh
  have hl := lam_nonneg hb hc
  have b0 : sgnAng (X + Y - 1) X Y = 0 := by
    rw [T.sgnArctan _ _ _ (tri_v h)]; unfold rdot; ring_nf; simp
  have hlv := lam_v h
  have hCge : 2.46 + 0.46 * c - lamHL b c * (1 + t) ^ (1 / 3 : ℝ) ≤ CHL b c t := le_max_left _ _
  have hv1' : 0 < 1 - (X + Y - 1) := by linarith [h.v1]
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = |(0.46 + 0.26 * b - 0.72 * c) / 2 * (Y - X)| / (1 - (X + Y - 1)) :=
    ⟨_, rfl⟩
  have hκ1 : κ' ≤ 0.0344 / 0.74 := by
    rw [hκ']; exact div_le_div₀ (by norm_num) (skewHL h) (by norm_num) (by linarith [h.v1])
  have hκ0' : 0 ≤ κ' := by rw [hκ']; positivity
  have hG0 : 0 ≤ G := by simp only [G]; rw [← hκ']; norm_num at hκ1; linarith
  refine ⟨?_, mul_nonneg hL hG0⟩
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
  have hG : G = 1.46 + 0.26 * a - (2.46 + 0.26 * b + 0.72 * c) / 2
        - 0.2 * ((2.46 + 0.26 * b + 0.72 * c) - (2.46 + 0.46 * c)) - κ' := by rw [hκ']
  rw [hG]
  unfold VHL
  rw [b0]
  have hZ : ang t X Y = ang (X + Y - 1) X Y + L := by simp only [L]; ring
  change 0 ≤ (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y + (X + Y) ^ (1 / 3 : ℝ) * L at hJ
  change 0 ≤ L at hL
  change -(1.2 * L) ≤ sgnAng t X Y at hB
  clear_value L
  rw [hZ] at hE ⊢
  have k1 := mul_nonneg hl hJ
  have k2 : lamHL b c * (X + Y) ^ (1 / 3 : ℝ) * L ≤ (2.46 + 0.46 * c) * L := by gcongr
  have k3 := mul_nonneg (sub_nonneg.2 hCge) (neg_nonneg.2 hB0)
  have k4 : (0.26 * b + 0.26 * c) * -(1.2 * L) ≤ (0.26 * b + 0.26 * c) * sgnAng t X Y := by gcongr
  linarith

/-! ### An `HH` side free. `K = 2.92+.52y`, `y = (b+c)/2`, `T = (K/2.66)⁴ - 1`. -/
theorem HH_delta (b c : ℝ) : ((1.46 + 0.26 * b) - (1.46 + 0.26 * c)) / 2 = 0.13 * (b - c) := by ring

/-- the bounds displayed before (S2) -/
theorem HH_bounds (h : Two a b c X Y) :
    max a ((b + c) / 2) ≤ X + Y - 1 ∧ X + Y - 1 ≤ a + (b + c) / 2 ∧
    a + (b + c) / 2 - 3 * a * ((b + c) / 2) ≤ X + Y - 1 ∧ |Y - X| ≤ |b - c| / 2 ∧
    0.25 - 0.5 * (X + Y - 1) ≤ (1 - X) * (1 - Y) :=
  ⟨max_le (by linarith [h.va, h.h₂, h.h₃]) h.vy, h.vlin, by linarith [h.vlo], h.dabs, h.H1⟩

/-- (S2) -/
theorem S2 (h : Two a b c X Y) (ht : TriDots t X Y) :
    √(gramD (X + Y - 1) X Y) ^ 2 = 2 * (1 + (X + Y - 1)) * ((1 - X) * (1 - Y)) ∧
    √(gramD t X Y) ^ 2 = √(gramD (X + Y - 1) X Y) ^ 2
      + 2 * ((1 - X) * (1 - Y)) * (t - (X + Y - 1)) - (t - (X + Y - 1)) ^ 2 := by
  have e : √(gramD (X + Y - 1) X Y) ^ 2 = 2 * (1 + (X + Y - 1)) * ((1 - X) * (1 - Y)) := by
    rw [sq_sqrt (tri_v h).pos.le, F0_sq]; ring
  refine ⟨e, ?_⟩
  rw [e, sq_sqrt ht.pos.le, gram_eq]; ring

/-- the switch dot `T`, and `v < T ≤` contact dot -/
noncomputable def TT (y : ℝ) : ℝ := ((2.92 + 0.52 * y) / 2.66) ^ 4 - 1
theorem HH_T (T : TrigLib) (h : Two a b c X Y) :
    X + Y - 1 < TT ((b + c) / 2) ∧ TT ((b + c) / 2) ≤ contact (1 + b) (1 + c) := by
  have hb := h.h₂; have hc := h.h₃
  constructor
  · have := base4 (x := b + c) (by linarith)
    unfold TT; rw [show 0.52 * ((b + c) / 2) = 0.26 * (b + c) by ring]; linarith [h.v1]
  · have h1 := contact_lo T hb hc (by linarith [h.h₁, h.sum])
    have h2 := K4_le (y := (b + c) / 2) (by linarith) (by linarith [h.h₁, h.sum])
    unfold TT
    nlinarith [sq_nonneg (b - c), mul_nonneg (add_nonneg hb hc) (by linarith [h.h₁, h.sum] : 0 ≤ 0.26 - (b + c))]
/-- `T` is where the coefficient `C` vanishes -/
theorem HH_T_switch {y : ℝ} (hy : 0 ≤ y) : 2.66 * (1 + TT y) ^ (1 / 4 : ℝ) = 2.92 + 0.52 * y := by
  unfold TT
  rw [show 1 + (((2.92 + 0.52 * y) / 2.66) ^ 4 - 1) = ((2.92 + 0.52 * y) / 2.66) ^ 4 by ring,
    ← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num; field_simp

/-- `F ∂_t R = -W_i + K(1+v)/(2(1+t)) + δd/(1-t) - .295 ε F` for `C = 0` -/
theorem HH_deriv (T : TrigLib) (ht : TriDots t X Y) (w P ε : ℝ) :
    HasDerivAt (fun s => VHH w P (0.295 * ε) b c 0 X Y s)
      ((-w + (2.92 + 0.26 * (b + c)) * (1 + (X + Y - 1)) / (2 * (1 + t))
        + 0.13 * (b - c) * (Y - X) / (1 - t) - 0.295 * ε * √(gramD t X Y)) / √(gramD t X Y)) t := by
  have hF : 0 < √(gramD t X Y) := sqrt_pos.2 ht.pos
  have := (((((((T.angDeriv₁ t X Y ht).const_mul (w + (2.92 + 0.26 * (b + c)) / 2)).add
    ((B_deriv T ht).const_mul (2.92 + 0.26 * (b + c) - 0))).add
    ((EE_deriv T ht).const_mul (0.13 * (b - c)))).sub_const
    ((w + 2.92 + 0.26 * (b + c)) * Astar)).add_const P).add
    (((hasDerivAt_id t).const_sub (contact (1 + b) (1 + c))).const_mul (0.295 * ε)))
  refine this.congr_deriv ?_
  have h1 : (1 - t) ≠ 0 := by linarith [ht.hi₁]
  have h2 : (1 + t) ≠ 0 := by linarith [ht.lo₁]
  field_simp; ring

/-- `K/(2(1+T)) = 2.66⁴/(2K³) ≤ 1.006 - .48y` -/
theorem HH_chord {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 0.13) :
    (2.92 + 0.52 * y) / (2 * (1 + TT y)) = 2.66 ^ 4 / (2 * (2.92 + 0.52 * y) ^ 3) ∧
    2.66 ^ 4 / (2 * (2.92 + 0.52 * y) ^ 3) ≤ 1.006 - 0.48 * y := by
  have hK : 0 < 2.92 + 0.52 * y := by linarith
  constructor
  · unfold TT
    rw [show 1 + (((2.92 + 0.52 * y) / 2.66) ^ 4 - 1) = ((2.92 + 0.52 * y) / 2.66) ^ 4 by ring]
    field_simp
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy), mul_nonneg (mul_nonneg hy0 (sub_nonneg.2 hy)) hy0,
      mul_nonneg (mul_nonneg (mul_nonneg hy0 (sub_nonneg.2 hy)) hy0) hy0]

theorem HH_skew (h : Two a b c X Y) (ht : t ≤ 0.63) :
    0 ≤ 0.13 * (b - c) * (Y - X) ∧ 0.13 * (b - c) * (Y - X) / (1 - t) < 0.012 := by
  refine ⟨(skew_bd h).1, ?_⟩
  rw [div_lt_iff₀ (by linarith)]; linarith [(skew_bd h).2]

/-- `.5 < F ≤ .75` on `[.45,.63] × [.5,.63]²` -/
theorem HH_F (hx0 : 0.5 ≤ X) (hx1 : X ≤ 0.63) (hy0 : 0.5 ≤ Y) (hy1 : Y ≤ 0.63) (h1 : 0.45 ≤ t)
    (h2 : t ≤ 0.63) : 0.5 < √(gramD t X Y) ∧ √(gramD t X Y) ≤ 0.75 := by
  constructor
  · apply lt_sqrt_of_sq_lt
    have hc : gramD t X Y = (0.63 - t) * (50 / 9) * gramD 0.45 X Y + (t - 0.45) * (50 / 9) * gramD 0.63 X Y
          + (0.63 - t) * (t - 0.45) := by unfold gramD; ring
    have p1 := mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1)
    have p2 := mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hy0)
    have p3 := mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx0)
    have p4 := mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hy0)
    have g1 : 0.26 ≤ gramD 0.45 X Y := by unfold gramD; nlinarith
    have g2 : 0.26 ≤ gramD 0.63 X Y := by unfold gramD; nlinarith
    have a1 := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ (0.63 - t) * (50 / 9))
    have a2 := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ (t - 0.45) * (50 / 9))
    have a3 := mul_nonneg (by linarith : 0 ≤ 0.63 - t) (by linarith : 0 ≤ t - 0.45)
    rw [hc]; norm_num; linarith
  · rw [sqrt_le_left (by norm_num), gramD_eq]
    have : (1 - X ^ 2) * (1 - Y ^ 2) ≤ 0.75 * 0.75 := by gcongr <;> nlinarith
    have := sq_nonneg (t - X * Y)
    linarith

/-- the printed upper bound for `F ∂_t R`, and its sign, for `t ≥ T` -/
theorem HH_upper (h : Two a b c X Y) (h1 : TT ((b + c) / 2) ≤ t) (h2 : t ≤ 0.63) {w : ℝ} :
    (-w + (2.92 + 0.26 * (b + c)) * (1 + (X + Y - 1)) / (2 * (1 + t))
        + 0.13 * (b - c) * (Y - X) / (1 - t) - 0.295 * 1 * √(gramD t X Y)
      ≤ -w + 1.006 + 1.006 * a + 0.526 * ((b + c) / 2) + 0.012 - 0.145) ∧
    (-w + (2.92 + 0.26 * (b + c)) * (1 + (X + Y - 1)) / (2 * (1 + t))
        + 0.13 * (b - c) * (Y - X) / (1 - t) - 0.295 * (-1) * √(gramD t X Y)
      ≤ -w + 1.006 + 1.006 * a + 0.526 * ((b + c) / 2) + 0.012 + 0.22125) := by
  have ha := h.h₁
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  have hb4 := base4 (x := b + c) (by linarith)
  have h45 : 0.45 ≤ t := by
    unfold TT at h1; rw [show 0.52 * ((b + c) / 2) = 0.26 * (b + c) by ring] at h1; linarith
  obtain ⟨f0, f1⟩ := HH_F h.X0 h.X1 h.Y0 h.Y1 h45 h2
  have sk := (HH_skew h h2).2
  have hv := h.vlin
  obtain ⟨e1, e2⟩ := HH_chord hy0 hy1
  rw [show 2.92 + 0.26 * (b + c) = 2.92 + 0.52 * ((b + c) / 2) by ring]
  generalize (b + c) / 2 = y at *
  have hT : 0 < 1 + TT y := by unfold TT; ring_nf; positivity
  have k : (2.92 + 0.52 * y) * (1 + (X + Y - 1)) / (2 * (1 + t)) ≤ 1.006 + 1.006 * a + 0.526 * y := by
    have k1 : (2.92 + 0.52 * y) / (2 * (1 + t)) ≤ (2.92 + 0.52 * y) / (2 * (1 + TT y)) := by gcongr
    have k2 : (2.92 + 0.52 * y) / (2 * (1 + t)) ≤ 1.006 - 0.48 * y := by linarith
    have k3 : (2.92 + 0.52 * y) / (2 * (1 + t)) * (1 + (X + Y - 1)) ≤ (1.006 - 0.48 * y) * (1 + (a + y)) := by
      gcongr
      · linarith [h.v0]
      · linarith
    have k4 : (1.006 - 0.48 * y) * (1 + (a + y)) ≤ 1.006 + 1.006 * a + 0.526 * y := by
      nlinarith [mul_nonneg ha hy0, sq_nonneg y]
    rw [mul_div_right_comm]; linarith
  constructor <;> linarith
theorem HH_upper_neg {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26) :
    -(1 + 0.72 * a) + 1.006 + 1.006 * a + 0.526 * y + 0.012 - 0.145 < 0 ∧
    -(1.46 + 0.26 * a) + 1.006 + 1.006 * a + 0.526 * y + 0.012 + 0.22125 < 0 := by
  constructor <;> linarith

/-- The skew term `δ(α_j - α_k)` is nonnegative. -/
theorem HH_skew_nonneg (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) :
    0 ≤ 0.13 * (b - c) * (ang X Y t - ang Y t X) := EE_sign T ht (skew_bd h).1

/-! ### The final comparisons -/
theorem cmp_HHH (a : ℝ) : 0.74 * (0.0515 - 0.117 * a) < 0.03994 - 0.107 * a + 0.37 * a ^ 2 := by
  nlinarith [sq_nonneg (a - 0.0276)]
theorem cmp_LHH (a : ℝ) :
    0.74 * (0.0086 + 0.022 * 0.13) + 0.295 / 48 < 0.02229 - 0.023 * a + 0.076 * a ^ 2 := by
  nlinarith [sq_nonneg (a - 0.1513)]
/-- the last two terms of (S3) for `t ≤ v` -/
theorem cost_below {a y v J q ε : ℝ} (hv : v ≤ a + y) (hε : ε = 1 ∨ ε = -1)
    (hJ : 2.66 * |J| ≤ 0.0086) (q0 : 0 ≤ q) (q1 : 0.295 * q ≤ 0.0098 * (1 + v)) :
    -(0.0184 + 0.0098 * (a + y)) ≤ 2.66 * J - 0.295 * ε * q := by
  have := neg_abs_le J
  rcases hε with rfl | rfl <;> linarith
theorem R0_HHH_low (a : ℝ) : 0.032 < 0.03994 - 0.107 * a + 0.37 * a ^ 2 := by
  nlinarith [sq_nonneg (a - 0.1446)]
theorem cmp_HHH_below {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26) :
    0 < 0.032 - (0.0184 + 0.0098 * (a + y)) - 0.006 * 0.60 := by linarith
theorem cmp_LHH_pos (a : ℝ) : 0.0184 + 0.0098 * a < 0.02229 - 0.023 * a + 0.076 * a ^ 2 := by
  nlinarith [sq_nonneg (a - 0.2158)]
/-- the expansion, with the dropped term `1.08ay(.05-.077a)` -/
theorem cmp_LHH_expand (a y : ℝ) :
    (0.02229 - 0.023 * a + 0.076 * a ^ 2 + 0.121 * a ^ 3 + 0.293 * y - 0.235 * y ^ 2)
      + (0.0085 - 0.05 * a - 0.52 * y + 0.077 * a ^ 2) * (0.60 - 1.08 * y)
      - (0.0184 + 0.0098 * (a + y))
    = 0.00899 - 0.0628 * a - 0.03798 * y + 0.1222 * a ^ 2 + 0.3266 * y ^ 2 + 0.121 * a ^ 3
      + 1.08 * a * y * (0.05 - 0.077 * a) := by ring
theorem cube_tangent {a : ℝ} (ha : 0 ≤ a) : 3 * 0.19 ^ 2 * a - 2 * 0.19 ^ 3 ≤ a ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a - 0.19)) (by linarith : 0 ≤ a + 0.38)]
theorem cmp_LHH_neg {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    0 < 0.00899 - 0.0628 * a - 0.03798 * y + 0.1222 * a ^ 2 + 0.3266 * y ^ 2 + 0.121 * a ^ 3 := by
  nlinarith [cube_tangent ha, sq_nonneg (a - 0.2034), sq_nonneg (y - 0.0581)]

end KeplerHand.Supported
