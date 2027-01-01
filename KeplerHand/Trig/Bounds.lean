module

public import KeplerHand.Trig.Angles

/-! Proofs of the bounds in `Contracts/Trig.lean`: height condition, ranges of `D`, the contact dot. -/

@[expose] public section

open Real
namespace KeplerHand

/-- Schur's inequality in the form used for Leibniz's bound. -/
theorem trig_schur {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (p + q + r) * (2 * (p * q + q * r + r * p) - (p ^ 2 + q ^ 2 + r ^ 2)) ≤ 9 * (p * q * r) := by
  have key : ∀ p q r : ℝ, 0 ≤ r → r ≤ q → q ≤ p →
      0 ≤ p * (p - q) * (p - r) + q * (q - p) * (q - r) + r * (r - p) * (r - q) := by
    intro p q r h0 h1 h2
    have e : p * (p - q) * (p - r) + q * (q - p) * (q - r) + r * (r - p) * (r - q)
      = (p - q) ^ 2 * (p + q - r) + r * ((p - r) * (q - r)) := by ring
    rw [e]
    have := mul_nonneg h0 (mul_nonneg (by linarith : 0 ≤ p - r) (by linarith : 0 ≤ q - r))
    have := mul_nonneg (sq_nonneg (p - q)) (by linarith : 0 ≤ p + q - r)
    linarith
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3
  · nlinarith [key r q p hp h1 h2]
  · nlinarith [key r q p hp h1 h2]
  · nlinarith [key q r p hp h3 h2]
  · nlinarith [key q p r hr h3 h1]
  · nlinarith [key r p q hq h1 h3]
  · nlinarith [key p r q hq h2 h3]
  · nlinarith [key p q r hr h2 h1]
  · nlinarith [key p q r hr h2 h1]

theorem heightDot : HeightDot := by
  intro h a b c h0 h1 ha hb hc hH
  obtain ⟨hD, hH⟩ := hH
  have hT := triDotsOfLe a b c ha hb hc hD
  have hM := hT.gramM2_pos
  have hle : h ^ 2 * gramM2 a b c ≤ (1 - h ^ 2) * gramD a b c := by
    unfold gramM2; linarith
  have hh : 0 < 1 - h ^ 2 := by nlinarith
  have one : ∀ a b c : ℝ, TriDots a b c → h ^ 2 * gramM2 a b c ≤ (1 - h ^ 2) * gramD a b c →
      2 * h ^ 2 - 1 ≤ a := by
    intro a b c hT hle
    have hM := hT.gramM2_pos
    have h1 := sub_pos.2 hT.hi₁
    have e : gramD a b c * (1 - a) = (1 + a) * gramM2 a b c - (1 - a) * rdot a b c ^ 2 := by
      unfold gramM2; linear_combination (1 - a) * gramD_add_rdot_sq a b c
    have h2 : h ^ 2 * gramM2 a b c * (1 - a) ≤ (1 - h ^ 2) * ((1 + a) * gramM2 a b c) := by
      calc _ ≤ (1 - h ^ 2) * gramD a b c * (1 - a) := by gcongr
        _ = (1 - h ^ 2) * ((1 + a) * gramM2 a b c - (1 - a) * rdot a b c ^ 2) := by
          rw [mul_assoc, e]
        _ ≤ _ := by
          gcongr
          have : 0 ≤ (1 - a) * rdot a b c ^ 2 := by positivity
          linarith
    have h3 : 0 ≤ (a - (2 * h ^ 2 - 1)) * gramM2 a b c := by linarith
    have := nonneg_of_mul_nonneg_left h3 hM
    linarith
  refine ⟨hT, hle, one a b c hT hle, one b c a hT.rot (by rwa [gramD_rot, gramM2_rot]),
    one c a b hT.rot.rot (by rwa [gramD_rot, gramD_rot, gramM2_rot, gramM2_rot]), ?_⟩
  have h1 := sub_pos.2 hT.hi₁
  have h2 := sub_pos.2 hT.hi₂
  have h3 := sub_pos.2 hT.hi₃
  have hS := trig_schur h1.le h2.le h3.le
  rw [← gramD_add_gramM2] at hS
  have e : gramM2 a b c = 2 * ((1 - a) * (1 - b) * (1 - c)) := rfl
  set s := (1 - a) + (1 - b) + (1 - c) with hs
  have hspos : 0 < s := by positivity
  have h4 : gramM2 a b c ≤ (1 - h ^ 2) * (gramD a b c + gramM2 a b c) := by linarith
  have h5 : s * gramM2 a b c ≤ (9 / 2 * (1 - h ^ 2)) * gramM2 a b c := by
    calc s * gramM2 a b c ≤ s * ((1 - h ^ 2) * (gramD a b c + gramM2 a b c)) := by gcongr
      _ = (1 - h ^ 2) * (s * (gramD a b c + gramM2 a b c)) := by ring
      _ ≤ (1 - h ^ 2) * (9 * ((1 - a) * (1 - b) * (1 - c))) := by gcongr
      _ = _ := by rw [e]; ring
  exact le_of_mul_le_mul_right h5 hM

theorem height63 : Height63 := by
  intro a b c ha hb hc hH
  obtain ⟨hT, h1, h2, h3, h4, h5⟩ := heightDot 0.63 a b c (by norm_num) (by norm_num) ha hb hc hH
  have hM := hT.gramM2_pos
  have e : gramM2 a b c = 2 * ((1 - a) * (1 - b) * (1 - c)) := rfl
  norm_num at h1 h2 h3 h4 h5
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

theorem angLower : AngLower := by
  intro a b c h ha hb hc hD
  have hP := h.sq₂
  have hQ := h.sq₃
  have hp := Real.sqrt_pos.2 hP
  have hq := Real.sqrt_pos.2 hQ
  have hb1 : 0 < 1 + b := by linarith [h.lo₂]
  have hc1 : 0 < 1 + c := by linarith [h.lo₃]
  have hb2 := sub_pos.2 h.hi₂
  have hc2 := sub_pos.2 h.hi₃
  -- the cosine is below `.8487`
  have hN : (a - b * c) < 0.8487 * (√(1 - b ^ 2) * √(1 - c ^ 2)) := by
    by_contra hneg
    push Not at hneg
    have h0 : 0 < 0.8487 * (√(1 - b ^ 2) * √(1 - c ^ 2)) := by positivity
    have hsq : (0.8487 * (√(1 - b ^ 2) * √(1 - c ^ 2))) ^ 2 ≤ (a - b * c) ^ 2 := by
      gcongr
    rw [mul_pow, mul_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le] at hsq
    rcases le_total (b + c) 0.63 with hs | hs
    · have e := gramD_eq a b c
      have h1 : 1.316 * 0.37 * ((1 - b) * (1 - c)) ≤ gramD a b c := by
        have : 0 ≤ (0.63 - a) * ((1 - b) * (1 - c)) :=
          mul_nonneg (by linarith) (by positivity)
        nlinarith
      have h2 : (1 + b) * (1 + c) ≤ 1.315 ^ 2 := by nlinarith [sq_nonneg (b - c)]
      have h3 : 0 < (1 - b) * (1 - c) := by positivity
      have h4 : (1 - b ^ 2) * (1 - c ^ 2) = ((1 + b) * (1 + c)) * ((1 - b) * (1 - c)) := by ring
      have h5 : (1 - b ^ 2) * (1 - c ^ 2) ≤ 1.315 ^ 2 * ((1 - b) * (1 - c)) := by
        rw [h4]; gcongr
      norm_num at *
      nlinarith
    · have b0 : 0 ≤ b := by linarith
      have c0 : 0 ≤ c := by linarith
      set m := b * c with hm
      have m0 : 0 ≤ m := mul_nonneg b0 c0
      have m1 : m ≤ 0.63 * 0.63 := by rw [hm]; gcongr
      have hms : 0.63 * (b + c) ≤ m + 0.63 ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc)]
      have hs2 : (0.63 * (b + c)) ^ 2 ≤ (m + 0.63 ^ 2) ^ 2 := by gcongr
      have hPQ : (1 - b ^ 2) * (1 - c ^ 2) = (1 + m) ^ 2 - (b + c) ^ 2 := by rw [hm]; ring
      have hN2 : (a - m) ^ 2 ≤ (0.63 - m) ^ 2 := by
        have : 0 < a - m := lt_of_lt_of_le h0 hneg
        gcongr
      rw [hPQ] at hsq
      norm_num at *
      nlinarith [mul_nonneg m0 (sub_nonneg.2 m1)]
  have hlt : (a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2)) < cos 0.55 := by
    have h1 : (a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2)) < 0.8487 := by
      rwa [div_lt_iff₀ (by positivity)]
    have h2 := Real.one_sub_sq_div_two_le_cos (x := 0.55)
    norm_num at h1 h2 ⊢
    linarith
  rw [← cosAng a b c h] at hlt
  by_contra hneg
  push Not at hneg
  have := Real.cos_le_cos_of_nonneg_of_le_pi (angRange a b c h).1.le
    (by linarith [Real.pi_gt_three]) hneg
  linarith

/-! ### Ranges of `D` -/

theorem gramLeOne : GramLeOne := by
  intro a b c ha _ _
  rw [abs_le] at ha
  unfold gramD
  nlinarith [sq_nonneg a, mul_nonneg (by linarith : 0 ≤ 1 + a) (sq_nonneg (b - c)),
    mul_nonneg (by linarith : 0 ≤ 1 - a) (sq_nonneg (b + c))]

theorem gramConcave : GramConcave := by
  intro b c
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  simp only [smul_eq_mul]
  unfold gramD
  have : t = 1 - s := by linarith
  subst this
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))]

theorem sqrtGramConcave : SqrtGramConcave := by
  intro b c S hS h
  refine ⟨hS, ?_⟩
  intro x hx y hy s t hs ht hst
  have h1 := Real.strictConcaveOn_sqrt.concaveOn.2 (h x hx) (h y hy) hs ht hst
  exact h1.trans (Real.sqrt_le_sqrt ((gramConcave b c).2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst))

theorem gramD_seg {m a₀ a₁ a b c : ℝ} (h0 : a₀ ≤ a) (h1 : a ≤ a₁) (e0 : m ≤ gramD a₀ b c)
    (e1 : m ≤ gramD a₁ b c) : m ≤ gramD a b c :=
  (le_min e0 e1).trans ((gramConcave b c).min_le_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _)
    ⟨h0, h1⟩)

theorem gramBox : GramBox := by
  intro m a₀ a₁ b₀ b₁ c₀ c₁ a b c ha ha' hb hb' hc hc' h1 h2 h3 h4 h5 h6 h7 h8
  have k : ∀ x : ℝ, m ≤ gramD x b₀ c₀ → m ≤ gramD x b₀ c₁ → m ≤ gramD x b₁ c₀ →
      m ≤ gramD x b₁ c₁ → m ≤ gramD x b c := by
    intro x h1 h2 h3 h4
    rw [← gramD_rot]
    refine gramD_seg hb hb' ?_ ?_
    · rw [← gramD_rot]
      exact gramD_seg hc hc' (by rwa [← gramD_rot]) (by rwa [← gramD_rot])
    · rw [← gramD_rot]
      exact gramD_seg hc hc' (by rwa [← gramD_rot]) (by rwa [← gramD_rot])
  exact gramD_seg ha ha' (k _ h1 h2 h3 h4) (k _ h5 h6 h7 h8)

theorem gramThreeRows : GramThreeRows := by
  intro a b c ha ha' hb hb' hc hc'
  have hD : 0.59 ^ 2 ≤ gramD a b c := by
    refine gramBox _ _ _ _ _ _ _ a b c ha ha' hb hb' hc hc' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (unfold gramD; norm_num)
  norm_num at *
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩, Real.le_sqrt_of_sq_le (by norm_num; linarith), ?_⟩
  exact gramLeOne a b c (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩)

/-! ### The contact dot -/

theorem dotLeContact : DotLeContact := by
  intro n p hp i j hij
  have hi : 0 < ‖p i‖ := lt_of_lt_of_le one_pos (hp.one_le i)
  have hj : 0 < ‖p j‖ := lt_of_lt_of_le one_pos (hp.one_le j)
  have hs := hp.sep i j hij
  rw [dist_eq_norm] at hs
  have h2 := norm_sub_sq_real (p i) (p j)
  have h3 : 1 ≤ ‖p i - p j‖ ^ 2 := by nlinarith
  unfold dot dir lift contact
  rw [real_inner_smul_left, real_inner_smul_right, add_sub_cancel, add_sub_cancel,
    le_div_iff₀ (by positivity)]
  have : ‖p i‖⁻¹ * (‖p j‖⁻¹ * inner ℝ (p i) (p j)) * (2 * ‖p i‖ * ‖p j‖)
      = 2 * inner ℝ (p i) (p j) := by field_simp
  rw [this]; linarith

theorem contactExpand : ContactExpand := by
  intro a b ha hb
  unfold contact
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  field_simp
  ring

theorem contact_le_right {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.26) (hb : 0 ≤ b) (hb' : b ≤ 0.26) :
    contact (1 + a) (1 + b) ≤ 0.63 + 0.216 * a := by
  unfold contact
  rw [div_le_iff₀ (by positivity)]
  norm_num at *
  nlinarith [mul_nonneg hb (sub_nonneg.2 hb'), mul_nonneg ha (sub_nonneg.2 ha'),
    mul_nonneg ha hb, mul_nonneg ha (sub_nonneg.2 hb'), mul_nonneg hb (sub_nonneg.2 ha'),
    mul_nonneg (mul_nonneg ha (sub_nonneg.2 ha')) hb]

theorem contactBounds : ContactBounds := by
  intro a b ha ha' hb hb'
  have hab := mul_nonneg ha hb
  have hd : 0 < 2 * (1 + a) * (1 + b) := by positivity
  have c1 : (3 + a + b) / (2 * (1 + a) * (1 + b)) ≤ 1.5 := by
    rw [div_le_iff₀ hd]; norm_num; nlinarith
  have c2 : 1.10 ≤ (3 + a + b) / (2 * (1 + a) * (1 + b)) := by
    rw [le_div_iff₀ hd]; norm_num at *
    nlinarith [mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb')]
  have e := contactExpand a b ha hb
  have l1 := mul_le_mul_of_nonneg_right c1 hab
  have l2 := mul_le_mul_of_nonneg_right c2 hab
  have r1 := contact_le_right ha ha' hb hb'
  have r2 := contact_le_right hb hb' ha ha'
  rw [contact_comm] at r2
  refine ⟨by linarith, by linarith, r1, r2, ?_, ?_⟩
  · unfold contact
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - b)]
  · have : (0.216 : ℝ) * a ≤ 0.216 * 0.26 := by gcongr
    unfold contact
    rw [div_lt_iff₀ (by positivity)]
    norm_num at *
    nlinarith [mul_nonneg hb (sub_nonneg.2 hb'), mul_nonneg ha (sub_nonneg.2 ha'),
      mul_nonneg ha hb, mul_nonneg ha (sub_nonneg.2 hb'), mul_nonneg hb (sub_nonneg.2 ha'),
      mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb')]

theorem contactSmall : ContactSmall := by
  intro a b ha hb hab'
  have hab := mul_nonneg ha hb
  have hd : 0 < 2 * (1 + a) * (1 + b) := by positivity
  have c2 : 1.25 ≤ (3 + a + b) / (2 * (1 + a) * (1 + b)) := by
    rw [le_div_iff₀ hd]; norm_num at *
    nlinarith [sq_nonneg (a - b)]
  have e := contactExpand a b ha hb
  have l2 := mul_le_mul_of_nonneg_right c2 hab
  exact ⟨by linarith, by norm_num at *; linarith⟩

theorem contactDeriv : ContactDeriv := by
  intro x y hx hy
  have h1 : HasDerivAt (fun x : ℝ => (x ^ 2 + y ^ 2 - 1) / (2 * x * y)) _ x :=
    ((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).sub_const 1).div
      (((hasDerivAt_id x).const_mul 2).mul_const y) (by simp; exact ⟨hx.ne', hy.ne'⟩)
  refine h1.congr_deriv ?_
  simp
  field_simp
  ring

theorem contactSlope : ContactSlope := by
  intro x x' y h1 h2 h3 h4 h5
  have hx : 0 < x := by linarith
  have hx' : 0 < x' := by linarith
  have hy : 0 < y := by linarith
  have e : contact x' y - contact x y
      = (x' - x) * ((x * x' - (y ^ 2 - 1)) / (2 * (x * x') * y)) := by
    unfold contact; field_simp; ring
  have hd := sub_nonneg.2 h2
  have hxx : 1 ≤ x * x' := by nlinarith
  have hden : 0 < 2 * (x * x') * y := by positivity
  have lo : 0.163 ≤ (x * x' - (y ^ 2 - 1)) / (2 * (x * x') * y) := by
    rw [le_div_iff₀ hden]
    have k1 : 0 ≤ (x * x' - 1) * (1 - 0.326 * y) :=
      mul_nonneg (by linarith) (by norm_num at *; linarith)
    norm_num at *
    nlinarith
  have hi : (x * x' - (y ^ 2 - 1)) / (2 * (x * x') * y) ≤ 0.5 := by
    rw [div_le_iff₀ hden]
    have : x * x' * 1 ≤ x * x' * y := by gcongr
    nlinarith
  rw [e]
  have l1 := mul_le_mul_of_nonneg_left lo hd
  have l2 := mul_le_mul_of_nonneg_left hi hd
  have l0 : 0 ≤ (x' - x) * 0.163 := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

theorem contactMean : ContactMean := by
  intro a b ha hb
  unfold contact
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  set x := 1 + a with hx
  set y := 1 + b with hy
  have hm : 1 + (a + b) / 2 = (x + y) / 2 := by rw [hx, hy]; ring
  rw [hm]
  have hxy : 1 ≤ x * y := by rw [hx, hy]; nlinarith [mul_nonneg ha hb]
  have e : (x ^ 2 + y ^ 2 - 1) / (2 * x * y) = ((x + y) ^ 2 - 1) / (2 * (x * y)) - 1 := by
    field_simp; ring
  have e' : 1 - 1 / (2 * ((x + y) / 2) ^ 2) = ((x + y) ^ 2 - 1) / (2 * ((x + y) / 2) ^ 2) - 1 := by
    field_simp; ring
  rw [e, e']
  have n0 : 0 ≤ (x + y) ^ 2 - 1 := by nlinarith
  have : 2 * (x * y) ≤ 2 * ((x + y) / 2) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  gcongr

end KeplerHand
