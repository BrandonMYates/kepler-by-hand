module

public import KeplerHand.Contracts.Circle

/-! Proofs of the contracts in `Contracts/Circle.lean` (Chapter 2, Section 3): coordinates on a
circle, one cap at a time, two contacts suffice. The curvature statements are in `CircleCurv`. -/

@[expose] public section

open Filter Topology Real
namespace KeplerHand

theorem IsComp.rot {x₁ x₂ x₃ : ℝ} (H : IsComp x₁ x₂ x₃) : IsComp x₂ x₃ x₁ :=
  ⟨H.2.1, H.2.2.1, H.1, by linarith [H.2.2.2]⟩

theorem cos_pos_of_abs {x : ℝ} (H : |x| < π / 2) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 H).1], (abs_lt.1 H).2⟩

theorem IsComp.sin_eq {x₁ x₂ x₃ : ℝ} (H : IsComp x₁ x₂ x₃) :
    sin x₁ = cos x₂ * cos x₃ - sin x₂ * sin x₃ := by
  rw [← cos_add, show x₂ + x₃ = π / 2 - x₁ by linarith [H.2.2.2], cos_pi_div_two_sub]

theorem IsComp.cos_eq {x₁ x₂ x₃ : ℝ} (H : IsComp x₁ x₂ x₃) :
    cos x₁ = sin x₂ * cos x₃ + cos x₂ * sin x₃ := by
  rw [← sin_add, show x₂ + x₃ = π / 2 - x₁ by linarith [H.2.2.2], sin_pi_div_two_sub]

theorem circS_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x : ℝ) : 0 < circS h x := by
  have : 0 < 1 - h ^ 2 := by nlinarith
  unfold circS; positivity

theorem circS_eq (h x : ℝ) : circS h x = h ^ 2 * cos x ^ 2 + sin x ^ 2 := by
  unfold circS; linear_combination (-h ^ 2) * sin_sq_add_cos_sq x

theorem circT_eq (h x : ℝ) : circT h x = 2 * circS h x - 1 := by
  unfold circS circT; linear_combination (-2 * (1 - h ^ 2)) * sin_sq_add_cos_sq x

theorem circT_gt {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x : ℝ) : -1 < circT h x := by
  rw [circT_eq]; linarith [circS_pos h0 h1 x]

theorem sqrt_aux {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) :
    √(1 + (tan x / h) ^ 2) = √(circS h x) / (h * cos x) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm,
    Real.mul_self_sqrt (circS_pos h0 h1 x).le, circS_eq, tan_eq_sin_div_cos]
  field_simp

theorem cos_circB {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) :
    cos (circB h x) = h * cos x / √(circS h x) := by
  rw [circB, Real.cos_arctan, sqrt_aux h0 h1 c, one_div_div]

theorem sin_circB {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) :
    sin (circB h x) = sin x / √(circS h x) := by
  rw [circB, Real.sin_arctan, sqrt_aux h0 h1 c, tan_eq_sin_div_cos]
  have := Real.sqrt_pos.2 (circS_pos h0 h1 x)
  field_simp

theorem circT_id {h x₁ x₂ x₃ : ℝ} (H : IsComp x₁ x₂ x₃) :
    1 + circT h x₁ - circT h x₂ - circT h x₃ = 4 * (1 - h ^ 2) * sin x₁ * cos x₂ * cos x₃ := by
  unfold circT
  rw [H.sin_eq, H.cos_eq]
  have a := sin_sq_add_cos_sq x₂
  have b := sin_sq_add_cos_sq x₃
  have a' : sin x₂ ^ 2 = 1 - cos x₂ ^ 2 := by linarith
  have b' : sin x₃ ^ 2 = 1 - cos x₃ ^ 2 := by linarith
  ring_nf
  rw [a', b']; ring

theorem one_sub_circT_sq (h x : ℝ) :
    1 - circT h x ^ 2 = 4 * (1 - h ^ 2) * cos x ^ 2 * circS h x := by
  have : circT h x = 2 * circS h x - 1 := circT_eq h x
  have e : 1 - circT h x = 2 * (1 - h ^ 2) * cos x ^ 2 := by unfold circT; ring
  calc _ = (1 - circT h x) * (1 + circT h x) := by ring
    _ = _ := by rw [e, this]; ring

theorem circB_add_pos {h x y : ℝ} (h0 : 0 < h) (hx : |x| < π / 2) (hy : |y| < π / 2)
    (s : 0 < x + y) : 0 < circB h x + circB h y := by
  have : tan (-y) < tan x := tan_lt_tan_of_lt_of_lt_pi_div_two
    (by linarith [(abs_lt.1 hy).2]) (abs_lt.1 hx).2 (by linarith)
  have : arctan (tan (-y) / h) < arctan (tan x / h) :=
    arctan_strictMono (div_lt_div_of_pos_right this h0)
  rw [tan_neg, neg_div, arctan_neg] at this
  unfold circB; linarith

theorem ang_circ {h x₁ x₂ x₃ : ℝ} (h0 : 0 < h) (h1 : h < 1) (H : IsComp x₁ x₂ x₃) :
    ang (circT h x₁) (circT h x₂) (circT h x₃) = circB h x₂ + circB h x₃ := by
  have c2 := cos_pos_of_abs H.2.1
  have c3 := cos_pos_of_abs H.2.2.1
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have S2 := circS_pos h0 h1 x₂
  have S3 := circS_pos h0 h1 x₃
  have q (x : ℝ) (c : 0 < cos x) :
      √(1 - circT h x ^ 2) = 2 * √(1 - h ^ 2) * cos x * √(circS h x) := by
    rw [one_sub_circT_sq, Real.sqrt_eq_iff_mul_self_eq (by have := circS_pos h0 h1 x; positivity)
      (by positivity)]
    linear_combination (-4 * cos x ^ 2 * √(circS h x) ^ 2) * Real.sq_sqrt p0.le +
      (-4 * cos x ^ 2 * (1 - h ^ 2)) * Real.sq_sqrt (circS_pos h0 h1 x).le
  have key : (circT h x₁ - circT h x₂ * circT h x₃) /
      (√(1 - circT h x₂ ^ 2) * √(1 - circT h x₃ ^ 2)) = cos (circB h x₂ + circB h x₃) := by
    rw [cos_add, cos_circB h0 h1 c2, cos_circB h0 h1 c3, sin_circB h0 h1 c2, sin_circB h0 h1 c3,
      q _ c2, q _ c3]
    have a := Real.sqrt_pos.2 S2
    have b := Real.sqrt_pos.2 S3
    have d := Real.sqrt_pos.2 p0
    have num : circT h x₁ - circT h x₂ * circT h x₃ = 4 * (1 - h ^ 2) * cos x₂ * cos x₃ *
        (h ^ 2 * cos x₂ * cos x₃ - sin x₂ * sin x₃) := by
      have := circT_id (h := h) H
      have e2 : circT h x₂ = 1 - 2 * (1 - h ^ 2) * cos x₂ ^ 2 := rfl
      have e3 : circT h x₃ = 1 - 2 * (1 - h ^ 2) * cos x₃ ^ 2 := rfl
      rw [H.sin_eq] at this
      have : circT h x₁ = circT h x₂ + circT h x₃ - 1 +
        4 * (1 - h ^ 2) * (cos x₂ * cos x₃ - sin x₂ * sin x₃) * cos x₂ * cos x₃ := by linarith
      rw [this, e2, e3]; ring
    rw [num]
    have dd : √(1 - h ^ 2) * √(1 - h ^ 2) = 1 - h ^ 2 := Real.mul_self_sqrt p0.le
    rw [div_eq_iff (by positivity)]
    field_simp
    rw [show √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 from Real.sq_sqrt p0.le]
    ring
  have hlt : x₁ < π / 2 := (abs_lt.1 H.1).2
  have u : circB h x₂ + circB h x₃ < π := by
    have := arctan_lt_pi_div_two (tan x₂ / h)
    have := arctan_lt_pi_div_two (tan x₃ / h)
    unfold circB; linarith
  rw [ang, key, arccos_cos (circB_add_pos h0 H.2.1 H.2.2.1 (by linarith [H.2.2.2])).le u.le]

theorem gramD_circ {h x₁ x₂ x₃ : ℝ} (H : IsComp x₁ x₂ x₃) :
    gramD (circT h x₁) (circT h x₂) (circT h x₃) =
      (4 * h * (1 - h ^ 2) * cos x₁ * cos x₂ * cos x₃) ^ 2 := by
  have i1 := circT_id (h := h) H
  have e2 : circT h x₂ = 1 - 2 * (1 - h ^ 2) * cos x₂ ^ 2 := rfl
  have e3 : circT h x₃ = 1 - 2 * (1 - h ^ 2) * cos x₃ ^ 2 := rfl
  have t1 : circT h x₁ = circT h x₂ + circT h x₃ - 1 +
    4 * (1 - h ^ 2) * (cos x₂ * cos x₃ - sin x₂ * sin x₃) * cos x₂ * cos x₃ := by
    rw [H.sin_eq] at i1; linarith
  rw [t1, e2, e3, H.cos_eq, gramD]
  have a' : sin x₂ ^ 2 = 1 - cos x₂ ^ 2 := by linarith [sin_sq_add_cos_sq x₂]
  have b' : sin x₃ ^ 2 = 1 - cos x₃ ^ 2 := by linarith [sin_sq_add_cos_sq x₃]
  generalize sin x₂ = s2 at *
  generalize sin x₃ = s3 at *
  generalize cos x₂ = c2 at *
  generalize cos x₃ = c3 at *
  ring_nf
  simp only [a', b']
  ring

theorem circleFormulas : CircleFormulas := by
  intro h x₁ x₂ x₃ h0 h1 H
  refine ⟨gramD_circ H, ?_, ?_, ang_circ h0 h1 H, circT_id H⟩
  · intro h₀ hh hle
    have c1 := cos_pos_of_abs H.1
    have c2 := cos_pos_of_abs H.2.1
    have c3 := cos_pos_of_abs H.2.2.1
    have p0 : 0 < 1 - h ^ 2 := by nlinarith
    rw [HeightGe, gramD_circ H]
    refine ⟨by positivity, ?_⟩
    have e : (1 - circT h x₁) * (1 - circT h x₂) * (1 - circT h x₃) =
        8 * (1 - h ^ 2) ^ 3 * (cos x₁ * cos x₂ * cos x₃) ^ 2 := by unfold circT; ring
    rw [e]
    have : h₀ ^ 2 ≤ h ^ 2 := by nlinarith
    have : 0 ≤ (h ^ 2 - h₀ ^ 2) * (16 * (1 - h ^ 2) ^ 2 * (cos x₁ * cos x₂ * cos x₃) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  · rw [sgnAng, ang_circ h0 h1 H, ang_circ h0 h1 H.rot, ang_circ h0 h1 H.rot.rot]; ring

theorem circleExists : CircleExists := by
  intro h₀ t₁ t₂ t₃ hh0 hh1 l1 l2 l3 ⟨D0, HG⟩
  set D := gramD t₁ t₂ t₃ with hD
  set P := (1 - t₁) * (1 - t₂) * (1 - t₃) with hP
  have a1 : 0 < 1 - t₁ := by linarith
  have a2 : 0 < 1 - t₂ := by linarith
  have a3 : 0 < 1 - t₃ := by linarith
  have P0 : 0 < P := by positivity
  set E := D + 2 * P with hE
  have E0 : 0 < E := by positivity
  have sE := Real.sqrt_pos.2 E0
  have sE2 : √E ^ 2 = E := Real.sq_sqrt E0.le
  have hsq : √(D / E) ^ 2 = D / E := Real.sq_sqrt (by positivity)
  have cosf (q : ℝ) : cos (arctan (q / √E)) ^ 2 = E / (E + q ^ 2) := by
    rw [cos_sq_arctan, div_pow, sE2]; field_simp
  have T (q t : ℝ) (e : (1 - t) * (E + q ^ 2) = 4 * P) :
      t = circT (√(D / E)) (arctan (q / √E)) := by
    rw [circT, cosf, hsq]
    have : 0 < E + q ^ 2 := by positivity
    have e1 : 1 - D / E = 2 * P / E := by rw [hE]; field_simp; ring
    rw [e1]; field_simp; linarith
  have b (q : ℝ) : |arctan (q / √E)| < π / 2 :=
    abs_lt.2 ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
  refine ⟨√(D / E), arctan ((1 + t₁ - t₂ - t₃) / √E), arctan ((1 + t₂ - t₃ - t₁) / √E),
    arctan ((1 + t₃ - t₁ - t₂) / √E), ?_, ?_, ⟨b _, b _, b _, ?_⟩, T _ _ ?_, T _ _ ?_, T _ _ ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ E0]; nlinarith
  · rw [Real.sqrt_lt' one_pos, div_lt_iff₀ E0]; linarith
  · set a := (1 + t₁ - t₂ - t₃) / √E
    set b' := (1 + t₂ - t₃ - t₁) / √E
    have hab : 0 < a + b' := by
      have : a + b' = 2 * (1 - t₃) / √E := by simp only [a, b']; field_simp; ring
      rw [this]; positivity
    have σ0 : 0 < arctan a + arctan b' := by
      have : arctan (-b') < arctan a := arctan_strictMono (by linarith)
      rw [arctan_neg] at this; linarith
    have ca := cos_arctan_pos a
    have cb := cos_arctan_pos b'
    have ta : sin (arctan a) = a * cos (arctan a) := by
      have := tan_mul_cos ca.ne'
      rw [tan_arctan] at this; exact this.symm
    have tb : sin (arctan b') = b' * cos (arctan b') := by
      have := tan_mul_cos cb.ne'
      rw [tan_arctan] at this; exact this.symm
    have : (1 + t₃ - t₁ - t₂) / √E = tan (π / 2 - (arctan a + arctan b')) := by
      rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub, cos_add, sin_add, ta, tb]
      have : a * cos (arctan a) * cos (arctan b') + cos (arctan a) * (b' * cos (arctan b')) =
        (a + b') * (cos (arctan a) * cos (arctan b')) := by ring
      rw [this]
      have : cos (arctan a) * cos (arctan b') - a * cos (arctan a) * (b' * cos (arctan b')) =
        (1 - a * b') * (cos (arctan a) * cos (arctan b')) := by ring
      rw [this, mul_div_mul_right _ _ (by positivity), eq_div_iff hab.ne']
      simp only [a, b']
      field_simp
      rw [sE2, hE, hD, hP, gramD]; ring
    rw [this, arctan_tan (by linarith [arctan_lt_pi_div_two a, arctan_lt_pi_div_two b'])
      (by linarith)]
    ring
  all_goals (rw [hE, hD, hP, gramD]; ring)

/-! ### Moving to a cap -/

theorem no_local_min {f m m' : ℝ → ℝ} {m'' x : ℝ} (e : m x = f x)
    (le : ∀ᶠ y in 𝓝 x, f y ≤ m y) (d : ∀ᶠ y in 𝓝 x, HasDerivAt m (m' y) y)
    (d2 : HasDerivAt m' m'' x) (neg : m'' < 0) (loc : ∀ᶠ y in 𝓝 x, f x ≤ f y) : False := by
  have lm : IsLocalMin m x := by
    filter_upwards [le, loc] with y h1 h2
    linarith
  have z : m' x = 0 := lm.hasDerivAt_eq_zero d.self_of_nhds
  have s : ∀ᶠ y in 𝓝[>] x, m' y < 0 := by
    have := (hasDerivAt_iff_tendsto_slope.1 d2).eventually (gt_mem_nhds neg)
    have := this.filter_mono (nhdsWithin_mono x
      (show Set.Ioi x ⊆ {x}ᶜ from fun y (hy : x < y) => ne_of_gt hy))
    filter_upwards [this, self_mem_nhdsWithin] with y h1 (h2 : x < y)
    rw [slope_def_field, z, sub_zero, div_lt_iff₀ (by linarith)] at h1
    linarith
  have all := s.and ((d.and lm).filter_mono nhdsWithin_le_nhds)
  obtain ⟨u, hu, H⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 all
  have hu' : x < u := hu
  set w := (x + u) / 2 with hw
  have w1 : x < w := by linarith
  have w2 : w < u := by linarith
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope m m' w1
    (by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with h | h
      · rw [← h]; exact d.self_of_nhds.continuousAt.continuousWithinAt
      · exact (H ⟨h, by linarith [hy.2]⟩).2.1.continuousAt.continuousWithinAt)
    (fun y hy => (H ⟨hy.1, by linarith [hy.2]⟩).2.1)
  have n := (H ⟨hc.1, by linarith [hc.2]⟩).1
  have g : m x ≤ m w := (H ⟨w1, w2⟩).2.2
  rw [hc'] at n
  have : 0 ≤ (m w - m x) / (w - x) := div_nonneg (by linarith) (by linarith)
  linarith

theorem CurvGe.pair {f g : ℝ → ℝ} {σ x a b : ℝ} (hf : CurvGe f x a) (hg : CurvGe g (σ - x) b)
    (pos : 0 < a + b) (loc : ∀ᶠ y in 𝓝 x, f x + g (σ - x) ≤ f y + g (σ - y)) : False := by
  obtain ⟨m, m', m'', e, l, d, d2, k⟩ := hf
  obtain ⟨n, n', n'', e', l', d', d2', k'⟩ := hg
  have T : Tendsto (fun y => σ - y) (𝓝 x) (𝓝 (σ - x)) :=
    (continuous_const.sub continuous_id).tendsto x
  have r (y : ℝ) : HasDerivAt (fun y => σ - y) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub σ
  refine no_local_min (f := fun y => f y + g (σ - y)) (m := fun y => m y + n (σ - y))
    (m' := fun y => m' y + n' (σ - y) * (-1)) (m'' := m'' + n'' * (-1) * (-1)) (x := x)
    (by simp [e, e']) ?_ ?_ ?_ (by linarith) loc
  · filter_upwards [l, T.eventually l'] with y h1 h2
    exact add_le_add h1 h2
  · filter_upwards [d, T.eventually d'] with y h1 h2
    exact h1.add (h2.comp y (r y))
  · exact d2.add ((HasDerivAt.comp x d2' (r x)).mul_const (-1))

theorem continuous_circT (h : ℝ) : Continuous (circT h) := by unfold circT; fun_prop

theorem cos_ne_of_circT {h x c : ℝ} (hc : c < 1) (H : circT h x ≤ c) : cos x ≠ 0 := by
  intro h'; unfold circT at H; rw [h'] at H; norm_num at H; linarith

theorem continuousAt_edgeTerm {F E : ℝ → ℝ} (hF : Continuous F) (hE : Continuous E) {h x : ℝ}
    (c : cos x ≠ 0) : ContinuousAt (edgeTerm F E h) x := by
  have t := (continuous_circT h).continuousAt (x := x)
  have : ContinuousAt (circB h) x :=
    continuous_arctan.continuousAt.comp ((continuousAt_tan.2 c).div_const h)
  exact ((hF.continuousAt.comp t).mul this).add (hE.continuousAt.comp t)

theorem oneCap : OneCap := by
  intro h c₁ c₂ x₁ x₂ x₃ F₁ F₂ E₁ E₂ h0 h1 hF1 hF2 hE1 hE2 lc1 lc2 H T1 T2 k1 k2 curv
  set σ := π / 2 - x₃ with hσ
  set f := edgeTerm F₁ E₁ h
  set g := edgeTerm F₂ E₂ h
  let A : Set ℝ := Set.Icc (-(π / 2)) (π / 2) ∩ {y | |σ - y| ≤ π / 2} ∩
    {y | circT h y ≤ c₁} ∩ {y | circT h (σ - y) ≤ c₂}
  have sub : Continuous fun y : ℝ => σ - y := continuous_const.sub continuous_id
  have cA : IsCompact A := by
    refine ((isCompact_Icc.inter_right ?_).inter_right ?_).inter_right ?_
    · exact isClosed_le sub.abs continuous_const
    · exact isClosed_le (continuous_circT h) continuous_const
    · exact isClosed_le ((continuous_circT h).comp sub) continuous_const
  have strict {y : ℝ} (hy : |y| ≤ π / 2) (c : cos y ≠ 0) : |y| < π / 2 := by
    refine lt_of_le_of_ne hy fun e => c ?_
    rw [← cos_abs, e, cos_pi_div_two]
  have x2 : σ - x₁ = x₂ := by rw [hσ]; linarith [H.2.2.2]
  have memx : x₁ ∈ A := ⟨⟨⟨⟨(abs_lt.1 H.1).1.le, (abs_lt.1 H.1).2.le⟩, by
    show |σ - x₁| ≤ _; rw [x2]; exact H.2.1.le⟩, T1⟩, by
    show circT h (σ - x₁) ≤ _; rw [x2]; exact T2⟩
  have cont : ContinuousOn (fun y => f y + g (σ - y)) A := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_edgeTerm hF1 hE1 (cos_ne_of_circT lc1 hy.1.2)).add
      ((continuousAt_edgeTerm hF2 hE2 (cos_ne_of_circT lc2 hy.2)).comp sub.continuousAt)
  obtain ⟨y, hy, hmin⟩ := cA.exists_isMinOn ⟨x₁, memx⟩ cont
  have by1 : |y| < π / 2 := strict (abs_le.2 hy.1.1.1) (cos_ne_of_circT lc1 hy.1.2)
  have by2 : |σ - y| < π / 2 := strict hy.1.1.2 (cos_ne_of_circT lc2 hy.2)
  have cy : IsComp y (σ - y) x₃ := ⟨by1, by2, H.2.2.1, by rw [hσ]; ring⟩
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have c3 := cos_pos_of_abs H.2.2.1
  refine ⟨y, σ - y, cy, hy.1.2, hy.2, ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have s1 : circT h y < c₁ := by
      refine lt_of_le_of_ne hy.1.2 fun e => ?_
      have yn := hne.1 e
      have i := circT_id (h := h) cy
      have : sin y ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le yn (by
        linarith [(abs_lt.1 by1).1, pi_pos])
      have : 4 * (1 - h ^ 2) * sin y * cos (σ - y) * cos x₃ ≤ 0 := by
        have q := mul_pos (mul_pos (mul_pos four_pos p0) (cos_pos_of_abs by2)) c3
        nlinarith
      have : circT h (σ - y) ≤ c₂ := hy.2
      linarith
    have s2 : circT h (σ - y) < c₂ := by
      refine lt_of_le_of_ne hy.2 fun e => ?_
      have yn := hne.2 e
      have i := circT_id (h := h) cy.rot
      have : sin (σ - y) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le yn (by
        linarith [(abs_lt.1 by2).1, pi_pos])
      have : 4 * (1 - h ^ 2) * sin (σ - y) * cos x₃ * cos y ≤ 0 := by
        have q := mul_pos (mul_pos (mul_pos four_pos p0) (cos_pos_of_abs by1)) c3
        nlinarith
      have : circT h y ≤ c₁ := hy.1.2
      linarith
    obtain ⟨κ₁, κ₂, C1, C2, pos⟩ := curv y (σ - y) cy s1 s2
    refine C1.pair C2 pos ?_
    have o1 : ∀ᶠ z in 𝓝 y, |z| < π / 2 := (isOpen_lt continuous_abs continuous_const).mem_nhds by1
    have o2 : ∀ᶠ z in 𝓝 y, |σ - z| < π / 2 :=
      (isOpen_lt sub.abs continuous_const).mem_nhds by2
    have o3 : ∀ᶠ z in 𝓝 y, circT h z < c₁ :=
      (isOpen_lt (continuous_circT h) continuous_const).mem_nhds s1
    have o4 : ∀ᶠ z in 𝓝 y, circT h (σ - z) < c₂ :=
      (isOpen_lt ((continuous_circT h).comp sub) continuous_const).mem_nhds s2
    filter_upwards [o1, o2, o3, o4] with z a b c d
    exact hmin ⟨⟨⟨⟨(abs_lt.1 a).1.le, (abs_lt.1 a).2.le⟩, b.le⟩, c.le⟩, d.le⟩
  · have := hmin memx
    simp only [Set.mem_ofPred_eq] at this
    rwa [x2] at this

/-- Two contacts suffice, with the comparison triangle. -/
theorem two_contacts_exists (h₀ c₁ c₂ c₃ : ℝ) (F₁ F₂ F₃ E₁ E₂ E₃ : ℝ → ℝ)
    (hh0 : 0 < h₀) (hh1 : h₀ < 1)
    (hF1 : Continuous F₁) (hF2 : Continuous F₂) (hF3 : Continuous F₃)
    (hE1 : Continuous E₁) (hE2 : Continuous E₂) (hE3 : Continuous E₃)
    (l1 : c₁ < 1) (l2 : c₂ < 1) (l3 : c₃ < 1)
    (k1 : c₂ + c₃ - 1 < c₁) (k2 : c₃ + c₁ - 1 < c₂) (k3 : c₁ + c₂ - 1 < c₃)
    (P12 : PairCurv h₀ c₁ c₂ c₃ F₁ F₂ E₁ E₂) (P23 : PairCurv h₀ c₂ c₃ c₁ F₂ F₃ E₂ E₃)
    (P31 : PairCurv h₀ c₃ c₁ c₂ F₃ F₁ E₃ E₁) (t₁ t₂ t₃ : ℝ)
    (T1 : t₁ ≤ c₁) (T2 : t₂ ≤ c₂) (T3 : t₃ ≤ c₃) (HG : HeightGe h₀ t₁ t₂ t₃) :
    ∃ t₁' t₂' t₃', -1 < t₁' ∧ -1 < t₂' ∧ -1 < t₃' ∧ t₁' ≤ c₁ ∧ t₂' ≤ c₂ ∧ t₃' ≤ c₃ ∧
      HeightGe h₀ t₁' t₂' t₃' ∧
      (t₁' = c₁ ∧ t₂' = c₂ ∨ t₂' = c₂ ∧ t₃' = c₃ ∨ t₃' = c₃ ∧ t₁' = c₁) ∧
      (F₁ t₁' * sgnAng t₁' t₂' t₃' + E₁ t₁') + (F₂ t₂' * sgnAng t₂' t₃' t₁' + E₂ t₂')
        + (F₃ t₃' * sgnAng t₃' t₁' t₂' + E₃ t₃') ≤
      (F₁ t₁ * sgnAng t₁ t₂ t₃ + E₁ t₁) + (F₂ t₂ * sgnAng t₂ t₃ t₁ + E₂ t₂)
        + (F₃ t₃ * sgnAng t₃ t₁ t₂ + E₃ t₃) := by
  obtain ⟨h, x₁, x₂, x₃, hle, h1, H, rfl, rfl, rfl⟩ :=
    circleExists h₀ t₁ t₂ t₃ hh0 hh1 (by linarith) (by linarith) (by linarith) HG
  have h0 : 0 < h := by linarith
  have score (y₁ y₂ y₃ : ℝ) (Hy : IsComp y₁ y₂ y₃) :
      (F₁ (circT h y₁) * sgnAng (circT h y₁) (circT h y₂) (circT h y₃) + E₁ (circT h y₁)) +
      (F₂ (circT h y₂) * sgnAng (circT h y₂) (circT h y₃) (circT h y₁) + E₂ (circT h y₂)) +
      (F₃ (circT h y₃) * sgnAng (circT h y₃) (circT h y₁) (circT h y₂) + E₃ (circT h y₃)) =
      edgeTerm F₁ E₁ h y₁ + edgeTerm F₂ E₂ h y₂ + edgeTerm F₃ E₃ h y₃ := by
    rw [(circleFormulas h _ _ _ h0 h1 Hy).2.2.1, (circleFormulas h _ _ _ h0 h1 Hy.rot).2.2.1,
      (circleFormulas h _ _ _ h0 h1 Hy.rot.rot).2.2.1]; rfl
  suffices S : ∃ y₁ y₂ y₃, IsComp y₁ y₂ y₃ ∧ circT h y₁ ≤ c₁ ∧ circT h y₂ ≤ c₂ ∧ circT h y₃ ≤ c₃ ∧
      (circT h y₁ = c₁ ∧ circT h y₂ = c₂ ∨ circT h y₂ = c₂ ∧ circT h y₃ = c₃ ∨
        circT h y₃ = c₃ ∧ circT h y₁ = c₁) ∧
      edgeTerm F₁ E₁ h y₁ + edgeTerm F₂ E₂ h y₂ + edgeTerm F₃ E₃ h y₃ ≤
      edgeTerm F₁ E₁ h x₁ + edgeTerm F₂ E₂ h x₂ + edgeTerm F₃ E₃ h x₃ by
    obtain ⟨y₁, y₂, y₃, Hy, a, b, c, d, e⟩ := S
    refine ⟨_, _, _, circT_gt h0 h1 y₁, circT_gt h0 h1 y₂, circT_gt h0 h1 y₃, a, b, c,
      (circleFormulas h _ _ _ h0 h1 Hy).2.1 h₀ hh0 hle, d, ?_⟩
    rw [score _ _ _ Hy, score _ _ _ H]; exact e
  obtain ⟨y₁, y₂, Hy, a, b, c, e⟩ := oneCap h c₁ c₂ x₁ x₂ x₃ F₁ F₂ E₁ E₂ h0 h1 hF1 hF2 hE1 hE2
    l1 l2 H T1 T2 (by linarith) (by linarith)
    (fun y₁ y₂ Hy a b => P12 h y₁ y₂ x₃ hle h1 Hy a b T3)
  rcases c with ⟨c, -⟩ | ⟨c, -⟩
  · obtain ⟨z₂, z₃, Hz, a', b', c', e'⟩ := oneCap h c₂ c₃ y₂ x₃ y₁ F₂ F₃ E₂ E₃ h0 h1 hF2 hF3 hE2
      hE3 l2 l3 Hy.rot b T3 (by linarith) (by linarith)
      (fun z₁ z₂ Hz a b => P23 h z₁ z₂ y₁ hle h1 Hz a b c.le)
    refine ⟨y₁, z₂, z₃, Hz.rot.rot, c.le, a', b', ?_, by linarith only [e, e']⟩
    rcases c' with ⟨c', -⟩ | ⟨c', -⟩
    · exact Or.inl ⟨c, c'⟩
    · exact Or.inr (Or.inr ⟨c', c⟩)
  · obtain ⟨z₃, z₁, Hz, a', b', c', e'⟩ := oneCap h c₃ c₁ x₃ y₁ y₂ F₃ F₁ E₃ E₁ h0 h1 hF3 hF1 hE3
      hE1 l3 l1 Hy.rot.rot T3 a (by linarith) (by linarith)
      (fun z₁ z₂ Hz a b => P31 h z₁ z₂ y₂ hle h1 Hz a b c.le)
    refine ⟨z₁, y₂, z₃, Hz.rot, b', c.le, a', ?_, by linarith only [e, e']⟩
    rcases c' with ⟨c', -⟩ | ⟨c', -⟩
    · exact Or.inr (Or.inl ⟨c, c'⟩)
    · exact Or.inl ⟨c', c⟩

theorem twoContactsSuffice : TwoContactsSuffice := by
  intro h₀ k c₁ c₂ c₃ F₁ F₂ F₃ E₁ E₂ E₃ hh0 hh1 a b c d e f g h i j k' l P Q S H t₁ t₂ t₃ T1 T2 T3 G
  obtain ⟨s₁, s₂, s₃, -, -, -, S1, S2, S3, SG, two, le⟩ := two_contacts_exists h₀ c₁ c₂ c₃ F₁ F₂ F₃
    E₁ E₂ E₃ hh0 hh1 a b c d e f g h i j k' l P Q S t₁ t₂ t₃ T1 T2 T3 G
  have := H s₁ s₂ s₃ S1 S2 S3 SG two
  linarith

end KeplerHand
