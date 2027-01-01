module

public import KeplerHand.VolCells.Defs

/-! Chapter 23, Section 1, "One turn around a bond": preparations for `ArcGeo.lean`.

* `ag_sphere_empty`: the key lemma. If the centre `o` of a sphere of radius `< √2` is an affine combination of
  points of the sphere at mutual distances at least 2, then every further site lies outside the sphere.
* `ag_adist_*`: the distance on the circle and its cosine.
* `ag_nest_of_cos`, `ag_btw_of_cos`, `ag_cramer_lt`: the trigonometry of two and three arcs.
* `ag_exists_frame`: coordinates with the origin at the midpoint of the bond and the first axis along it. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section

/-- Vectors with pairwise negative scalar products and an affine relation `∑ l x = 0`, `∑ l = 1`:
no further vector has negative scalar product with all of them. -/
theorem ag_obtuse {ι : Type*} [Fintype ι] (l a b c : ι → ℝ) (u v w : ℝ)
    (hl : ∑ i, l i = 1) (ha : ∑ i, l i * a i = 0) (hb : ∑ i, l i * b i = 0)
    (hc : ∑ i, l i * c i = 0)
    (hn : ∀ i j, i ≠ j → a i * a j + b i * b j + c i * c j < 0)
    (hz : ∀ i, u * a i + v * b i + w * c i < 0) : False := by
  classical
  set P : ι → ℝ := fun i => max (l i) 0 with hP
  set N : ι → ℝ := fun i => max (-l i) 0 with hN
  have hP0 : ∀ i, 0 ≤ P i := fun i => le_max_right _ _
  have hN0 : ∀ i, 0 ≤ N i := fun i => le_max_right _ _
  have hPN : ∀ i, P i - N i = l i := fun i => by
    simp only [hP, hN]
    rcases le_total (l i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hPN0 : ∀ i, P i * N i = 0 := fun i => by
    simp only [hP, hN]
    rcases le_total (l i) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_right (by linarith : -l i ≤ 0)]; ring
  have key : ∀ g : ι → ℝ, ∑ i, l i * g i = 0 → ∑ i, P i * g i = ∑ i, N i * g i := by
    intro g hg
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg]
    exact Finset.sum_congr rfl fun i _ => by rw [← hPN i]; ring
  have hsq : (∑ i, P i * a i) * (∑ i, N i * a i) + (∑ i, P i * b i) * (∑ i, N i * b i)
      + (∑ i, P i * c i) * (∑ i, N i * c i) ≤ 0 := by
    simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    have e : P i * a i * (N j * a j) + P i * b i * (N j * b j) + P i * c i * (N j * c j) =
        (P i * N j) * (a i * a j + b i * b j + c i * c j) := by ring
    rw [e]
    by_cases hij : i = j
    · subst hij; rw [hPN0]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hP0 i) (hN0 j)) (hn i j hij).le
  rw [← key a ha, ← key b hb, ← key c hc] at hsq
  have h1 : ∑ i, P i * a i = 0 := by
    nlinarith [sq_nonneg (∑ i, P i * a i), sq_nonneg (∑ i, P i * b i), sq_nonneg (∑ i, P i * c i)]
  have h2 : ∑ i, P i * b i = 0 := by
    nlinarith [sq_nonneg (∑ i, P i * a i), sq_nonneg (∑ i, P i * b i), sq_nonneg (∑ i, P i * c i)]
  have h3 : ∑ i, P i * c i = 0 := by
    nlinarith [sq_nonneg (∑ i, P i * a i), sq_nonneg (∑ i, P i * b i), sq_nonneg (∑ i, P i * c i)]
  have h4 : ∑ i, P i * (u * a i + v * b i + w * c i) = 0 := by
    have : ∑ i, P i * (u * a i + v * b i + w * c i) =
        u * ∑ i, P i * a i + v * ∑ i, P i * b i + w * ∑ i, P i * c i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h1, h2, h3]; ring
  obtain ⟨i, hi⟩ : ∃ i, 0 < l i := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    linarith
  have h5 : ∑ i, P i * (u * a i + v * b i + w * c i) < 0 := by
    refine Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hP0 i) (hz i).le)
      ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg (lt_of_lt_of_le hi (le_max_left _ _)) (hz i)⟩
  linarith

/-- The paper's key lemma: a small sphere through sites, centred in their affine span,
has every other site outside. -/
theorem ag_sphere_empty {ι : Type*} [Fintype ι] (l a b c : ι → ℝ) (o₁ o₂ o₃ u v w R : ℝ) (hR : R < 2)
    (hl : ∑ i, l i = 1) (ha : ∑ i, l i * a i = o₁) (hb : ∑ i, l i * b i = o₂)
    (hc : ∑ i, l i * c i = o₃)
    (hs : ∀ i, (a i - o₁) ^ 2 + (b i - o₂) ^ 2 + (c i - o₃) ^ 2 = R)
    (hn : ∀ i j, i ≠ j → 4 ≤ (a i - a j) ^ 2 + (b i - b j) ^ 2 + (c i - c j) ^ 2)
    (hz : ∀ i, 4 ≤ (u - a i) ^ 2 + (v - b i) ^ 2 + (w - c i) ^ 2) :
    R < (u - o₁) ^ 2 + (v - o₂) ^ 2 + (w - o₃) ^ 2 := by
  by_contra h
  push Not at h
  have sh : ∀ (g : ι → ℝ) (o : ℝ), ∑ i, l i * g i = o → ∑ i, l i * (g i - o) = 0 := by
    intro g o hg
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl, hg]; ring
  refine ag_obtuse l (fun i => a i - o₁) (fun i => b i - o₂) (fun i => c i - o₃)
    (u - o₁) (v - o₂) (w - o₃) hl (sh a o₁ ha) (sh b o₂ hb) (sh c o₃ hc) ?_ ?_
  · intro i j hij
    nlinarith [hs i, hs j, hn i j hij]
  · intro i
    nlinarith [hs i, hz i]

/-! ### The distance on the circle -/

theorem ag_cos_adist (s t : ℝ) : Real.cos (adist s t) = Real.cos (s - t) := by
  unfold adist
  rw [Real.cos_abs, Real.Angle.cos_toReal, Real.Angle.cos_coe]
theorem ag_adist_nonneg (s t : ℝ) : 0 ≤ adist s t := abs_nonneg _
theorem ag_adist_le_pi (s t : ℝ) : adist s t ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
theorem ag_adist_eq_arccos (s t : ℝ) : adist s t = Real.arccos (Real.cos (s - t)) := by
  rw [← ag_cos_adist, Real.arccos_cos (ag_adist_nonneg _ _) (ag_adist_le_pi _ _)]
theorem ag_adist_comm (s t : ℝ) : adist s t = adist t s := by
  rw [ag_adist_eq_arccos, ag_adist_eq_arccos, ← Real.cos_neg]; congr 2; ring
theorem ag_le_adist_iff {p s t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ Real.pi) :
    p ≤ adist s t ↔ Real.cos (s - t) ≤ Real.cos p := by
  rw [← ag_cos_adist]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨ag_adist_nonneg _ _, ag_adist_le_pi _ _⟩ ⟨h0, h1⟩).symm
theorem ag_adist_lt_iff {p s t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ Real.pi) :
    adist s t < p ↔ Real.cos p < Real.cos (s - t) := by
  rw [← not_le, ag_le_adist_iff h0 h1, not_le]
theorem ag_adist_triangle (s t r : ℝ) : adist s r ≤ adist s t + adist t r := by
  by_cases h : adist s t + adist t r ≤ Real.pi
  · have h0 : 0 ≤ adist s t + adist t r := add_nonneg (ag_adist_nonneg _ _) (ag_adist_nonneg _ _)
    by_contra hc
    push Not at hc
    have := (Real.strictAntiOn_cos ⟨h0, h⟩ ⟨ag_adist_nonneg s r, ag_adist_le_pi _ _⟩ hc)
    rw [ag_cos_adist, Real.cos_add, ag_cos_adist, ag_cos_adist] at this
    have e : Real.cos (s - r) = Real.cos (s - t) * Real.cos (t - r)
        - Real.sin (s - t) * Real.sin (t - r) := by rw [← Real.cos_add]; congr 1; ring
    have a1 : Real.sin (adist s t) = |Real.sin (s - t)| := by
      rw [Real.abs_sin_eq_sqrt_one_sub_cos_sq, ← ag_cos_adist,
        ← Real.sin_eq_sqrt_one_sub_cos_sq (ag_adist_nonneg _ _) (ag_adist_le_pi _ _)]
    have a2 : Real.sin (adist t r) = |Real.sin (t - r)| := by
      rw [Real.abs_sin_eq_sqrt_one_sub_cos_sq, ← ag_cos_adist,
        ← Real.sin_eq_sqrt_one_sub_cos_sq (ag_adist_nonneg _ _) (ag_adist_le_pi _ _)]
    rw [a1, a2, e, ← abs_mul] at this
    linarith [le_abs_self (Real.sin (s - t) * Real.sin (t - r))]
  · linarith [ag_adist_le_pi s r]

/-! ### Two and three arcs -/

theorem ag_nest_half {p q d : ℝ} (hp : 0 < p) (hp' : p < Real.pi / 2) (hq' : q < Real.pi / 2)
    (hd : 0 ≤ d) (h : Real.cos p * Real.cos d < Real.cos q) : q - p < d := by
  by_contra hc
  push Not at hc
  have h1 : Real.cos q ≤ Real.cos (p + d) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.cos_add] at h1
  have h2 : 0 ≤ Real.sin p := Real.sin_nonneg_of_nonneg_of_le_pi hp.le (by linarith [Real.pi_pos])
  have h3 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [Real.pi_pos])
  nlinarith [mul_nonneg h2 h3]

/-- No arc contains another. -/
theorem ag_nest_of_cos {p q s t : ℝ} (hp : 0 < p) (hp' : p < Real.pi / 2) (hq : 0 < q)
    (hq' : q < Real.pi / 2) (h1 : Real.cos p * Real.cos (s - t) < Real.cos q)
    (h2 : Real.cos q * Real.cos (s - t) < Real.cos p) : |p - q| < adist s t := by
  rw [← ag_cos_adist] at h1 h2
  have := ag_nest_half hp hp' hq' (ag_adist_nonneg s t) h1
  have := ag_nest_half hq hq' hp' (ag_adist_nonneg s t) h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Two overlapping arcs that are not nested: the point `q` with `q·e_s = cos p`, `q·e_t = cos p'`
is inside the unit circle; it is `α e_s + β e_t`. -/
theorem ag_cramer_lt {p p' s t : ℝ} (_hp : 0 < p) (hp1 : p < Real.pi / 2) (_hq : 0 < p')
    (hq1 : p' < Real.pi / 2) (h1 : |p - p'| < adist s t) (h2 : adist s t < p + p') :
    Real.sin (s - t) ≠ 0 ∧ ∃ α β : ℝ,
      α + β * Real.cos (s - t) = Real.cos p ∧ α * Real.cos (s - t) + β = Real.cos p' ∧
      α ^ 2 + β ^ 2 + 2 * α * β * Real.cos (s - t) < 1 := by
  have hpi := Real.pi_pos
  have c1 : Real.cos (p + p') < Real.cos (s - t) := by
    rw [← ag_cos_adist]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (ag_adist_nonneg _ _) (by linarith) h2
  have c2 : Real.cos (s - t) < Real.cos (p - p') := by
    rw [← ag_cos_adist, ← Real.cos_abs (p - p')]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (ag_adist_le_pi _ _) h1
  have hS : Real.sin (s - t) ≠ 0 := by
    intro h0
    have h3 : Real.cos (s - t) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq (s - t)]
    have h4 := Real.neg_one_le_cos (p + p')
    have h5 := Real.cos_le_one (p - p')
    nlinarith
  refine ⟨hS, ?_⟩
  rw [Real.cos_add] at c1
  rw [Real.cos_sub p p'] at c2
  have e := Real.sin_sq_add_cos_sq (s - t)
  have e1 := Real.sin_sq_add_cos_sq p
  have e2 := Real.sin_sq_add_cos_sq p'
  set c := Real.cos (s - t)
  set S := Real.sin (s - t)
  set a := Real.cos p
  set b := Real.cos p'
  have hS2 : 0 < S ^ 2 := by positivity
  have hS3 : S ^ 2 = 1 - c ^ 2 := by linarith
  refine ⟨(a - b * c) / S ^ 2, (b - a * c) / S ^ 2, ?_, ?_, ?_⟩
  · field_simp; rw [hS3]; ring
  · field_simp; rw [hS3]; ring
  · have h6 : ((a - b * c) / S ^ 2) ^ 2 + ((b - a * c) / S ^ 2) ^ 2
        + 2 * ((a - b * c) / S ^ 2) * ((b - a * c) / S ^ 2) * c = (a ^ 2 + b ^ 2 - 2 * a * b * c) / S ^ 2 := by
      field_simp; rw [hS3]; ring
    rw [h6, div_lt_one hS2, hS3]
    have h7 : 0 < (Real.sin p * Real.sin p' - (c - a * b)) * (Real.sin p * Real.sin p' + (c - a * b)) :=
      mul_pos (by linarith) (by linarith)
    have h8 : Real.sin p ^ 2 * Real.sin p' ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) := by
      rw [← eq_sub_iff_add_eq.2 e1, ← eq_sub_iff_add_eq.2 e2]
    nlinarith

/-- The centre of a third arc is never between the centres of two overlapping ones. -/
theorem ag_btw_of_cos {r s t cr cs ct q₁ q₂ : ℝ} (hne : Real.sin (s - t) ≠ 0)
    (hs : q₁ * Real.cos s + q₂ * Real.sin s = cs) (ht : q₁ * Real.cos t + q₂ * Real.sin t = ct)
    (hr : q₁ * Real.cos r + q₂ * Real.sin r < cr)
    (h1 : cr * Real.cos (s - r) < cs) (h2 : cr * Real.cos (r - t) < ct) :
    adist s r + adist r t ≠ adist s t := by
  intro h
  unfold adist at h
  set a := ((s - r : ℝ) : Real.Angle).toReal with ha
  set b := ((r - t : ℝ) : Real.Angle).toReal with hb
  set g := ((s - t : ℝ) : Real.Angle).toReal with hg
  have sa : Real.sin a = Real.sin (s - r) := by rw [ha, Real.Angle.sin_toReal, Real.Angle.sin_coe]
  have sb : Real.sin b = Real.sin (r - t) := by rw [hb, Real.Angle.sin_toReal, Real.Angle.sin_coe]
  have sg : Real.sin g = Real.sin (s - t) := by rw [hg, Real.Angle.sin_toReal, Real.Angle.sin_coe]
  have ca : Real.cos a = Real.cos (s - r) := by rw [ha, Real.Angle.cos_toReal, Real.Angle.cos_coe]
  have cb : Real.cos b = Real.cos (r - t) := by rw [hb, Real.Angle.cos_toReal, Real.Angle.cos_coe]
  have hgpi : |g| < Real.pi := by
    refine lt_of_le_of_ne (Real.Angle.abs_toReal_le_pi _) fun h0 => hne ?_
    rw [← sg]
    rcases abs_choice g with h' | h' <;> rw [h'] at h0
    · rw [h0, Real.sin_pi]
    · rw [show g = -Real.pi by linarith, Real.sin_neg, Real.sin_pi, neg_zero]
  have hab : a + b = g := by
    have e : ((a + b : ℝ) : Real.Angle) = ((s - t : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, ha, hb, Real.Angle.coe_toReal, Real.Angle.coe_toReal,
        ← Real.Angle.coe_add]
      congr 1; ring
    rw [hg, ← e]
    symm
    rw [Real.Angle.toReal_coe_eq_self_iff]
    have := abs_add_le a b
    have := abs_lt.1 (lt_of_le_of_lt (this.trans h.le) hgpi)
    exact ⟨this.1, this.2.le⟩
  -- the identity `sin(s-t) e_r = sin(r-t) e_s + sin(s-r) e_t`
  have id1 : Real.sin g * (q₁ * Real.cos r + q₂ * Real.sin r) = Real.sin b * cs + Real.sin a * ct := by
    rw [sa, sb, sg, ← hs, ← ht]
    simp only [Real.sin_sub]
    ring
  have id2 : Real.sin g * cr = Real.sin b * (cr * Real.cos (s - r)) + Real.sin a * (cr * Real.cos (r - t)) := by
    rw [← ca, ← cb, ← hab, Real.sin_add]; ring
  have hapi := abs_le.1 (Real.Angle.abs_toReal_le_pi ((s - r : ℝ) : Real.Angle))
  have hbpi := abs_le.1 (Real.Angle.abs_toReal_le_pi ((r - t : ℝ) : Real.Angle))
  rw [← ha] at hapi; rw [← hb] at hbpi
  have hsg : Real.sin g ≠ 0 := by rwa [sg]
  have hgg := abs_lt.1 hgpi
  rw [← hab] at h
  rcases (abs_add_eq_add_abs_iff a b).1 h.symm with ⟨a0, b0⟩ | ⟨a0, b0⟩
  · have A := Real.sin_nonneg_of_nonneg_of_le_pi a0 hapi.2
    have B := Real.sin_nonneg_of_nonneg_of_le_pi b0 hbpi.2
    have G := lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ g) hgg.2.le) hsg.symm
    nlinarith [mul_lt_mul_of_pos_left hr G, mul_le_mul_of_nonneg_left h1.le B,
      mul_le_mul_of_nonneg_left h2.le A]
  · have A := Real.sin_nonpos_of_nonpos_of_neg_pi_le a0 hapi.1
    have B := Real.sin_nonpos_of_nonpos_of_neg_pi_le b0 hbpi.1
    have G := lt_of_le_of_ne (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : g ≤ 0) hgg.1.le) hsg
    nlinarith [mul_lt_mul_of_neg_left hr G, mul_le_mul_of_nonpos_left h1.le B,
      mul_le_mul_of_nonpos_left h2.le A]

/-! ### Coordinates -/

theorem ag_dist_sq_coord (f : V3 ≃ᵃⁱ[ℝ] V3) (x y : V3) :
    dist x y ^ 2 = (f x 0 - f y 0) ^ 2 + (f x 1 - f y 1) ^ 2 + (f x 2 - f y 2) ^ 2 := by
  rw [← f.dist_map x y, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- Origin at the midpoint of `A C`, first axis along `A C`. -/
theorem ag_exists_frame (A C : V3) (hAC : A ≠ C) : ∃ f : V3 ≃ᵃⁱ[ℝ] V3,
    (f A 0 = -(dist A C / 2) ∧ f A 1 = 0 ∧ f A 2 = 0) ∧
    (f C 0 = dist A C / 2 ∧ f C 1 = 0 ∧ f C 2 = 0) := by
  have hd : 0 < dist A C := dist_pos.2 hAC
  set e : V3 := (dist A C)⁻¹ • (C - A) with he
  have hn : ‖e‖ = 1 := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd), ← dist_eq_norm, dist_comm C A]
    exact inv_mul_cancel₀ hd.ne'
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ : Fin 3 => e) := by
    refine ⟨fun _ => hn, fun i j hij => ?_⟩
    exact absurd (Subtype.ext (i.2.trans j.2.symm)) hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = e := hb 0 rfl
  let f : V3 ≃ᵃⁱ[ℝ] V3 :=
    (AffineIsometryEquiv.vaddConst ℝ (midpoint ℝ A C)).symm.trans b.repr.toAffineIsometryEquiv
  have hf : ∀ x i, f x i = inner ℝ (b i) (x - midpoint ℝ A C) := fun x i => by
    simp [f, OrthonormalBasis.repr_apply_apply, inner_sub_right]
  have h1 : A - midpoint ℝ A C = (-(dist A C / 2)) • b 0 := by
    rw [hb0, he, smul_smul, midpoint_eq_smul_add]
    have : -(dist A C / 2) * (dist A C)⁻¹ = -(1 / 2) := by field_simp
    rw [this, invOf_eq_inv]; module
  have h2 : C - midpoint ℝ A C = (dist A C / 2) • b 0 := by
    rw [hb0, he, smul_smul, midpoint_eq_smul_add]
    have : (dist A C / 2) * (dist A C)⁻¹ = (1 / 2) := by field_simp
    rw [this, invOf_eq_inv]; module
  have h3 : ∀ i j, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    orthonormal_iff_ite.1 b.orthonormal i j
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [hf, h1, h2, inner_smul_right, h3] <;> simp

end
end KeplerHand.Vol
