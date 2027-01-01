module

public import KeplerHand.Defs

/-! Scalar facts on one spherical triangle and on two triangles sharing an edge. -/

@[expose] public section

open scoped RealInnerProductSpace
namespace KeplerHand.Hull

lemma gramD_rot (a b c : ℝ) : gramD b c a = gramD a b c := by unfold gramD; ring

lemma arctan_half (a b c : ℝ) (ha : a < 1) (hb : |b| < 1) (hc : |c| < 1) (hD : 0 < gramD a b c) :
    ang a b c = Real.arctan ((1 + b - c - a) / √(gramD a b c)) +
      Real.arctan ((1 + c - a - b) / √(gramD a b c)) := by
  rw [abs_lt] at hb hc
  set D := gramD a b c with hDd
  have hs : 0 < √D := Real.sqrt_pos.2 hD
  have hs2 : √D ^ 2 = D := Real.sq_sqrt hD.le
  set X := (1 + b - c - a) with hX
  set Z := (1 + c - a - b) with hZ
  have h1 : D + X ^ 2 = 2 * (1 - a) * (1 - c) * (1 + b) := by
    rw [hDd, hX]; unfold gramD; ring
  have h2 : D + Z ^ 2 = 2 * (1 - a) * (1 - b) * (1 + c) := by
    rw [hDd, hZ]; unfold gramD; ring
  have h3 : D - X * Z = 2 * (1 - a) * (a - b * c) := by
    rw [hDd, hZ, hX]; unfold gramD; ring
  have hsum : 0 < Real.arctan (X / √D) + Real.arctan (Z / √D) := by
    have : -(Z / √D) < X / √D := by
      rw [← neg_div, div_lt_div_iff_of_pos_right hs]; linarith
    have := Real.arctan_strictMono this
    rw [Real.arctan_neg] at this; linarith
  have hlt : Real.arctan (X / √D) + Real.arctan (Z / √D) < Real.pi := by
    have := Real.arctan_lt_pi_div_two (X / √D)
    have := Real.arctan_lt_pi_div_two (Z / √D); linarith
  have hcos : Real.cos (Real.arctan (X / √D) + Real.arctan (Z / √D)) =
      (a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2)) := by
    rw [Real.cos_add, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan]
    have e1 : 1 + (X / √D) ^ 2 = (D + X ^ 2) / D := by
      rw [div_pow, hs2]; field_simp
    have e2 : 1 + (Z / √D) ^ 2 = (D + Z ^ 2) / D := by
      rw [div_pow, hs2]; field_simp
    have p1 : 0 < D + X ^ 2 := by positivity
    have p2 : 0 < D + Z ^ 2 := by positivity
    have e3 : √((D + X ^ 2) / D) * √((D + Z ^ 2) / D) =
        2 * (1 - a) * (√(1 - b ^ 2) * √(1 - c ^ 2)) / D := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by nlinarith)]
      have : (D + X ^ 2) / D * ((D + Z ^ 2) / D) =
          (2 * (1 - a) / D) ^ 2 * ((1 - b ^ 2) * (1 - c ^ 2)) := by
        rw [h1, h2]; field_simp; ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (div_nonneg (by linarith) hD.le)]
      ring
    have q1 : 0 < √(1 - b ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have q2 : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have ha' : 0 < 1 - a := by linarith
    rw [e1, e2]
    have r1 : 0 < √((D + X ^ 2) / D) := Real.sqrt_pos.2 (by positivity)
    have r2 : 0 < √((D + Z ^ 2) / D) := Real.sqrt_pos.2 (by positivity)
    have : 1 / √((D + X ^ 2) / D) * (1 / √((D + Z ^ 2) / D)) -
        X / √D / √((D + X ^ 2) / D) * (Z / √D / √((D + Z ^ 2) / D)) =
        ((D - X * Z) / D) / (√((D + X ^ 2) / D) * √((D + Z ^ 2) / D)) := by
      have : X / √D * (Z / √D) = X * Z / D := by rw [div_mul_div_comm, ← pow_two, hs2]
      have e : (D - X * Z) / D = 1 - X / √D * (Z / √D) := by rw [this]; field_simp
      rw [e]; field_simp
    rw [this, e3, h3]
    field_simp
  unfold ang
  rw [← hcos, Real.arccos_cos hsum.le hlt.le]

lemma sgnAng_eq (a b c : ℝ) (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1)
    (hD : 0 < gramD a b c) :
    sgnAng a b c = Real.arctan ((1 + a - b - c) / √(gramD a b c)) := by
  have h1 := arctan_half a b c (abs_lt.1 ha).2 hb hc hD
  have h2 := arctan_half b c a (abs_lt.1 hb).2 hc ha (by rwa [gramD_rot])
  have h3 := arctan_half c a b (abs_lt.1 hc).2 ha hb (by rwa [gramD_rot, gramD_rot])
  rw [gramD_rot] at h2
  rw [gramD_rot, gramD_rot] at h3
  unfold sgnAng
  rw [h1, h2, h3]
  ring_nf

section vec
variable {a b c d m w : V3}

/-- three independent vectors span -/
lemma three_comb (h : LinearIndependent ℝ ![a, b, c]) (x : V3) :
    ∃ p q r : ℝ, x = p • a + q • b + r • c := by
  have hs := h.span_eq_top_of_card_eq_finrank' (by simp)
  have hc : x ∈ Submodule.span ℝ (Set.range ![a, b, c]) := by rw [hs]; trivial
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hc
  exact ⟨k 0, k 1, k 2, by rw [← hk]; simp [Fin.sum_univ_three]⟩

/-- `w ⟂ a, b`: the squared height of `c` over the plane of `a, b` -/
lemma gram_perp (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : |⟪a, b⟫| < 1)
    (hw : w ≠ 0) (hwa : ⟪w, a⟫ = 0) (hwb : ⟪w, b⟫ = 0) :
    ⟪w, c⟫ ^ 2 * (1 - ⟪a, b⟫ ^ 2) = gramD ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫ * ‖w‖ ^ 2 := by
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hww : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hwp : 0 < ‖w‖ ^ 2 := by positivity
  rw [abs_lt] at hab
  have hba : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm _ _
  have haw : ⟪a, w⟫ = 0 := by rw [real_inner_comm]; exact hwa
  have hbw : ⟪b, w⟫ = 0 := by rw [real_inner_comm]; exact hwb
  have hi : LinearIndependent ℝ ![a, b, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg
    have e1 := congrArg (fun x => ⟪x, a⟫) hg
    have e2 := congrArg (fun x => ⟪x, b⟫) hg
    have e3 := congrArg (fun x => ⟪x, w⟫) hg
    simp only [inner_add_left, inner_smul_left, inner_zero_left, conj_trivial, haa, hbb, hba,
      hwa, hwb, haw, hbw, hww] at e1 e2 e3
    have g2 : g 2 = 0 := by
      have : g 2 * ‖w‖ ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hwp.ne'
    have k : (1 - ⟪a, b⟫ ^ 2) ≠ 0 := by nlinarith
    have g0 : g 0 = 0 := by
      have : g 0 * (1 - ⟪a, b⟫ ^ 2) = 0 := by linear_combination e1 - ⟪a, b⟫ * e2
      exact (mul_eq_zero.1 this).resolve_right k
    have g1 : g 1 = 0 := by rw [g0] at e2; linarith
    intro i; fin_cases i <;> assumption
  obtain ⟨p, q, r, h⟩ := three_comb hi c
  have e0 : ⟪w, c⟫ = r * ‖w‖ ^ 2 := by
    rw [h]; simp only [inner_add_right, inner_smul_right, hwa, hwb, hww]; ring
  have e1 : ⟪b, c⟫ = p * ⟪a, b⟫ + q := by
    rw [h]; simp only [inner_add_right, inner_smul_right, hba, hbb, hbw]; ring
  have e2 : ⟪c, a⟫ = p + q * ⟪a, b⟫ := by
    rw [real_inner_comm, h]; simp only [inner_add_right, inner_smul_right, haa, haw]; ring
  have e3 : 1 = p ^ 2 + q ^ 2 + 2 * p * q * ⟪a, b⟫ + r ^ 2 * ‖w‖ ^ 2 := by
    rw [← hcc]; conv_lhs => rw [h]
    simp only [inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, haa, haw, hba,
      hbb, hbw, hwa, hwb, hww, conj_trivial]
    ring
  rw [e0, e1, e2]; unfold gramD
  linear_combination (-(1 - ⟪a, b⟫ ^ 2) * ‖w‖ ^ 2) * e3

/-- strict Cauchy-Schwarz for independent unit vectors -/
lemma abs_inner_lt (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h1 : a ≠ b) (h2 : a ≠ -b) :
    |⟪a, b⟫| < 1 := by
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have p : 0 < ⟪a - b, a - b⟫ := by
    rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.2 (sub_ne_zero.2 h1); positivity
  have q : 0 < ⟪a + b, a + b⟫ := by
    rw [real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 (fun h => h2 (eq_neg_of_add_eq_zero_left h)); positivity
  rw [real_inner_sub_sub_self] at p
  rw [real_inner_add_add_self] at q
  rw [abs_lt]; constructor <;> linarith

lemma abs_inner_lt_of_indep (h : LinearIndependent ℝ ![a, b, c]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |⟪a, b⟫| < 1 := by
  rw [Fintype.linearIndependent_iff] at h
  apply abs_inner_lt ha hb
  · intro e
    have := h ![1, -1, 0] (by simp [Fin.sum_univ_three, e]) 0
    simp at this
  · intro e
    have := h ![1, 1, 0] (by simp [Fin.sum_univ_three, e]) 0
    simp at this

lemma gram_pos (h : LinearIndependent ℝ ![a, b, c]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    0 < gramD ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫ := by
  have hab := abs_inner_lt_of_indep h ha hb
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm _ _
  have hab2 : 0 < 1 - ⟪a, b⟫ ^ 2 := by rw [abs_lt] at hab; nlinarith
  -- the component of `c` orthogonal to `a, b`, scaled
  set p := (⟪c, a⟫ - ⟪a, b⟫ * ⟪b, c⟫) with hp
  set q := (⟪b, c⟫ - ⟪a, b⟫ * ⟪c, a⟫) with hq
  set w : V3 := (1 - ⟪a, b⟫ ^ 2) • c - p • a - q • b with hwd
  have hcb : ⟪c, b⟫ = ⟪b, c⟫ := real_inner_comm _ _
  have hwa : ⟪w, a⟫ = 0 := by
    rw [hwd]; simp only [inner_sub_left, inner_smul_left, conj_trivial, haa, hba]
    rw [hp, hq]; ring
  have hwb : ⟪w, b⟫ = 0 := by
    rw [hwd]; simp only [inner_sub_left, inner_smul_left, conj_trivial, hbb, hcb]
    rw [hp, hq]; ring
  have hw : w ≠ 0 := by
    intro h0
    rw [Fintype.linearIndependent_iff] at h
    have := h ![-p, -q, 1 - ⟪a, b⟫ ^ 2] (by
      rw [← h0, hwd]; simp [Fin.sum_univ_three]; abel) 2
    simp at this; linarith
  have hwc : ⟪w, c⟫ ≠ 0 := by
    intro h0
    apply hw
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rewrite 2 [hwd]
    simp only [inner_sub_right, inner_smul_right, hwa, hwb, h0]; ring
  have := gram_perp ha hb hc hab hw hwa hwb
  have h1 : 0 < ⟪w, c⟫ ^ 2 := by positivity
  have h2 : 0 < ‖w‖ ^ 2 := by positivity
  have h3 := mul_pos h1 hab2
  rw [this] at h3
  exact pos_of_mul_pos_left h3 h2.le

/-- formula (1) of Chapter 2 -/
lemma height_formula (h : LinearIndependent ℝ ![a, b, c]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hm : ‖m‖ = 1) {t : ℝ} (h1 : ⟪m, a⟫ = t) (h2 : ⟪m, b⟫ = t) (h3 : ⟪m, c⟫ = t) :
    gramD ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫ = t ^ 2 * (gramD ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫ +
      2 * ((1 - ⟪a, b⟫) * (1 - ⟪b, c⟫) * (1 - ⟪c, a⟫))) := by
  obtain ⟨p, q, r, e⟩ := three_comb h m
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have hba : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm _ _
  have hcb : ⟪c, b⟫ = ⟪b, c⟫ := real_inner_comm _ _
  have hac : ⟪a, c⟫ = ⟪c, a⟫ := real_inner_comm _ _
  have e0 : t * (p + q + r) = 1 := by
    have e' : ⟪m, m⟫ = ⟪m, p • a + q • b + r • c⟫ := by rw [← e]
    rw [← hmm, e']
    simp only [inner_add_right, inner_smul_right, h1, h2, h3]; ring
  rw [e] at h1 h2 h3
  simp only [inner_add_left, inner_smul_left, conj_trivial, haa, hbb, hcc, hba, hcb, hac] at h1 h2 h3
  unfold gramD
  generalize ⟪a, b⟫ = x at *
  generalize ⟪b, c⟫ = z at *
  generalize ⟪c, a⟫ = u at *
  linear_combination (-(1 + 2 * x * z * u - x ^ 2 - z ^ 2 - u ^ 2)) * e0 +
    t * ((1 - z ^ 2) + (z * u - x) + (x * z - u)) * h1 +
    t * ((z * u - x) + (1 - u ^ 2) + (x * u - z)) * h2 +
    t * ((x * z - u) + (x * u - z) + (1 - x ^ 2)) * h3

lemma heightGe_of (h : LinearIndependent ℝ ![a, b, c]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hm : ‖m‖ = 1) {t : ℝ} (ht : 0.63 < t)
    (h1 : ⟪m, a⟫ = t) (h2 : ⟪m, b⟫ = t) (h3 : ⟪m, c⟫ = t) :
    HeightGe 0.63 ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫ := by
  have hD := gram_pos h ha hb hc
  have hf := height_formula h ha hb hc hm h1 h2 h3
  refine ⟨hD, ?_⟩
  have l1 : 0 ≤ 1 - ⟪a, b⟫ := by have := real_inner_le_norm a b; rw [ha, hb] at this; linarith
  have l2 : 0 ≤ 1 - ⟪b, c⟫ := by have := real_inner_le_norm b c; rw [hb, hc] at this; linarith
  have l3 : 0 ≤ 1 - ⟪c, a⟫ := by have := real_inner_le_norm c a; rw [hc, ha] at this; linarith
  have hP := mul_nonneg (mul_nonneg l1 l2) l3
  have ht2 : (0.63 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right ht2 (add_nonneg hD.le (mul_nonneg zero_le_two hP))
  linarith

/-- The two signed angles opposite the edge `a b`. -/
lemma signed_nonneg (h : LinearIndependent ℝ ![a, b, c]) (h' : LinearIndependent ℝ ![a, b, d])
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    {t : ℝ} (ht : 0 < t) (h1 : ⟪m, a⟫ = t) (h2 : ⟪m, b⟫ = t) (h3 : ⟪m, c⟫ = t) (h4 : ⟪m, d⟫ ≤ t)
    (hwa : ⟪w, a⟫ = 0) (hwb : ⟪w, b⟫ = 0) (hwc : ⟪w, c⟫ < 0) (hwd : 0 < ⟪w, d⟫) :
    0 ≤ sgnAng ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫ + sgnAng ⟪a, b⟫ ⟪b, d⟫ ⟪d, a⟫ := by
  have hw : w ≠ 0 := by rintro rfl; simp at hwd
  have hab := abs_inner_lt_of_indep h ha hb
  have rot : ∀ {c : V3}, LinearIndependent ℝ ![a, b, c] → LinearIndependent ℝ ![b, c, a] := by
    intro c h
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg
    have := h ![g 2, g 0, g 1] (by
      rw [← hg]; simp [Fin.sum_univ_three]; abel)
    intro i; fin_cases i
    · simpa using this 1
    · simpa using this 2
    · simpa using this 0
  have rot2 : ∀ {c : V3}, LinearIndependent ℝ ![a, b, c] → LinearIndependent ℝ ![c, a, b] := by
    intro c h
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg
    have := h ![g 1, g 2, g 0] (by
      rw [← hg]; simp [Fin.sum_univ_three]; abel)
    intro i; fin_cases i
    · simpa using this 2
    · simpa using this 0
    · simpa using this 1
  have D1 := gram_pos h ha hb hc
  have D2 := gram_pos h' ha hb hd
  rw [sgnAng_eq _ _ _ hab (abs_inner_lt_of_indep (rot h) hb hc) (abs_inner_lt_of_indep (rot2 h) hc ha) D1,
    sgnAng_eq _ _ _ hab (abs_inner_lt_of_indep (rot h') hb hd) (abs_inner_lt_of_indep (rot2 h') hd ha) D2]
  have g1 := gram_perp ha hb hc hab hw hwa hwb
  have g2 := gram_perp ha hb hd hab hw hwa hwb
  -- write `m = A (a + b) + C w`
  have hwp : 0 < ‖w‖ ^ 2 := by positivity
  have hww : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm _ _
  have hab' := abs_lt.1 hab
  have hi : LinearIndependent ℝ ![a, b, w] := by
    have haw : ⟪a, w⟫ = 0 := by rw [real_inner_comm]; exact hwa
    have hbw : ⟪b, w⟫ = 0 := by rw [real_inner_comm]; exact hwb
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have g2 : g 2 = 0 := by
      have e3 := congrArg (fun x => ⟪x, w⟫) hg
      simp [Fin.sum_univ_three, inner_add_left, inner_smul_left, haw, hbw, hw] at e3
      exact e3
    rw [Fintype.linearIndependent_iff] at h
    have := h ![g 0, g 1, 0] (by
      rw [← hg]; simp [Fin.sum_univ_three, g2])
    intro i; fin_cases i
    · simpa using this 0
    · simpa using this 1
    · exact g2
  obtain ⟨A, A', C, e⟩ := three_comb hi m
  have e1 : A + A' * ⟪a, b⟫ = t := by
    rw [← h1, e]; simp [inner_add_left, inner_smul_left, haa, hba, hwa, ha]
  have e2 : A * ⟪a, b⟫ + A' = t := by
    rw [← h2, e]; simp [inner_add_left, inner_smul_left, hbb, hwb, hb]
  have eA : A = A' := by
    have : (A - A') * (1 - ⟪a, b⟫) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h | h <;> linarith
  subst eA
  have hA : 0 < A := by
    have : 0 < A * (1 + ⟪a, b⟫) := by linarith
    exact pos_of_mul_pos_left this (by linarith)
  have inn : ∀ x : V3, ⟪m, x⟫ = A * (⟪b, x⟫ + ⟪x, a⟫) + C * ⟪w, x⟫ := by
    intro x; rw [e, real_inner_comm a x]; simp [inner_add_left, inner_smul_left]; ring
  rw [inn] at h3 h4
  set X := 1 + ⟪a, b⟫ - ⟪b, c⟫ - ⟪c, a⟫ with hX
  set X' := 1 + ⟪a, b⟫ - ⟪b, d⟫ - ⟪d, a⟫ with hX'
  have k1 : C * ⟪w, c⟫ = A * X := by rw [hX]; linear_combination h3 - e1
  have k2 : C * ⟪w, d⟫ ≤ A * X' := by rw [hX']; nlinarith
  set s := √(1 - ⟪a, b⟫ ^ 2) with hs
  have hs2 : 0 < 1 - ⟪a, b⟫ ^ 2 := by nlinarith
  have hsp : 0 < s := Real.sqrt_pos.2 hs2
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have s1 : √(gramD ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫) = -⟪w, c⟫ * s / ‖w‖ := by
    refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (mul_pos (by linarith) hsp) hw')).2 ?_
    rw [← pow_two, div_pow, mul_pow,
      Real.sq_sqrt hs2.le, neg_sq, g1]
    field_simp
  have s2 : √(gramD ⟪a, b⟫ ⟪b, d⟫ ⟪d, a⟫) = ⟪w, d⟫ * s / ‖w‖ := by
    refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (mul_pos hwd hsp) hw')).2 ?_
    rw [← pow_two, div_pow, mul_pow,
      Real.sq_sqrt hs2.le, g2]
    field_simp
  have p1 : 0 < √(gramD ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫) := Real.sqrt_pos.2 D1
  have p2 : 0 < √(gramD ⟪a, b⟫ ⟪b, d⟫ ⟪d, a⟫) := Real.sqrt_pos.2 D2
  have key : -(X / √(gramD ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫)) ≤ X' / √(gramD ⟪a, b⟫ ⟪b, d⟫ ⟪d, a⟫) := by
    rw [← neg_div, div_le_div_iff₀ p1 p2, s1, s2]
    have : -X * ⟪w, d⟫ ≤ X' * -⟪w, c⟫ := by
      refine le_of_mul_le_mul_left ?_ hA
      have := mul_le_mul_of_nonneg_right k2 (neg_nonneg.2 hwc.le)
      linear_combination this + ⟪w, d⟫ * k1
    have := mul_le_mul_of_nonneg_right this (div_pos hsp hw').le
    calc _ = -X * ⟪w, d⟫ * (s / ‖w‖) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have := Real.arctan_mono key
  rw [Real.arctan_neg] at this
  linarith
end vec
end KeplerHand.Hull
