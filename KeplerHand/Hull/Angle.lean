module

public import KeplerHand.Hull.LP

/-! The angles at a vertex add to `2π`: the cones of the faces around it cover almost every
direction of the tangent plane exactly once, and we integrate over the circle. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
open MeasureTheory Real
namespace KeplerHand.Hull

/-- `φ` lies strictly inside the shorter arc from `α` to `β` -/
def Arc (α β : ℝ) : Set ℝ :=
  {φ | 0 < sin (φ - β) * sin (α - β) ∧ 0 < sin (φ - α) * sin (β - α)}

lemma arc_symm (α β : ℝ) : Arc α β = Arc β α := Set.ext fun _ => and_comm

lemma arc_open (α β : ℝ) : IsOpen (Arc α β) :=
  IsOpen.inter (s := {φ | 0 < sin (φ - β) * sin (α - β)}) (t := {φ | 0 < sin (φ - α) * sin (β - α)})
    (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))

lemma arc_periodic (α β : ℝ) :
    Function.Periodic ((Arc α β).indicator (fun _ => (1 : ℝ))) (2 * π) := by
  intro φ
  have : φ + 2 * π ∈ Arc α β ↔ φ ∈ Arc α β := by
    simp only [Arc, Set.mem_ofPred_eq, show φ + 2 * π - β = φ - β + 2 * π by ring,
      show φ + 2 * π - α = φ - α + 2 * π by ring, sin_add_two_pi]
  by_cases h : φ ∈ Arc α β
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (this.1 h'))]

lemma arc_shift (α β : ℝ) (m : ℤ) : Arc α (β + m * (2 * π)) = Arc α β := by
  ext φ
  simp only [Arc, Set.mem_ofPred_eq, show φ - (β + m * (2 * π)) = φ - β - m * (2 * π) by ring,
    show α - (β + m * (2 * π)) = α - β - m * (2 * π) by ring,
    show β + m * (2 * π) - α = β - α + m * (2 * π) by ring,
    sin_sub_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma arc_int (α β : ℝ) (a b : ℝ) :
    IntervalIntegrable ((Arc α β).indicator (fun _ => (1 : ℝ))) volume a b := by
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.1 (intervalIntegrable_const (c := (1 : ℝ)))).indicator (arc_open α β).measurableSet

lemma arc_core (α θ : ℝ) (h0 : 0 < θ) (h1 : θ < π) :
    ∫ φ in (0 : ℝ)..(2 * π), (Arc α (α + θ)).indicator (fun _ => (1 : ℝ)) φ = θ := by
  have hp := (arc_periodic α (α + θ)).intervalIntegral_add_eq 0 α
  rw [zero_add] at hp
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 h1
  rw [hp, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_indicator (arc_open _ _).measurableSet,
    Measure.restrict_restrict (arc_open _ _).measurableSet]
  have : Arc α (α + θ) ∩ Set.Ioc α (α + 2 * π) = Set.Ioo α (α + θ) := by
    ext φ
    simp only [Arc, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo,
      show α - (α + θ) = -θ by ring, show α + θ - α = θ by ring, sin_neg]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4, h5⟩
      have h3 : 0 < sin (φ - α) := pos_of_mul_pos_left h3 hs.le
      have h2 : sin (φ - (α + θ)) < 0 := by nlinarith
      have h6 : φ - α < π := by
        by_contra h
        have := sin_nonneg_of_nonneg_of_le_pi (x := φ - α - π) (by linarith) (by linarith)
        rw [sin_sub_pi] at this; linarith
      refine ⟨h4, ?_⟩
      by_contra h
      have := sin_nonneg_of_nonneg_of_le_pi (x := φ - (α + θ)) (by linarith) (by linarith)
      linarith
    · rintro ⟨h2, h3⟩
      refine ⟨⟨?_, mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hs⟩, h2,
        by linarith [pi_pos]⟩
      have := sin_neg_of_neg_of_neg_pi_lt (x := φ - (α + θ)) (by linarith) (by linarith)
      nlinarith
  rw [this]
  simp [h0.le]

lemma arc_integral (α β : ℝ) (h : sin (β - α) ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * π), (Arc α β).indicator (fun _ => (1 : ℝ)) φ = arccos (cos (β - α)) := by
  -- reduce `β - α` to `(-π, π]`
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, -π < β - α + m * (2 * π) ∧ β - α + m * (2 * π) ≤ π := by
    have h2 := toIocMod_mem_Ioc two_pi_pos (-π) (β - α)
    refine ⟨-toIocDiv two_pi_pos (-π) (β - α), ?_, ?_⟩ <;>
    · have h3 := self_sub_toIocDiv_zsmul two_pi_pos (-π) (β - α)
      rw [zsmul_eq_mul] at h3
      push_cast
      have := h2.1
      have := h2.2
      linarith
  set δ := β - α + m * (2 * π) with hδ
  have hsin : sin δ ≠ 0 := by rwa [hδ, sin_add_int_mul_two_pi]
  have hcos : cos (β - α) = cos δ := by rw [hδ, cos_add_int_mul_two_pi]
  have hA : Arc α β = Arc α (α + δ) := by
    rw [← arc_shift α β m]; congr 1; rw [hδ]; ring
  have hne : δ ≠ π := by rintro h; rw [h, sin_pi] at hsin; exact hsin rfl
  have hne0 : δ ≠ 0 := by rintro h; rw [h, sin_zero] at hsin; exact hsin rfl
  rw [hA, hcos]
  rcases lt_or_gt_of_ne hne0 with h0 | h0
  · have := arc_core (α + δ) (-δ) (by linarith) (by linarith)
    rw [show α + δ + -δ = α by ring] at this
    rw [arc_symm, this, ← cos_neg, arccos_cos (by linarith) (by linarith)]
  · rw [arc_core α δ h0 (lt_of_le_of_ne hm2 hne), arccos_cos h0.le hm2]

/-- polar coordinates around a unit vector -/
lemma exists_frame (x : V3) (hx : ‖x‖ = 1) : ∃ e₁ e₂ : V3,
    ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ⟪x, e₁⟫ = 0 ∧ ⟪x, e₂⟫ = 0 ∧
    ∀ z : V3, z = ⟪x, z⟫ • x + ⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂ := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hf : Module.finrank ℝ (ℝ ∙ x)ᗮ = 2 := by
    have : Fact (Module.finrank ℝ V3 = 2 + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton hx0
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ x)ᗮ).reindex (finCongr hf)
  have hb := orthonormal_iff_ite.1 b.orthonormal
  have hbx : ∀ i, ⟪x, (b i : V3)⟫ = 0 := fun i =>
    (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (b i).2
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  refine ⟨b 0, b 1, (hb 0 0).trans (ite_eq_left rfl), (hb 1 1).trans (ite_eq_left rfl),
    (hb 0 1).trans (ite_eq_right (by decide)),
    hbx 0, hbx 1, fun z => ?_⟩
  have hm : z - ⟪x, z⟫ • x ∈ (ℝ ∙ x)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hxx]
    ring
  have h1 := congrArg Subtype.val (b.sum_repr ⟨_, hm⟩)
  simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
    OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, inner_sub_right, inner_smul_right] at h1
  rw [real_inner_comm x (b 0 : V3), real_inner_comm x (b 1 : V3), hbx, hbx] at h1
  simp only [mul_zero, sub_zero] at h1
  rw [add_assoc, h1]; abel

variable {n : ℕ} {v : Fin n → V3} {y : Fin n → ℝ}

theorem angle_sum (G : Gen v y) (hv : ∀ i, ‖v i‖ = 1) (x : Fin n) :
    ∑ f ∈ (faces v y).filter (x ∈ ·), (∑ a ∈ f.erase x, ∑ b ∈ (f.erase x).erase a,
      ang ⟪v a, v b⟫ ⟪v b, v x⟫ ⟪v x, v a⟫) / 2 = 2 * π := by
  classical
  obtain ⟨e₁, e₂, h11, h22, h12, hx1, hx2, hz⟩ := exists_frame (v x) (hv x)
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h1x : ⟪e₁, v x⟫ = 0 := by rw [real_inner_comm]; exact hx1
  have h2x : ⟪e₂, v x⟫ = 0 := by rw [real_inner_comm]; exact hx2
  have hxx : ⟪v x, v x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hpol : ∀ a, ∃ r α : ℝ, 0 ≤ r ∧ ⟪e₁, v a⟫ = r * cos α ∧ ⟪e₂, v a⟫ = r * sin α := by
    intro a
    refine ⟨‖(⟨⟪e₁, v a⟫, ⟪e₂, v a⟫⟩ : ℂ)‖, Complex.arg ⟨⟪e₁, v a⟫, ⟪e₂, v a⟫⟩, norm_nonneg _, ?_, ?_⟩
    · rw [Complex.norm_mul_cos_arg]
    · rw [Complex.norm_mul_sin_arg]
  choose r α hr hc hs using hpol
  -- inner products in polar coordinates
  have hin : ∀ a b, ⟪v a, v b⟫ = ⟪v b, v x⟫ * ⟪v x, v a⟫ + r a * r b * cos (α b - α a) := by
    intro a b
    have : ⟪v a, v b⟫ = ⟪⟪v x, v a⟫ • v x + ⟪e₁, v a⟫ • e₁ + ⟪e₂, v a⟫ • e₂, v b⟫ := by rw [← hz]
    rw [this, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      hc a, hs a, hc b, hs b, cos_sub, real_inner_comm (v x) (v b)]
    simp only [conj_trivial]; ring
  have hr2 : ∀ a, r a ^ 2 = 1 - ⟪v x, v a⟫ ^ 2 := by
    intro a
    have := hin a a
    rw [real_inner_self_eq_norm_sq, hv, sub_self, cos_zero, real_inner_comm (v x) (v a)] at this
    linarith
  let c : ℝ → V3 := fun φ => cos φ • e₁ + sin φ • e₂
  have hcx : ∀ φ, ⟪v x, c φ⟫ = 0 := by
    intro φ; simp only [c, inner_add_right, inner_smul_right, hx1, hx2]; ring
  have hc1 : ∀ φ, ⟪e₁, c φ⟫ = cos φ := by
    intro φ; simp only [c, inner_add_right, inner_smul_right, h11, h12]; ring
  have hc2 : ∀ φ, ⟪e₂, c φ⟫ = sin φ := by
    intro φ; simp only [c, inner_add_right, inner_smul_right, h21, h22]; ring
  -- coefficients
  have hco : ∀ a b, a ≠ b → a ≠ x → b ≠ x → ∀ φ, ∀ k : Fin n → ℝ,
      c φ = ∑ i ∈ ({x, a, b} : Finset (Fin n)), k i • v i →
      sin (φ - α b) = k a * r a * sin (α a - α b) ∧ sin (φ - α a) = k b * r b * sin (α b - α a) := by
    intro a b hab hax hbx φ k hk
    rw [Finset.sum_insert (by simp [hax.symm, hbx.symm]), Finset.sum_insert (by simp [hab]),
      Finset.sum_singleton] at hk
    have h1 := hc1 φ
    have h2 := hc2 φ
    rw [hk] at h1 h2
    simp only [inner_add_right, inner_smul_right, h1x, h2x, hc, hs] at h1 h2
    rw [sin_sub, sin_sub, sin_sub, sin_sub, ← h1, ← h2]
    constructor <;> ring
  -- the description of one face
  have hface : ∀ a b, a ≠ b → a ≠ x → b ≠ x → ({x, a, b} : Finset (Fin n)) ∈ faces v y →
      sin (α b - α a) ≠ 0 ∧ 0 < r a ∧ 0 < r b := by
    intro a b hab hax hbx hf
    have H := fun φ => (exists_comb (indep_face G hf) (card3 hf) (c φ) : _)
    obtain ⟨k, hk⟩ := H (α b + π / 2)
    have h1 := (hco a b hab hax hbx _ k hk).1
    rw [show α b + π / 2 - α b = π / 2 by ring, sin_pi_div_two] at h1
    obtain ⟨k', hk'⟩ := H (α a + π / 2)
    have h2 := (hco a b hab hax hbx _ k' hk').2
    rw [show α a + π / 2 - α a = π / 2 by ring, sin_pi_div_two] at h2
    refine ⟨fun h => ?_, lt_of_le_of_ne (hr a) fun h => ?_, lt_of_le_of_ne (hr b) fun h => ?_⟩
    · rw [h] at h2; simp at h2
    · rw [← h] at h1; simp at h1
    · rw [← h] at h2; simp at h2
  have hcone : ∀ a b, a ≠ b → a ≠ x → b ≠ x → ({x, a, b} : Finset (Fin n)) ∈ faces v y →
      ∀ φ, Cone v {x} {x, a, b} (c φ) ↔ φ ∈ Arc (α a) (α b) := by
    intro a b hab hax hbx hf φ
    obtain ⟨hsn, ha, hb⟩ := hface a b hab hax hbx hf
    have hsn' : sin (α a - α b) ≠ 0 := by rw [← neg_sub, sin_neg]; exact neg_ne_zero.2 hsn
    have q1 : 0 < sin (α a - α b) ^ 2 := by positivity
    have q2 : 0 < sin (α b - α a) ^ 2 := by positivity
    have key : ∀ k : Fin n → ℝ, c φ = ∑ i ∈ ({x, a, b} : Finset (Fin n)), k i • v i →
        ((0 < k a ∧ 0 < k b) ↔ φ ∈ Arc (α a) (α b)) := by
      intro k hk
      obtain ⟨h1, h2⟩ := hco a b hab hax hbx φ k hk
      simp only [Arc, Set.mem_ofPred_eq]
      rw [h1, h2, show k a * r a * sin (α a - α b) * sin (α a - α b) =
        k a * (r a * sin (α a - α b) ^ 2) by ring, show k b * r b * sin (α b - α a) *
        sin (α b - α a) = k b * (r b * sin (α b - α a) ^ 2) by ring,
        mul_pos_iff_of_pos_right (mul_pos ha q1), mul_pos_iff_of_pos_right (mul_pos hb q2)]
    constructor
    · rintro ⟨k, hk, hp⟩
      exact (key k hk).1 ⟨hp a (by simp) (by simpa using hax), hp b (by simp) (by simpa using hbx)⟩
    · intro h
      obtain ⟨k, hk⟩ := exists_comb (indep_face G hf) (card3 hf) (c φ)
      have := (key k hk).2 h
      refine ⟨k, hk, fun i hi hix => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hix
      rcases hi with rfl | rfl | rfl
      · exact absurd rfl hix
      · exact this.1
      · exact this.2
  -- integrate one face
  have hone : ∀ f ∈ (faces v y).filter (x ∈ ·),
      IntervalIntegrable (fun φ => if Cone v {x} f (c φ) then (1 : ℝ) else 0) volume 0 (2 * π) ∧
      ∫ φ in (0 : ℝ)..(2 * π), (if Cone v {x} f (c φ) then (1 : ℝ) else 0) =
      (∑ a ∈ f.erase x, ∑ b ∈ (f.erase x).erase a,
      ang ⟪v a, v b⟫ ⟪v b, v x⟫ ⟪v x, v a⟫) / 2 := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨hf, hxf⟩ := hf
    obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.1
      (by rw [Finset.card_erase_of_mem hxf, card3 hf] : (f.erase x).card = 2)
    have hax : a ≠ x := (Finset.mem_erase.1 (by rw [hE]; simp : a ∈ f.erase x)).1
    have hbx : b ≠ x := (Finset.mem_erase.1 (by rw [hE]; simp : b ∈ f.erase x)).1
    have hfe : f = {x, a, b} := by rw [← hE, Finset.insert_erase hxf]
    rw [hE]
    subst hfe
    have hfun : (fun φ => if Cone v {x} {x, a, b} (c φ) then (1 : ℝ) else 0) =
        (Arc (α a) (α b)).indicator (fun _ => (1 : ℝ)) := by
      ext φ
      rw [Set.indicator_apply]
      simp only [hcone a b hab hax hbx hf φ]
    obtain ⟨hsn, ha, hb⟩ := hface a b hab hax hbx hf
    have hang : ∀ a b, 0 < r a → 0 < r b →
        ang ⟪v a, v b⟫ ⟪v b, v x⟫ ⟪v x, v a⟫ = arccos (cos (α b - α a)) := by
      intro a b ha hb
      unfold ang
      rw [← hr2 a, real_inner_comm (v x) (v b), ← hr2 b, sqrt_sq ha.le, sqrt_sq hb.le, hin a b,
        real_inner_comm (v x) (v b)]
      congr 1
      field_simp; ring
    refine ⟨by rw [hfun]; exact arc_int _ _ _ _, ?_⟩
    have e1 : ({a, b} : Finset (Fin n)).erase a = {b} := by
      ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
    have e2 : ({a, b} : Finset (Fin n)).erase b = {a} := by
      ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro rfl; exact ⟨hab, Or.inl rfl⟩
    rw [hfun, arc_integral _ _ hsn, Finset.sum_pair hab, e1, e2, Finset.sum_singleton,
      Finset.sum_singleton, hang a b ha hb, hang b a hb ha, ← neg_sub, cos_neg]
    ring
  -- almost every direction is covered once
  have hae : ∀ᵐ φ : ℝ, ∑ f ∈ (faces v y).filter (x ∈ ·),
      (if Cone v {x} f (c φ) then (1 : ℝ) else 0) = 1 := by
    have hbad : ∀ᵐ φ : ℝ, ∀ a, sin (φ - α a) ≠ 0 := by
      rw [ae_all_iff]
      intro a
      have hct : ({φ : ℝ | sin (φ - α a) = 0}).Countable := by
        refine (Set.countable_range fun m : ℤ => α a + m * π).mono ?_
        intro φ hφ
        obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 hφ
        exact ⟨m, by simp only [hm]; ring⟩
      filter_upwards [hct.ae_notMem volume] with φ hφ using hφ
    filter_upwards [hbad] with φ hφ
    have hN : Nondeg v y {x} (c φ) := by
      intro f hf hxf k hk i hi hix h0
      have hxf : x ∈ f := by simpa using hxf
      have hix : i ≠ x := by simpa using hix
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hix, hi⟩),
          Finset.card_erase_of_mem hxf, card3 hf] : ((f.erase x).erase i).card = 1)
      have hb' : b ∈ (f.erase x).erase i := by rw [hb]; simp
      rw [Finset.mem_erase, Finset.mem_erase] at hb'
      have hfe : f = {x, i, b} := by
        rw [← hb, Finset.insert_erase (Finset.mem_erase.2 ⟨hix, hi⟩), Finset.insert_erase hxf]
      rw [hfe] at hk
      have := (hco i b hb'.1.symm hix hb'.2.1 φ k hk).1
      rw [h0] at this
      exact hφ b (by simpa using this)
    obtain ⟨m, hm, hi⟩ := G.vert x
    obtain ⟨f, ⟨h1, h2, h3⟩, u⟩ := existsUnique_cone G (s := {x}) (c := c φ)
      ⟨m, hm, by simpa [mem_tight] using hi⟩ hN
    rw [Finset.sum_eq_single_of_mem f (Finset.mem_filter.2 ⟨h1, by simpa using h2⟩), ite_eq_left h3]
    intro g hg hne
    rw [Finset.mem_filter] at hg
    exact ite_eq_right fun h => hne (u g ⟨hg.1, by simpa using hg.2, h⟩)
  rw [← Finset.sum_congr rfl fun f hf => (hone f hf).2,
    ← intervalIntegral.integral_finsetSum fun f hf => (hone f hf).1,
    intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ)) (hae.mono fun φ h _ => h)]
  simp

end KeplerHand.Hull
