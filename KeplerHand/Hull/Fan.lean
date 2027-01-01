module

public import KeplerHand.Hull

/-! Section 2.1, "The triangulation": heights for which every flat face is cut by the diagonals
from its first vertex. `Fan v y` says that the height of a point is below the height, over that
point, of the plane through any three later points. `exists_fan` finds such generic heights near
the constant `1`. The consequences are in `Hull/Diagonals.lean`. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory
namespace KeplerHand.Hull
variable {n : ℕ} {v : Fin n → V3}

def Fan (v : Fin n → V3) (y : Fin n → ℝ) : Prop :=
  ∀ (a : Fin n) (s : Finset (Fin n)), LinearIndepOn ℝ v (s : Set (Fin n)) → s.card = 3 →
    (∀ i ∈ s, a < i) → ∀ c : Fin n → ℝ, ∑ i ∈ s, c i = 1 → v a = ∑ i ∈ s, c i • v i →
    y a < ∑ i ∈ s, c i * y i

lemma isOpen_fan (v : Fin n → V3) : IsOpen {y | Fan v y} := by
  classical
  have : {y | Fan v y} = ⋂ (a : Fin n) (s : Finset (Fin n)),
      {y | LinearIndepOn ℝ v (s : Set (Fin n)) → s.card = 3 →
    (∀ i ∈ s, a < i) → ∀ c : Fin n → ℝ, ∑ i ∈ s, c i = 1 → v a = ∑ i ∈ s, c i • v i →
    y a < ∑ i ∈ s, c i * y i} := by ext y; simp [Fan]
  rw [this]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun s => ?_
  by_cases h : LinearIndepOn ℝ v (s : Set (Fin n)) ∧ s.card = 3 ∧ (∀ i ∈ s, a < i) ∧
      ∃ c : Fin n → ℝ, ∑ i ∈ s, c i = 1 ∧ v a = ∑ i ∈ s, c i • v i
  · obtain ⟨h1, h2, h3, c, h4, h5⟩ := h
    convert isOpen_lt (f := fun y : Fin n → ℝ => y a) (g := fun y => ∑ i ∈ s, c i * y i)
      (by fun_prop) (by fun_prop) using 1
    ext y
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h => h h1 h2 h3 c h4 h5, fun h _ _ _ c' _ h5' => ?_⟩
    have := comb_unique h1 (h5.symm.trans h5')
    have e : ∑ i ∈ s, c i * y i = ∑ i ∈ s, c' i * y i :=
      Finset.sum_congr rfl fun i hi => by rw [this i hi]
    rw [← e]; exact h
  · convert isOpen_univ
    refine iff_of_true ?_ trivial
    exact fun h1 h2 h3 c h4 h5 => absurd ⟨h1, h2, h3, c, h4, h5⟩ h

/-- rapidly decreasing displacements -/
lemma exists_disp (v : Fin n → V3) : ∃ z : Fin n → ℝ,
    ∀ (a : Fin n) (s : Finset (Fin n)), LinearIndepOn ℝ v (s : Set (Fin n)) →
    (∀ i ∈ s, a < i) → ∀ c : Fin n → ℝ, v a = ∑ i ∈ s, c i • v i →
    ∑ i ∈ s, c i * z i < z a := by
  classical
  have hC : ∀ q : Fin n × Finset (Fin n), ∃ C : ℝ, 0 ≤ C ∧
      (LinearIndepOn ℝ v (q.2 : Set (Fin n)) → ∀ c : Fin n → ℝ, v q.1 = ∑ i ∈ q.2, c i • v i →
        ∑ i ∈ q.2, |c i| ≤ C) := by
    intro q
    by_cases h : LinearIndepOn ℝ v (q.2 : Set (Fin n)) ∧
        ∃ c : Fin n → ℝ, v q.1 = ∑ i ∈ q.2, c i • v i
    · obtain ⟨h1, c, hc⟩ := h
      refine ⟨∑ i ∈ q.2, |c i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ c' hc' => ?_⟩
      have := comb_unique h1 (hc'.symm.trans hc)
      exact (Finset.sum_congr rfl fun i hi => by rw [this i hi]).le
    · exact ⟨0, le_rfl, fun h1 c hc => absurd ⟨h1, c, hc⟩ h⟩
  choose C hC0 hC using hC
  set K : ℝ := 1 + ∑ q, C q with hK
  have hK1 : 1 ≤ K := by
    have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => hC0 q
    linarith
  have hKC : ∀ q, C q < K := fun q => by
    have := Finset.single_le_sum (fun q _ => hC0 q) (Finset.mem_univ q)
    linarith
  refine ⟨fun i => K ^ (n - i.1), fun a s hs ha c hc => ?_⟩
  have h1 : ∀ i ∈ s, c i * K ^ (n - i.1) ≤ |c i| * K ^ (n - a.1 - 1) := by
    intro i hi
    have hi' : a.1 < i.1 := ha i hi
    have e : K ^ (n - i.1) ≤ K ^ (n - a.1 - 1) := pow_le_pow_right₀ hK1 (by omega)
    exact mul_le_mul (le_abs_self _) e (by positivity) (abs_nonneg _)
  refine (Finset.sum_le_sum h1).trans_lt ?_
  rw [← Finset.sum_mul]
  have h2 := hC (a, s) hs c hc
  have h3 := hKC (a, s)
  have e : n - a.1 = (n - a.1 - 1) + 1 := by have := a.2; omega
  show _ < K ^ (n - a.1)
  conv_rhs => rw [e, pow_succ, mul_comm]
  exact mul_lt_mul_of_pos_right (h2.trans_lt h3) (by positivity)

lemma fan_closure (v : Fin n → V3) : (fun _ => 1 : Fin n → ℝ) ∈ closure {y | Fan v y} := by
  obtain ⟨z, hz⟩ := exists_disp v
  have hc : Filter.Tendsto (fun t : ℝ => fun i => 1 - t * z i) (𝓝[>] 0) (𝓝 (fun _ => 1)) := by
    have : Continuous fun t : ℝ => fun i => 1 - t * z i := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro a s h1 _ h3 c h4 h5
  have ht : 0 < t := ht
  have := mul_lt_mul_of_pos_left (hz a s h1 h3 c h5) ht
  have e : ∑ i ∈ s, c i * (1 - t * z i) = 1 - t * ∑ i ∈ s, c i * z i := by
    conv_rhs => rw [← h4, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]; linarith

/-- Generic heights near `1` with the fan property. -/
theorem exists_fan (hv : ∀ i, ‖v i‖ = 1) (hinj : ∀ i j, i ≠ j → v i ≠ v j) {h₀ : ℝ} (hh : 0 < h₀)
    (hcov : ∀ u : V3, ‖u‖ = 1 → ∃ i, h₀ < ⟪u, v i⟫) : ∃ (y : Fin n → ℝ) (_ : Gen v y), Fan v y ∧
    ∀ f ∈ faces v y, ∃ m₁ : V3, (∀ i ∈ f, ⟪m₁, v i⟫ = 1) ∧ ∀ i, ⟪m₁, v i⟫ ≤ 1 := by
  classical
  have hlt : ∀ i j, i ≠ j → ⟪v i, v j⟫ < 1 := fun i j hij => by
    have h := norm_pos_iff.2 (sub_ne_zero.2 (hinj i j hij))
    have h2 := norm_sub_sq_real (v i) (v j)
    rw [hv, hv] at h2
    have := pow_pos h 2
    linarith
  -- choose the perturbation
  have E1 : ∀ᶠ y : Fin n → ℝ in 𝓝 (fun _ => 1), ∀ i, 0 < y i ∧ y i < 2 := by
    refine Filter.eventually_all.2 fun i => ?_
    have h := (continuous_apply (A := fun _ : Fin n => ℝ) i).tendsto (fun _ => 1)
    exact (h.eventually (eventually_gt_nhds one_pos)).and
      (h.eventually (eventually_lt_nhds one_lt_two))
  have E2 : ∀ᶠ y : Fin n → ℝ in 𝓝 (fun _ => 1), ∀ i j, i ≠ j → y i * ⟪v i, v j⟫ < y j := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · have hc : Continuous fun y : Fin n → ℝ => y j - y i * ⟪v i, v j⟫ := by fun_prop
      have := (hc.tendsto (fun _ => 1)).eventually
        (eventually_gt_nhds (b := 0) (by simpa using hlt i j hij))
      filter_upwards [this] with y hy _ using by linarith
  have E3 : ∀ᶠ y : Fin n → ℝ in 𝓝 (fun _ => 1), ∀ f : Finset (Fin n),
      LinearIndepOn ℝ v (f : Set (Fin n)) → f.card = 3 → (∃ m, Feas v y m ∧ tight v y m = f) →
      ∃ m₁ : V3, (∀ i ∈ f, ⟪m₁, v i⟫ = 1) ∧ ∀ i, ⟪m₁, v i⟫ ≤ 1 := by
    refine Filter.eventually_all.2 fun f => ?_
    by_cases hf : LinearIndepOn ℝ v (f : Set (Fin n)) ∧ f.card = 3
    · obtain ⟨m₁, h1, h2⟩ := near_support hf.1 hf.2
      filter_upwards [h2] with y hy _ _ hm
      obtain ⟨m, hm, rfl⟩ := hm
      exact ⟨m₁, h1, hy m (fun i hi => mem_tight.1 hi) hm⟩
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hf
  obtain ⟨W, hW, hWo, hW1⟩ := mem_nhds_iff.1 ((E1.and E2).and E3)
  obtain ⟨y, ⟨hyW, hF⟩, hI⟩ := (Measure.dense_of_ae (ae_indep v)).inter_open_nonempty _
    (hWo.inter (isOpen_fan v)) (mem_closure_iff.1 (fan_closure v) W hWo hW1)
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hW hyW
  have G : Gen v y := by
    refine ⟨⟨2 / h₀, fun m hm => ?_⟩, hI, fun i => ⟨y i • v i, fun j => ?_, ?_⟩,
      ⟨0, fun i => by rw [inner_zero_left]; exact (hy1 i).1.le⟩⟩
    · by_cases h0 : m = 0
      · rw [h0, norm_zero]; positivity
      · have hm0 : 0 < ‖m‖ := norm_pos_iff.2 h0
        obtain ⟨i, hi⟩ := hcov (‖m‖⁻¹ • m) (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne'])
        rw [inner_smul_left, conj_trivial, lt_inv_mul_iff₀ hm0] at hi
        have := hm i
        have := (hy1 i).2
        rw [le_div_iff₀ hh]
        linarith
    · rw [inner_smul_left, conj_trivial]
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, hv]; simp
      · exact (hy2 i j hij).le
    · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hv]; simp
  exact ⟨y, G, hF, fun f hf => hy3 f (indep_face G hf) (card3 hf) (exists_vtx hf)⟩

end KeplerHand.Hull
