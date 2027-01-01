module

public import KeplerHand.CoverStep
public import KeplerHand.Hull.Comb
public import KeplerHand.Hull.Angle
public import KeplerHand.Hull.Trig

/-! `HullTriExists`. The support values `1` are perturbed generically to `y`; the faces of the
perturbed program refine the hull faces, so they triangulate the flat ones. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory
namespace KeplerHand.Hull

variable {n : ℕ} {v : Fin n → V3}

lemma li3 {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h : LinearIndepOn ℝ v (({i, j, k} : Finset (Fin n)) : Set (Fin n))) :
    LinearIndependent ℝ ![v i, v j, v k] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have H := linearIndepOn_finset_iff.1 h
    (fun x => if x = i then g 0 else if x = j then g 1 else g 2) (by
      rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
        Finset.sum_singleton]
      simp only [hij.symm, hik.symm, hjk.symm, ite_true, ite_false]
      rw [← hg]; simp [Fin.sum_univ_three, add_assoc])
  intro t; fin_cases t
  · simpa using H i (by simp)
  · simpa [hij.symm] using H j (by simp)
  · simpa [hik.symm, hjk.symm] using H k (by simp)

/-- faces of a nearby program support the original one -/
lemma near_support {f : Finset (Fin n)} (hf : LinearIndepOn ℝ v (f : Set (Fin n)))
    (h3 : f.card = 3) : ∃ m₁ : V3, (∀ i ∈ f, ⟪m₁, v i⟫ = 1) ∧
      ∀ᶠ y : Fin n → ℝ in 𝓝 (fun _ => 1), ∀ m, (∀ i ∈ f, ⟪m, v i⟫ = y i) → Feas v y m →
        ∀ i, ⟪m₁, v i⟫ ≤ 1 := by
  classical
  have hd := fun i => prescribe hf (fun j => if j = i then 1 else 0)
  choose d hd using hd
  have hM : ∀ (y : Fin n → ℝ), ∀ i ∈ f, ⟪∑ j ∈ f, y j • d j, v i⟫ = y i := by
    intro y i hi
    rw [sum_inner, Finset.sum_eq_single_of_mem i hi]
    · rw [inner_smul_left, hd i i hi]; simp
    · intro j _ hji
      rw [inner_smul_left, hd j i hi, ite_eq_right (Ne.symm hji)]; simp
  refine ⟨∑ j ∈ f, (1 : ℝ) • d j, hM (fun _ => 1), ?_⟩
  have key : ∀ i, ∀ᶠ y : Fin n → ℝ in 𝓝 (fun _ => 1), ∀ m, (∀ i ∈ f, ⟪m, v i⟫ = y i) →
      Feas v y m → ⟪∑ j ∈ f, (1 : ℝ) • d j, v i⟫ ≤ 1 := by
    intro i
    by_cases h : ⟪∑ j ∈ f, (1 : ℝ) • d j, v i⟫ ≤ 1
    · exact Filter.Eventually.of_forall fun _ _ _ _ => h
    · push Not at h
      have hcont : Continuous fun y : Fin n → ℝ => ⟪∑ j ∈ f, y j • d j, v i⟫ - y i := by fun_prop
      have := (hcont.tendsto (fun _ => 1)).eventually
        (eventually_gt_nhds (b := 0) (by simpa using h))
      filter_upwards [this] with y hy m hm hF
      have hmm : m = ∑ j ∈ f, y j • d j := by
        obtain ⟨k, hk⟩ := exists_comb hf h3 (m - ∑ j ∈ f, y j • d j)
        have h0 : ⟪m - ∑ j ∈ f, y j • d j, m - ∑ j ∈ f, y j • d j⟫ = 0 := by
          have e : ⟪m - ∑ j ∈ f, y j • d j, m - ∑ j ∈ f, y j • d j⟫ =
            ⟪m - ∑ j ∈ f, y j • d j, ∑ i ∈ f, k i • v i⟫ := by rw [← hk]
          rw [e, inner_sum]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [inner_smul_right, inner_sub_left, hm j hj, hM y j hj]; simp
        exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
      have := hF i
      rw [hmm] at this; linarith
  filter_upwards [Filter.eventually_all.2 key] with y hy m hm hF i using hy i m hm hF

/-- almost every `y` is nondegenerate -/
lemma ae_indep (v : Fin n → V3) :
    ∀ᵐ y : Fin n → ℝ, ∀ m, LinearIndepOn ℝ v (tight v y m : Set (Fin n)) := by
  classical
  have : ∀ s : Finset (Fin n), ∀ᵐ y : Fin n → ℝ, ∀ m, tight v y m = s →
      LinearIndepOn ℝ v (s : Set (Fin n)) := by
    intro s
    by_cases h : LinearIndepOn ℝ v (s : Set (Fin n))
    · exact Filter.Eventually.of_forall fun _ _ _ => h
    · rw [linearIndepOn_finset_iff] at h
      push Not at h
      obtain ⟨g, hg, i, hi, hgi⟩ := h
      let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ j ∈ s, g j • LinearMap.proj j
      have hL : ∀ y, L y = ∑ j ∈ s, g j * y j := by intro y; simp [L]
      have hne : LinearMap.ker L ≠ ⊤ := by
        intro h
        have : Pi.single i 1 ∈ LinearMap.ker L := by rw [h]; trivial
        rw [LinearMap.mem_ker, hL, Finset.sum_eq_single_of_mem i hi] at this
        · simp at this; exact hgi this
        · intro j _ hji; simp [Pi.single_apply, hji]
      have h0 := Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) _ hne
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy m hm
      refine absurd ?_ hy
      rw [SetLike.mem_coe, LinearMap.mem_ker, hL]
      have e : ⟪m, ∑ j ∈ s, g j • v j⟫ = 0 := by rw [hg, inner_zero_right]
      rw [← e, inner_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [inner_smul_right, mem_tight.1 (hm.symm ▸ hj : j ∈ tight v y m)]
  filter_upwards [ae_all_iff.2 this] with y hy m using hy _ m rfl

end KeplerHand.Hull

namespace KeplerHand
open Hull

theorem hullTriExists : HullTriExists := by
  classical
  intro n p hp hcov
  set v : Fin n → V3 := dir p with hvd
  have hpos : ∀ i, 0 < ‖p i‖ := fun i => by linarith [hp.one_le i]
  have hv : ∀ i, ‖v i‖ = 1 := fun i => by
    rw [hvd, dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i).ne']
  have hinj : ∀ i j, i ≠ j → v i ≠ v j := by
    intro i j hij h
    have h1 := hp.sep i j hij
    have e : ∀ i, p i = ‖p i‖ • v i := fun i => by
      rw [hvd, dir, smul_smul, mul_inv_cancel₀ (hpos i).ne', one_smul]
    rw [e i, e j, h, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs] at h1
    have : |‖p i‖ - ‖p j‖| ≤ 0.26 := by
      rw [abs_le]
      constructor <;> linarith [hp.one_le i, hp.le i, hp.one_le j, hp.le j]
    linarith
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
  obtain ⟨y, hI, ⟨hy1, hy2⟩, hy3⟩ :=
    ((mem_closure_iff_frequently.1 (Measure.dense_of_ae (ae_indep v) (fun _ => 1))).and_eventually
      ((E1.and E2).and E3)).exists
  have G : Gen v y := by
    refine ⟨⟨4, fun m hm => ?_⟩, hI, fun i => ⟨y i • v i, fun j => ?_, ?_⟩,
      ⟨0, fun i => by rw [inner_zero_left]; exact (hy1 i).1.le⟩⟩
    · by_cases h0 : m = 0
      · rw [h0, norm_zero]; norm_num
      · have hm0 : 0 < ‖m‖ := norm_pos_iff.2 h0
        obtain ⟨i, hi⟩ := hcov (‖m‖⁻¹ • m) (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne'])
        rw [inner_smul_left, conj_trivial, lt_inv_mul_iff₀ hm0] at hi
        have := hm i
        have := (hy1 i).2
        linarith
    · rw [inner_smul_left, conj_trivial]
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, hv]; simp
      · exact (hy2 i j hij).le
    · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hv]; simp
  have hsup : ∀ f ∈ faces v y, ∃ m₁ : V3, (∀ i ∈ f, ⟪m₁, v i⟫ = 1) ∧ ∀ i, ⟪m₁, v i⟫ ≤ 1 :=
    fun f hf => hy3 f (indep_face G hf) (card3 hf) (exists_vtx hf)
  have hsupport : ∀ f ∈ faces v y, ∃ (m : V3) (h : ℝ), ‖m‖ = 1 ∧ 0.63 < h ∧
      (∀ i ∈ f, ⟪m, v i⟫ = h) ∧ (∀ i, ⟪m, v i⟫ ≤ h) := by
    intro f hf
    obtain ⟨m, h1, h2⟩ := hsup f hf
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [card3 hf]; norm_num : 0 < f.card)
    have h0 : m ≠ 0 := by
      rintro rfl
      have := h1 i hi
      rw [inner_zero_left] at this; norm_num at this
    have hm0 : 0 < ‖m‖ := norm_pos_iff.2 h0
    have hn : ‖‖m‖⁻¹ • m‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne']
    have hle : ∀ i, ⟪‖m‖⁻¹ • m, v i⟫ ≤ ‖m‖⁻¹ := fun i => by
      rw [inner_smul_left, conj_trivial]
      exact mul_le_of_le_one_right (inv_pos.2 hm0).le (h2 i)
    obtain ⟨j, hj⟩ := hcov _ hn
    exact ⟨‖m‖⁻¹ • m, ‖m‖⁻¹, hn, hj.trans_le (hle j), fun i hi => by
      rw [inner_smul_left, conj_trivial, h1 i hi, mul_one], hle⟩
  refine ⟨tri G, hsupport, ?_, fun x => angle_sum G hv x, ?_⟩
  · intro i j k hij hjk hik hf
    have hf : ({i, j, k} : Finset (Fin n)) ∈ faces v y := hf
    obtain ⟨m, h, hm, hh, h1, -⟩ := hsupport _ hf
    have e : ({i, j, k} : Finset (Fin n)) = {j, k, i} := by ext t; simp; tauto
    have hL := indep_face G hf
    rw [e] at hL
    exact heightGe_of (li3 hjk hik.symm hij.symm hL) (hv j) (hv k) (hv i) hm hh
      (h1 j (by simp)) (h1 k (by simp)) (h1 i (by simp))
  · intro a b c d hab hcd hca hcb hda hdb hf hf'
    have hf : ({a, b, c} : Finset (Fin n)) ∈ faces v y := hf
    have hf' : ({a, b, d} : Finset (Fin n)) ∈ faces v y := hf'
    obtain ⟨m, h1, h2⟩ := hsup _ hf
    obtain ⟨F, T⟩ := vtx_spec hf
    obtain ⟨F', T'⟩ := vtx_spec hf'
    set M := vtx v y {a, b, c}
    set M' := vtx v y {a, b, d}
    have t : ∀ i, i ∈ ({a, b, c} : Finset (Fin n)) ↔ ⟪M, v i⟫ = y i := fun i => by
      rw [← T, mem_tight]
    have t' : ∀ i, i ∈ ({a, b, d} : Finset (Fin n)) ↔ ⟪M', v i⟫ = y i := fun i => by
      rw [← T', mem_tight]
    have s1 : ⟪M', v c⟫ < y c := lt_of_le_of_ne (F' c) fun h => by
      have := (t' c).2 h; simp [hca, hcb, hcd] at this
    have s2 : ⟪M, v d⟫ < y d := lt_of_le_of_ne (F d) fun h => by
      have := (t d).2 h; simp [hda, hdb, hcd.symm] at this
    refine signed_nonneg (m := m) (w := M' - M) (t := 1) (li3 hab hcb.symm hca.symm (indep_face G hf))
      (li3 hab hdb.symm hda.symm (indep_face G hf')) (hv a) (hv b) (hv c) (hv d) one_pos
      (h1 a (by simp)) (h1 b (by simp)) (h1 c (by simp)) (h2 d) ?_ ?_ ?_ ?_
    · rw [inner_sub_left, (t a).1 (by simp), (t' a).1 (by simp), sub_self]
    · rw [inner_sub_left, (t b).1 (by simp), (t' b).1 (by simp), sub_self]
    · rw [inner_sub_left, (t c).1 (by simp)]; linarith
    · rw [inner_sub_left, (t' d).1 (by simp)]; linarith

end KeplerHand
