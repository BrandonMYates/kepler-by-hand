module

public import KeplerHand.Defs

/-! A nondegenerate linear program in three variables: `P = {m | ⟪m, vᵢ⟫ ≤ yᵢ}`.
Its vertices are the faces of a simplicial hull. One lemma (`exists_top`, `top_unique`) about
the best vertex on a face of `P` gives all the combinatorics. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
namespace KeplerHand.Hull

variable {n : ℕ} (v : Fin n → V3) (y : Fin n → ℝ)

def Feas (m : V3) : Prop := ∀ i, ⟪m, v i⟫ ≤ y i
open Classical in
noncomputable def tight (m : V3) : Finset (Fin n) := Finset.univ.filter fun i => ⟪m, v i⟫ = y i

structure Gen : Prop where
  bdd : ∃ R : ℝ, ∀ m, Feas v y m → ‖m‖ ≤ R
  indep : ∀ m, LinearIndepOn ℝ v (tight v y m : Set (Fin n))
  vert : ∀ i, ∃ m, Feas v y m ∧ ⟪m, v i⟫ = y i
  ne : ∃ m, Feas v y m

open Classical in
noncomputable def faces : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun f => f.card = 3 ∧ ∃ m, Feas v y m ∧ tight v y m = f

variable {v y}

lemma mem_tight {m : V3} {i : Fin n} : i ∈ tight v y m ↔ ⟪m, v i⟫ = y i := by simp [tight]
lemma mem_faces {f : Finset (Fin n)} :
    f ∈ faces v y ↔ f.card = 3 ∧ ∃ m, Feas v y m ∧ tight v y m = f := by simp [faces]

/-- values of a functional on an independent set can be prescribed -/
lemma prescribe {f : Finset (Fin n)} (h : LinearIndepOn ℝ v (f : Set (Fin n))) (z : Fin n → ℝ) :
    ∃ m : V3, ∀ i ∈ f, ⟪m, v i⟫ = z i := by
  have h' : LinearIndependent ℝ (fun i : (f : Set (Fin n)) => v i) := h
  let b := Module.Basis.span h'
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (b.constr ℝ (fun i => z i.1))
  refine ⟨(InnerProductSpace.toDual ℝ V3).symm (LinearMap.toContinuousLinearMap L), ?_⟩
  intro i hi
  rw [InnerProductSpace.toDual_symm_apply]
  have h1 : L (b ⟨i, hi⟩ : V3) = z i := by
    have := congrArg (fun g => g (b ⟨i, hi⟩)) hL
    simpa using this
  have h2 : (b ⟨i, hi⟩ : V3) = v i := by
    simp [b, Module.Basis.span_apply]
  rw [h2] at h1
  simpa using h1

lemma card_le {f : Finset (Fin n)} (h : LinearIndepOn ℝ v (f : Set (Fin n))) : f.card ≤ 3 := by
  have h' : LinearIndependent ℝ (fun i : (f : Set (Fin n)) => v i) := h
  have := h'.fintype_card_le_finrank
  simpa using this

lemma exists_comb {f : Finset (Fin n)} (h : LinearIndepOn ℝ v (f : Set (Fin n)))
    (h3 : f.card = 3) (c : V3) : ∃ k : Fin n → ℝ, c = ∑ i ∈ f, k i • v i := by
  have h' : LinearIndependent ℝ (fun i : f => v i) := h
  have hs := h'.span_eq_top_of_card_eq_finrank' (by simp [h3])
  have hc : c ∈ Submodule.span ℝ (Set.range fun i : f => v i) := by rw [hs]; trivial
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hc
  classical
  refine ⟨fun i => if hi : i ∈ f then k ⟨i, hi⟩ else 0, ?_⟩
  rw [← hk, ← Finset.sum_coe_sort f]
  exact Finset.sum_congr rfl fun i _ => by simp

lemma comb_unique {f : Finset (Fin n)} (h : LinearIndepOn ℝ v (f : Set (Fin n)))
    {k l : Fin n → ℝ} (e : ∑ i ∈ f, k i • v i = ∑ i ∈ f, l i • v i) : ∀ i ∈ f, k i = l i := by
  intro i hi
  have := linearIndepOn_finset_iff.1 h (fun i => k i - l i)
    (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [e, sub_self]) i hi
  linarith

lemma exists_perp {f : Finset (Fin n)} (h : f.card < 3) :
    ∃ d : V3, d ≠ 0 ∧ ∀ i ∈ f, ⟪d, v i⟫ = 0 := by
  classical
  let S := Submodule.span ℝ ((f.image v : Finset V3) : Set V3)
  have h1 : Module.finrank ℝ S ≤ f.card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  have h2 := Submodule.finrank_add_finrank_orthogonal S
  have h3 : Module.finrank ℝ V3 = 3 := by simp
  have h4 : Sᗮ ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h2
    omega
  obtain ⟨d, hd, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  refine ⟨d, h0, fun i hi => ?_⟩
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1 hd _
    (Submodule.subset_span (by simpa using ⟨i, hi, rfl⟩))

/-- Move along `d` until a new constraint becomes tight. -/
lemma blocked (G : Gen v y) {m d : V3} (hm : Feas v y m) (hd : d ≠ 0)
    (h0 : ∀ i ∈ tight v y m, ⟪d, v i⟫ = 0) :
    ∃ t : ℝ, 0 < t ∧ Feas v y (m + t • d) ∧ (tight v y m).card < (tight v y (m + t • d)).card := by
  classical
  let J := Finset.univ.filter fun i => 0 < ⟪d, v i⟫
  have hJ : J.Nonempty := by
    by_contra hne
    have hall : ∀ i, ⟪d, v i⟫ ≤ 0 := by
      intro i; by_contra hi
      exact hne ⟨i, by simp [J]; linarith⟩
    obtain ⟨R, hR⟩ := G.bdd
    have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
    have hf : Feas v y (m + ((R + ‖m‖ + 1) / ‖d‖) • d) := by
      intro i
      have hR0 : 0 ≤ R := (norm_nonneg m).trans (hR m hm)
      have : 0 ≤ (R + ‖m‖ + 1) / ‖d‖ := by positivity
      rw [inner_add_left, inner_smul_left]
      have := mul_nonpos_of_nonneg_of_nonpos this (hall i)
      have := hm i
      simp only [conj_trivial]; linarith
    have h1 := hR _ hf
    have h2 := norm_sub_le (m + ((R + ‖m‖ + 1) / ‖d‖) • d) m
    have hR0 : 0 ≤ R := (norm_nonneg m).trans (hR m hm)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hd'.ne'] at h2
    linarith
  obtain ⟨j, hj, hmin⟩ := J.exists_min_image (fun i => (y i - ⟪m, v i⟫) / ⟪d, v i⟫) hJ
  have hjp : 0 < ⟪d, v j⟫ := by simpa [J] using hj
  have hjs : ⟪m, v j⟫ < y j := by
    refine lt_of_le_of_ne (hm j) fun h => ?_
    have := h0 j (mem_tight.2 h); linarith
  have hin : ∀ (t : ℝ) i, ⟪m + t • d, v i⟫ = ⟪m, v i⟫ + t * ⟪d, v i⟫ := by
    intro t i; rw [inner_add_left, inner_smul_left]; simp
  refine ⟨(y j - ⟪m, v j⟫) / ⟪d, v j⟫, div_pos (by linarith) hjp, ?_, ?_⟩
  · intro i
    rw [hin]
    rcases le_or_gt ⟪d, v i⟫ 0 with hi | hi
    · have := mul_nonpos_of_nonneg_of_nonpos (div_pos (sub_pos.2 hjs) hjp).le hi
      have := hm i; linarith
    · have := hmin i (by simpa [J] using hi)
      rw [le_div_iff₀ hi] at this; linarith
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun h => ?_⟩
    · rw [mem_tight, hin, h0 i hi, mul_zero, add_zero]; exact mem_tight.1 hi
    · have : j ∈ tight v y m := by
        rw [h, mem_tight, hin, div_mul_cancel₀ _ hjp.ne']; ring
      have := mem_tight.1 this; linarith

/-- A best vertex on the face `s` of `P`, with nonnegative coefficients off `s`. -/
lemma exists_top (G : Gen v y) (c : V3) {s : Finset (Fin n)}
    (hs : ∃ m, Feas v y m ∧ s ⊆ tight v y m) :
    ∃ m, Feas v y m ∧ s ⊆ tight v y m ∧ (tight v y m).card = 3 ∧
      ∀ k : Fin n → ℝ, c = ∑ i ∈ tight v y m, k i • v i → ∀ i ∈ tight v y m, i ∉ s → 0 ≤ k i := by
  classical
  let P : Set V3 := {m | Feas v y m ∧ s ⊆ tight v y m}
  have hPc : IsCompact P := by
    obtain ⟨R, hR⟩ := G.bdd
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : P = (⋂ i, {m | ⟪m, v i⟫ ≤ y i}) ∩ ⋂ i ∈ s, {m | ⟪m, v i⟫ = y i} := by
        ext m; simp [P, Feas, Finset.subset_iff, mem_tight]
      rw [this]
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop))
        (isClosed_biInter fun i _ => isClosed_eq (by fun_prop) (by fun_prop))
    · exact (Metric.isBounded_closedBall (x := (0 : V3)) (r := R)).subset
        fun m hm => by simpa using hR m hm.1
  obtain ⟨m₀, hm₀, hmax₀⟩ := hPc.exists_isMaxOn hs
    (f := fun m => ⟪c, m⟫) (by fun_prop)
  let Q : Set ℕ := {k | ∃ m ∈ P, ⟪c, m₀⟫ ≤ ⟪c, m⟫ ∧ (tight v y m).card = k}
  have hQb : BddAbove Q := ⟨3, by rintro k ⟨m, -, -, rfl⟩; exact card_le (G.indep m)⟩
  obtain ⟨m, hmP, hmc, hmk⟩ := Nat.sSup_mem (s := Q) ⟨_, m₀, hm₀, le_rfl, rfl⟩ hQb
  have hmost : ∀ m' ∈ P, ⟪c, m₀⟫ ≤ ⟪c, m'⟫ → (tight v y m').card ≤ (tight v y m).card :=
    fun m' h1 h2 => hmk ▸ le_csSup hQb ⟨m', h1, h2, rfl⟩
  have hbest : ∀ m' ∈ P, ⟪c, m'⟫ ≤ ⟪c, m⟫ := fun m' h => (hmax₀ h).trans hmc
  have hin : ∀ (m d : V3) (t : ℝ) i, ⟪m + t • d, v i⟫ = ⟪m, v i⟫ + t * ⟪d, v i⟫ := by
    intro m d t i; rw [inner_add_left, inner_smul_left]; simp
  refine ⟨m, hmP.1, hmP.2, ?_, ?_⟩
  · by_contra hne
    have hlt : (tight v y m).card < 3 := lt_of_le_of_ne (card_le (G.indep m)) hne
    obtain ⟨d, hd, hd0⟩ := exists_perp (v := v) hlt
    obtain ⟨d, hd, hd0, hcd⟩ : ∃ d : V3, d ≠ 0 ∧ (∀ i ∈ tight v y m, ⟪d, v i⟫ = 0) ∧ 0 ≤ ⟪c, d⟫ := by
      rcases le_total 0 ⟪c, d⟫ with h | h
      · exact ⟨d, hd, hd0, h⟩
      · exact ⟨-d, neg_ne_zero.2 hd, fun i hi => by rw [inner_neg_left, hd0 i hi, neg_zero],
          by rw [inner_neg_right]; linarith⟩
    obtain ⟨t, ht, hf, hcard⟩ := blocked G hmP.1 hd hd0
    refine absurd (hmost (m + t • d) ⟨hf, fun i hi => ?_⟩ ?_) (not_le.2 hcard)
    · rw [mem_tight, hin, hd0 i (hmP.2 hi), mul_zero, add_zero]; exact mem_tight.1 (hmP.2 hi)
    · rw [inner_add_right, inner_smul_right]
      have := mul_nonneg ht.le hcd; linarith
  · intro k hk i hi his
    by_contra hneg
    push Not at hneg
    obtain ⟨d, hd⟩ := prescribe (G.indep m) (fun j => if j = i then -1 else 0)
    -- a small step stays feasible
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), Feas v y (m + t • d) := by
      simp only [Feas]
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j ∈ tight v y m
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hin, hd j hj]
        have := hmP.1 j
        have ht : 0 < t := ht
        split_ifs <;> nlinarith
      · have hlt : ⟪m, v j⟫ < y j := lt_of_le_of_ne (hmP.1 j) fun h => hj (mem_tight.2 h)
        have hc : Continuous fun t : ℝ => ⟪m + t • d, v j⟫ := by fun_prop
        have := (hc.tendsto 0).eventually (eventually_lt_nhds (b := y j) (by simpa using hlt))
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun t h => le_of_lt h
    obtain ⟨t, hf, ht⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht : 0 < t := ht
    have h1 := hbest (m + t • d) ⟨hf, fun j hj => by
      rw [mem_tight, hin, hd j (hmP.2 hj), ite_eq_right (by rintro rfl; exact his hj), mul_zero, add_zero]
      exact mem_tight.1 (hmP.2 hj)⟩
    have h2 : ⟪c, d⟫ = -k i := by
      rw [hk, sum_inner, Finset.sum_eq_single_of_mem i hi]
      · rw [inner_smul_left, real_inner_comm, hd i hi]; simp
      · intro j hj hji
        rw [inner_smul_left, real_inner_comm, hd j hj, ite_eq_right hji]; simp
    rw [inner_add_right, inner_smul_right, h2] at h1
    nlinarith

lemma tight_inj (G : Gen v y) {m m' : V3} (h3 : (tight v y m).card = 3)
    (h : tight v y m ⊆ tight v y m') : m = m' := by
  obtain ⟨k, hk⟩ := exists_comb (G.indep m) h3 (m - m')
  have : ⟪m - m', m - m'⟫ = 0 := by
    have e : ⟪m - m', m - m'⟫ = ⟪∑ i ∈ tight v y m, k i • v i, m - m'⟫ := by rw [← hk]
    rw [e, sum_inner]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_smul_left, real_inner_comm, inner_sub_left, mem_tight.1 hi, mem_tight.1 (h hi)]
    simp
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- value comparison: nonnegative coefficients off `s` make a vertex optimal on `s` -/
lemma top_le {c m m' : V3} {s : Finset (Fin n)} (hf' : Feas v y m')
    (hs : s ⊆ tight v y m') {k : Fin n → ℝ}
    (hk : c = ∑ i ∈ tight v y m, k i • v i)
    (hp : ∀ i ∈ tight v y m, i ∉ s → 0 ≤ k i) : ⟪c, m'⟫ ≤ ⟪c, m⟫ := by
  rw [hk, sum_inner, sum_inner]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [inner_smul_left, inner_smul_left, real_inner_comm, real_inner_comm m, mem_tight.1 hi]
  simp only [conj_trivial]
  by_cases his : i ∈ s
  · rw [mem_tight.1 (hs his)]
  · exact mul_le_mul_of_nonneg_left (hf' i) (hp i hi his)

lemma top_unique (G : Gen v y) {c m m' : V3} {s : Finset (Fin n)}
    (hf : Feas v y m) (hf' : Feas v y m')
    (hs : s ⊆ tight v y m) (hs' : s ⊆ tight v y m') (h3 : (tight v y m).card = 3)
    {k k' : Fin n → ℝ}
    (hk : c = ∑ i ∈ tight v y m, k i • v i) (hp : ∀ i ∈ tight v y m, i ∉ s → 0 < k i)
    (hk' : c = ∑ i ∈ tight v y m', k' i • v i) (hp' : ∀ i ∈ tight v y m', i ∉ s → 0 ≤ k' i) :
    m = m' := by
  have h1 := top_le (m := m') hf hs hk' hp'
  refine tight_inj G h3 fun i hi => ?_
  by_contra hi'
  have his : i ∉ s := fun h => hi' (hs' h)
  have hlt : ⟪m', v i⟫ < y i := lt_of_le_of_ne (hf' i) fun h => hi' (mem_tight.2 h)
  refine absurd h1 (not_le.2 ?_)
  rw [hk, sum_inner, sum_inner]
  refine Finset.sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
  · rw [inner_smul_left, inner_smul_left, real_inner_comm, real_inner_comm m, mem_tight.1 hj]
    simp only [conj_trivial]
    by_cases hjs : j ∈ s
    · rw [mem_tight.1 (hs' hjs)]
    · exact mul_le_mul_of_nonneg_left (hf' j) (hp j hj hjs).le
  · rw [inner_smul_left, inner_smul_left, real_inner_comm, real_inner_comm m, mem_tight.1 hi]
    simp only [conj_trivial]
    exact mul_lt_mul_of_pos_left hlt (hp i hi his)

/-- `c` lies in the open cone of `f` modulo the span of `s`. -/
def Cone (v : Fin n → V3) (s f : Finset (Fin n)) (c : V3) : Prop :=
  ∃ k : Fin n → ℝ, c = ∑ i ∈ f, k i • v i ∧ ∀ i ∈ f, i ∉ s → 0 < k i

/-- `c` has no vanishing coefficient off `s` in a face containing `s`. -/
def Nondeg (v : Fin n → V3) (y : Fin n → ℝ) (s : Finset (Fin n)) (c : V3) : Prop :=
  ∀ f ∈ faces v y, s ⊆ f → ∀ k : Fin n → ℝ, c = ∑ i ∈ f, k i • v i → ∀ i ∈ f, i ∉ s → k i ≠ 0

lemma card3 {f : Finset (Fin n)} (hf : f ∈ faces v y) : f.card = 3 := (mem_faces.1 hf).1

lemma indep_face (G : Gen v y) {f : Finset (Fin n)} (hf : f ∈ faces v y) :
    LinearIndepOn ℝ v (f : Set (Fin n)) := by
  obtain ⟨-, m, -, rfl⟩ := mem_faces.1 hf; exact G.indep m

/-- The main count: exactly one face over `s` has `c` in its cone. -/
theorem existsUnique_cone (G : Gen v y) {c : V3} {s : Finset (Fin n)}
    (hs : ∃ m, Feas v y m ∧ s ⊆ tight v y m) (hc : Nondeg v y s c) :
    ∃! f, f ∈ faces v y ∧ s ⊆ f ∧ Cone v s f c := by
  obtain ⟨m, hf, hsm, h3, hpos⟩ := exists_top G c hs
  have hF : tight v y m ∈ faces v y := mem_faces.2 ⟨h3, m, hf, rfl⟩
  obtain ⟨k, hk⟩ := exists_comb (G.indep m) h3 c
  have hkp : ∀ i ∈ tight v y m, i ∉ s → 0 < k i := fun i hi his =>
    lt_of_le_of_ne (hpos k hk i hi his) (hc _ hF hsm k hk i hi his).symm
  refine ⟨_, ⟨hF, hsm, k, hk, hkp⟩, ?_⟩
  rintro f ⟨hfF, hsf, k', hk', hp'⟩
  obtain ⟨h3', m', hf', rfl⟩ := mem_faces.1 hfF
  rw [top_unique G hf' hf hsf hsm h3' hk' hp' hk fun i hi his => (hkp i hi his).le]

end KeplerHand.Hull
