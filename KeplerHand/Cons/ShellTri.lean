module

public import KeplerHand.Contracts.Shell
public import KeplerHand.Hull
public import KeplerHand.Graph.Sides
public import KeplerHand.Cons.ShellCover

/-! Section 24, proof of Theorem 24.1, "Triangulation" and (eq:shellrange). `shellTriExists`.
The hull is triangulated as for Theorem A (`Hull.lean`): a small generic tilt chooses the triples of
points, and every statement is for the original points and supporting planes. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory
namespace KeplerHand
namespace Hull
variable {n : ℕ} {v : Fin n → V3}

/-- The triangulated hull of unit vectors with every direction within `h₀ > 0` of one of them. -/
theorem exists_gen (hv : ∀ i, ‖v i‖ = 1) (hinj : ∀ i j, i ≠ j → v i ≠ v j) {h₀ : ℝ} (hh : 0 < h₀)
    (hcov : ∀ u : V3, ‖u‖ = 1 → ∃ i, h₀ < ⟪u, v i⟫) : ∃ (y : Fin n → ℝ) (_ : Gen v y),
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
  obtain ⟨y, hI, ⟨hy1, hy2⟩, hy3⟩ :=
    ((mem_closure_iff_frequently.1 (Measure.dense_of_ae (ae_indep v) (fun _ => 1))).and_eventually
      ((E1.and E2).and E3)).exists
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
  exact ⟨y, G, fun f hf => hy3 f (indep_face G hf) (card3 hf) (exists_vtx hf)⟩

variable {y : Fin n → ℝ}

/-- The cones over the faces cover space. -/
theorem cone_cover (G : Gen v y) (c : V3) :
    ∃ f ∈ faces v y, ∃ k : Fin n → ℝ, (∀ i, 0 ≤ k i) ∧ c = ∑ i ∈ f, k i • v i := by
  classical
  obtain ⟨m₀, h₀⟩ := G.ne
  obtain ⟨m, hf, -, h3, hpos⟩ := exists_top G c (s := ∅) ⟨m₀, h₀, by simp⟩
  obtain ⟨k, hk⟩ := exists_comb (G.indep m) h3 c
  have hk0 := hpos k hk
  refine ⟨tight v y m, mem_faces.2 ⟨h3, m, hf, rfl⟩, fun i => if i ∈ tight v y m then k i else 0,
    fun i => ?_, ?_⟩
  · simp only
    split_ifs with h
    exacts [hk0 i h (by simp), le_rfl]
  · conv_lhs => rw [hk]
    exact Finset.sum_congr rfl fun i hi => by simp only [hi, ite_true]

/-- The cones over two different faces have disjoint interiors. -/
theorem cone_disjoint (_ : Gen v y) {f g : Finset (Fin n)} (hf : f ∈ faces v y)
    (hg : g ∈ faces v y) (hne : f ≠ g) :
    Disjoint (interior {x | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i ∈ f, c i • v i})
      (interior {x | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i ∈ g, c i • v i}) := by
  obtain ⟨F, T⟩ := vtx_spec hf
  obtain ⟨F', T'⟩ := vtx_spec hg
  set M := vtx v y f
  set M' := vtx v y g
  have hd : M - M' ≠ 0 := fun h => hne (by rw [← T, ← T', sub_eq_zero.1 h])
  -- on both cones `M` and `M'` give the same value
  have key : ∀ x, x ∈ {x | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i ∈ f, c i • v i} →
      x ∈ {x | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i ∈ g, c i • v i} → ⟪x, M - M'⟫ = 0 := by
    rintro x ⟨c, hc, h1⟩ ⟨c', hc', h2⟩
    rw [← T] at h1; rw [← T'] at h2
    have a1 := top_le (s := ∅) F' (by simp) h1 fun i _ _ => hc i
    have a2 := top_le (s := ∅) F (by simp) h2 fun i _ _ => hc' i
    rw [inner_sub_right]; linarith
  rw [Set.disjoint_left]
  intro x hx hx'
  have hU := Filter.inter_mem (isOpen_interior.mem_nhds hx) (isOpen_interior.mem_nhds hx')
  have hcont : Filter.Tendsto (fun t : ℝ => x + t • (M - M')) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • (M - M') := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨t, ht, ht0⟩ := ((hcont.eventually hU).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have h1 := key x (interior_subset hx) (interior_subset hx')
  have h2 := key _ (interior_subset ht.1) (interior_subset ht.2)
  rw [inner_add_left, h1, zero_add, inner_smul_left, conj_trivial] at h2
  rcases mul_eq_zero.1 h2 with h | h
  · exact (ne_of_gt ht0) h
  · exact hd (inner_self_eq_zero.1 h)

end Hull

namespace Shell
open Hull
variable {v : Fin 12 → V3}

theorem _root_.KeplerHand.IsShell.self (hv : IsShell v) (i : Fin 12) : ⟪v i, v i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hv.unit]; norm_num
theorem _root_.KeplerHand.IsShell.le_half (hv : IsShell v) {i j : Fin 12} (h : i ≠ j) :
    ⟪v i, v j⟫ ≤ 1 / 2 := by
  rcases hv.gap i j h with h | h <;> linarith

/-- If a sum `c` of corners has dot product `s` with each of them and less with the other points,
then every face with `c` in its cone contains the corners. Here `c` is a sum over `S`. -/
theorem corners_mem (hv : IsShell v) {S f : Finset (Fin 12)} {s : ℝ} (hs : 0 < s) {m : V3}
    (hf : ∀ i ∈ f, ⟪m, v i⟫ = 1) (hm : ∀ i, ⟪m, v i⟫ ≤ 1)
    (h1 : ∀ i ∈ S, ⟪∑ j ∈ S, v j, v i⟫ = s) (h2 : ∀ i ∉ S, ⟪∑ j ∈ S, v j, v i⟫ < s)
    {k : Fin 12 → ℝ} (hk : ∀ i, 0 ≤ k i) (hc : ∑ j ∈ S, v j = ∑ i ∈ f, k i • v i)
    (hlt : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪v i, v j⟫ = 1 / 2) : S ⊆ f := by
  classical
  set c := ∑ j ∈ S, v j with hcd
  -- the coefficients add to at most `|S|`
  have a1 : ∑ i ∈ f, k i ≤ S.card := by
    have e1 : ⟪m, c⟫ = ∑ i ∈ f, k i := by
      rw [hc, inner_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [inner_smul_right, hf i hi, mul_one]
    have e2 : ⟪m, c⟫ ≤ S.card := by
      rw [hcd, inner_sum]
      simpa using Finset.sum_le_card_nsmul S (fun i => ⟪m, v i⟫) 1 fun i _ => hm i
    linarith
  have a2 : ⟪c, c⟫ = S.card * s := by
    conv_lhs => rw [hcd, sum_inner]
    rw [Finset.sum_congr rfl fun i hi => (real_inner_comm _ _).trans (h1 i hi)]
    simp
  have a3 : ⟪c, c⟫ = ∑ i ∈ f, k i * ⟪c, v i⟫ := by
    conv_lhs => rw [hc]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [inner_smul_left, conj_trivial, ← hc, real_inner_comm]
  have hle : ∀ i, ⟪c, v i⟫ ≤ s := fun i => by
    by_cases hi : i ∈ S
    exacts [(h1 i hi).le, (h2 i hi).le]
  -- so only corners occur
  have a4 : ∑ i ∈ f, k i * (s - ⟪c, v i⟫) ≤ 0 := by
    have : ∑ i ∈ f, k i * (s - ⟪c, v i⟫) = (∑ i ∈ f, k i) * s - ∑ i ∈ f, k i * ⟪c, v i⟫ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← a3, a2]
    have := mul_le_mul_of_nonneg_right a1 hs.le
    linarith
  have a5 : ∀ i ∈ f, k i * (s - ⟪c, v i⟫) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hk i) (sub_nonneg.2 (hle i))).1
      (le_antisymm a4 (Finset.sum_nonneg fun i _ => mul_nonneg (hk i) (sub_nonneg.2 (hle i))))
  have a6 : ∀ i ∈ f, i ∉ S → k i = 0 := fun i hi hS =>
    (mul_eq_zero.1 (a5 i hi)).resolve_right (sub_pos.2 (h2 i hS)).ne'
  have a7 : ∑ i ∈ f, k i = S.card := by
    have : (∑ i ∈ f, k i) * s = S.card * s := by
      rw [← a2, a3, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by have := a5 i hi; linarith
    exact mul_right_cancel₀ hs.ne' this
  -- a missing corner sees too little
  intro j hj
  by_contra hjf
  have b1 : ⟪c, v j⟫ = (S.card : ℝ) / 2 := by
    rw [hc, sum_inner, ← a7, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_left, conj_trivial]
    by_cases hiS : i ∈ S
    · rw [hlt i hiS j hj (by rintro rfl; exact hjf hi)]; ring
    · rw [a6 i hi hiS]; ring
  have b2 : ⟪c, v j⟫ = 1 + ((S.card : ℝ) - 1) / 2 := by
    rw [hcd, sum_inner, ← Finset.add_sum_erase _ _ hj, hv.self,
      Finset.sum_congr rfl (g := fun _ => (1 / 2 : ℝ)) fun i hi =>
        hlt i (Finset.mem_of_mem_erase hi) j hj (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul,
      Nat.cast_sub (Finset.card_pos.2 ⟨j, hj⟩)]
    push_cast; ring
  linarith

theorem angX_eq_ang (hv : IsShell v) (x a b : Fin 12) :
    angX ⟪v x, v a⟫ ⟪v x, v b⟫ ⟪v a, v b⟫ = ang ⟪v a, v b⟫ ⟪v b, v x⟫ ⟪v x, v a⟫ := by
  have h : 0 ≤ 1 - ⟪v x, v a⟫ ^ 2 := by
    have := abs_real_inner_le_norm (v x) (v a)
    rw [hv.unit, hv.unit, mul_one] at this
    have := (sq_le_one_iff_abs_le_one _).2 this
    linarith
  unfold angX ang
  rw [Real.sqrt_mul h, real_inner_comm (v x) (v b)]
  congr 2 <;> ring

/-- The triangulated hull. -/
theorem exists_tri (hv : IsShell v) : ∃ T, IsShellTri v T := by
  classical
  have hcov := shellCovers v hv
  have hinj : ∀ i j, i ≠ j → v i ≠ v j := fun i j hij h => by
    have h1 := hv.le_half hij
    rw [h, hv.self] at h1; norm_num at h1
  obtain ⟨y, G, hsup⟩ := exists_gen hv.unit hinj (by norm_num : (0 : ℝ) < 1 / 2) hcov
  refine ⟨tri G, ?_⟩
  have hsupport : ∀ f ∈ faces v y, ∃ (m : V3) (h : ℝ), ‖m‖ = 1 ∧ 1 / 2 < h ∧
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
  -- the corners of a face are distinct and independent
  have hne : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ faces v y → a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    intro a b c hf
    have h3 := card3 hf
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · have := (Finset.card_le_card (by intro x; simp : ({a, a, c} : Finset (Fin 12)) ⊆ {a, c})).trans
        Finset.card_le_two
      omega
    · have := (Finset.card_le_card (by intro x; simp : ({a, b, b} : Finset (Fin 12)) ⊆ {a, b})).trans
        Finset.card_le_two
      omega
    · have := (Finset.card_le_card (by intro x; simp; tauto :
        ({a, b, a} : Finset (Fin 12)) ⊆ {a, b})).trans Finset.card_le_two
      omega
  have hli : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ faces v y →
      LinearIndependent ℝ ![v b, v c, v a] := by
    intro a b c hf
    obtain ⟨h1, h2, h3⟩ := hne a b c hf
    have e : ({a, b, c} : Finset (Fin 12)) = {b, c, a} := by ext t; simp; tauto
    have hL := indep_face G hf
    rw [e] at hL
    exact li3 h2 h3.symm h1.symm hL
  have hgram : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ faces v y →
      0 < gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫ := fun a b c hf =>
    gram_pos (hli a b c hf) (hv.unit _) (hv.unit _) (hv.unit _)
  have hprod : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ faces v y →
      0 < 2 * ((1 - ⟪v b, v c⟫) * (1 - ⟪v c, v a⟫) * (1 - ⟪v a, v b⟫)) := by
    intro a b c hf
    obtain ⟨h1, h2, h3⟩ := hne a b c hf
    have := hv.le_half h1; have := hv.le_half h2; have := hv.le_half h3.symm
    have p1 : 0 < 1 - ⟪v b, v c⟫ := by linarith
    have p2 : 0 < 1 - ⟪v c, v a⟫ := by linarith
    have p3 : 0 < 1 - ⟪v a, v b⟫ := by linarith
    positivity
  have hheight : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ faces v y → ∀ (m : V3) (h : ℝ), ‖m‖ = 1 →
      ⟪m, v a⟫ = h → ⟪m, v b⟫ = h → ⟪m, v c⟫ = h →
      h ^ 2 = gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫ / (gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫ +
        2 * ((1 - ⟪v b, v c⟫) * (1 - ⟪v c, v a⟫) * (1 - ⟪v a, v b⟫))) := by
    intro a b c hf m h hm h1 h2 h3
    have := height_formula (hli a b c hf) (hv.unit _) (hv.unit _) (hv.unit _) hm h2 h3 h1
    rw [eq_div_iff (add_pos (hgram a b c hf) (hprod a b c hf)).ne']
    exact this.symm
  have hquarter : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ faces v y →
      1 / 4 < gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫ / (gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫ +
        2 * ((1 - ⟪v b, v c⟫) * (1 - ⟪v c, v a⟫) * (1 - ⟪v a, v b⟫))) := by
    intro a b c hf
    obtain ⟨m, h, hm, hh, h1, -⟩ := hsupport _ hf
    rw [← hheight a b c hf m h hm (h1 a (by simp)) (h1 b (by simp)) (h1 c (by simp))]
    nlinarith
  -- a contact pair or triple lies in a face
  have hin : ∀ (S : Finset (Fin 12)) (s : ℝ), 0 < s → (∀ i ∈ S, ⟪∑ j ∈ S, v j, v i⟫ = s) →
      (∀ i ∉ S, ⟪∑ j ∈ S, v j, v i⟫ < s) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪v i, v j⟫ = 1 / 2) → ∃ f ∈ faces v y, S ⊆ f := by
    intro S s hs h1 h2 h3
    obtain ⟨f, hf, k, hk, hc⟩ := cone_cover G (∑ j ∈ S, v j)
    obtain ⟨m, hm1, hm2⟩ := hsup f hf
    exact ⟨f, hf, corners_mem hv hs hm1 hm2 h1 h2 hk hc h3⟩
  have hedge2 : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ faces v y → -(1 / 2) < ⟪v a, v b⟫ := by
    intro a b c hf
    obtain ⟨m, h, hm, hh, h1, -⟩ := hsupport _ hf
    have e := real_inner_le_norm m (v a + v b)
    rw [hm, one_mul, inner_add_right, h1 a (by simp), h1 b (by simp)] at e
    have e2 := norm_add_sq_real (v a) (v b)
    rw [hv.unit, hv.unit] at e2
    have := pow_le_pow_left₀ (by linarith) e 2
    nlinarith
  refine ⟨hsupport, fun x => ?_, ?_, ?_, ?_, hgram, ?_, ?_, ?_, hheight, ?_,
    cone_cover G, fun f hf g hg h => cone_disjoint G hf hg h⟩
  · rw [← angle_sum G hv.unit x]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold angFace
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => angX_eq_ang hv x a b
  · intro a b c d hcd hf hf'
    obtain ⟨hab, hbc, hac⟩ := hne a b c hf
    obtain ⟨-, hbd, had⟩ := hne a b d hf'
    obtain ⟨F, T⟩ := vtx_spec hf
    obtain ⟨F', T'⟩ := vtx_spec hf'
    set M := vtx v y {a, b, c}
    set M' := vtx v y {a, b, d}
    have t : ∀ i, i ∈ ({a, b, c} : Finset (Fin 12)) ↔ ⟪M, v i⟫ = y i := fun i => by
      rw [← T, mem_tight]
    have t' : ∀ i, i ∈ ({a, b, d} : Finset (Fin 12)) ↔ ⟪M', v i⟫ = y i := fun i => by
      rw [← T', mem_tight]
    have s1 : ⟪M', v c⟫ < y c := lt_of_le_of_ne (F' c) fun h => by
      have := (t' c).2 h; simp [hac.symm, hbc.symm, hcd] at this
    have s2 : ⟪M, v d⟫ < y d := lt_of_le_of_ne (F d) fun h => by
      have := (t d).2 h; simp [had.symm, hbd.symm, hcd.symm] at this
    refine ⟨M' - M, ?_, ?_, ?_, ?_⟩
    · rw [inner_sub_left, (t a).1 (by simp), (t' a).1 (by simp), sub_self]
    · rw [inner_sub_left, (t b).1 (by simp), (t' b).1 (by simp), sub_self]
    · rw [inner_sub_left, (t c).1 (by simp)]; linarith
    · rw [inner_sub_left, (t' d).1 (by simp)]; linarith
  · intro a b hab h
    have h' : ⟪v b, v a⟫ = 1 / 2 := by rw [real_inner_comm]; exact h
    obtain ⟨f, hf, hS⟩ := hin {a, b} (3 / 2) (by norm_num) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.sum_pair hab, inner_add_left]
      rcases hi with rfl | rfl
      · rw [hv.self, h']; norm_num
      · rw [hv.self, h]; norm_num) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [Finset.sum_pair hab, inner_add_left]
      linarith [hv.le_half (Ne.symm hi.1), hv.le_half (Ne.symm hi.2)]) (by
      intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | assumption | exact absurd rfl hij)
    exact ⟨hab, f, hf, hS (by simp), hS (by simp)⟩
  · intro a b c hab hbc hac h1 h2 h3
    have h1' : ⟪v b, v a⟫ = 1 / 2 := by rw [real_inner_comm]; exact h1
    have h2' : ⟪v c, v b⟫ = 1 / 2 := by rw [real_inner_comm]; exact h2
    have h3' : ⟪v c, v a⟫ = 1 / 2 := by rw [real_inner_comm]; exact h3
    have es : ∑ j ∈ ({a, b, c} : Finset (Fin 12)), v j = v a + (v b + v c) := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    obtain ⟨f, hf, hS⟩ := hin {a, b, c} 2 (by norm_num) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [es, inner_add_left, inner_add_left]
      rcases hi with rfl | rfl | rfl <;> rw [hv.self] <;> linarith) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [es, inner_add_left, inner_add_left]
      linarith [hv.le_half (Ne.symm hi.1), hv.le_half (Ne.symm hi.2.1),
        hv.le_half (Ne.symm hi.2.2)]) (by
      intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        first | assumption | exact absurd rfl hij)
    have : ({a, b, c} : Finset (Fin 12)) = f := Finset.eq_of_subset_of_card_le hS (by
      rw [card3 hf, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩])
    rw [this]; exact hf
  · rintro a b ⟨hab, f, hf, ha, hb⟩
    obtain ⟨c, -, -, rfl⟩ := (tri G).face_eq_of_mem hf ha hb hab.symm
    exact hedge2 a b c hf
  · intro a b c hf
    obtain ⟨m, h, hm, hh, h1, -⟩ := hsupport _ hf
    have e := real_inner_le_norm m (v a + v b + v c)
    rw [hm, one_mul, inner_add_right, inner_add_right, h1 a (by simp), h1 b (by simp),
      h1 c (by simp)] at e
    have e2 : ‖v a + v b + v c‖ ^ 2 = 3 + 2 * (⟪v a, v b⟫ + ⟪v b, v c⟫ + ⟪v c, v a⟫) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, hv.self, real_inner_comm (v b) (v a),
        real_inner_comm (v c) (v b), real_inner_comm (v a) (v c)]
      ring
    have := pow_le_pow_left₀ (by linarith) e 2
    nlinarith
  · -- `h² > 1/4` becomes `(1-x)(1+3x) > 0`
    intro a b c hf h1 h2
    have h4 := hquarter a b c hf
    rw [lt_div_iff₀ (add_pos (hgram a b c hf) (hprod a b c hf)), h1, h2] at h4
    unfold gramD at h4
    have h3 := hv.le_half (hne a b c hf).1
    have h5 : 0 < (1 - ⟪v a, v b⟫) * (1 + 3 * ⟪v a, v b⟫) := by nlinarith
    have := pos_of_mul_pos_right h5 (by linarith : 0 ≤ 1 - ⟪v a, v b⟫)
    linarith
  · exact hquarter

/-- "There are `30` edges and `20` triangles." -/
theorem card_faces_twelve (T : SphereTri 12) : T.faces.card = 20 := by
  have := T.card_faces; omega
theorem card_edges_twelve (T : SphereTri 12) : T.edges.card = 30 := by
  have := SphereTri.card_edges (T := T); have := T.card_faces; omega

end Shell
theorem shellTriExists : ShellTriExists := fun _ hv =>
  Shell.exists_tri hv
end KeplerHand
