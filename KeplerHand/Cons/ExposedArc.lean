module

public import KeplerHand.Cons.ExposedTri

/-! Lemma 24.1: cutting the cell into sectors and adding them.

The cell is seen from its centre: `G ψ = cot R(ψ)` is the largest of `c₀ = cot α` and the functions
`H (z i) ψ = ‖z i‖ cos (ψ - arg (z i))`, `‖z i‖ = cot (leg)`, one for every bisecting great circle.
`arg (z i)` is the direction of the foot. -/

@[expose] public section

open Real Set MeasureTheory
namespace KeplerHand.Cons.Exposed
noncomputable section

/-- `cot` of the distance to a great circle in direction `ψ` -/
def H (z : ℂ) (ψ : ℝ) : ℝ := z.re * cos ψ + z.im * sin ψ

theorem H_eq (z : ℂ) (ψ : ℝ) : H z ψ = ‖z‖ * cos (ψ - z.arg) := by
  rw [H, Real.cos_sub]
  linear_combination -(cos ψ * Complex.norm_mul_cos_arg z) - sin ψ * Complex.norm_mul_sin_arg z

theorem H_arg (z : ℂ) (x : ℝ) : H z (z.arg + x) = ‖z‖ * cos x := by
  rw [H_eq]; congr 2; ring

theorem H_continuous (z : ℂ) : Continuous (H z) := by unfold H; fun_prop

theorem H_periodic (z : ℂ) : Function.Periodic (H z) (2 * π) := by
  intro x; simp [H]

theorem H_le (z : ℂ) (ψ : ℝ) : H z ψ ≤ ‖z‖ := by
  rw [H_eq]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)

/-- two different sides meet in a null set of directions -/
theorem H_null {z w : ℂ} (h : z ≠ w) : volume {ψ | H z ψ = H w ψ} = 0 := by
  refine Set.Countable.measure_zero (Set.Countable.mono (s₂ := range fun k : ℤ =>
    (2 * k + 1) * π / 2 + (z - w).arg) ?_ (countable_range _)) _
  intro ψ hψ
  have e : H (z - w) ψ = H z ψ - H w ψ := by simp [H]; ring
  rw [mem_ofPred_eq] at hψ
  rw [H_eq, hψ, sub_self, mul_eq_zero, norm_eq_zero, sub_eq_zero] at e
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 (e.resolve_left h)
  exact ⟨k, by simp only; linarith⟩

/-- a sinusoid nonnegative at `0` and at `x < π` is nonnegative between -/
theorem sinusoid {P Q x y : ℝ} (h0 : 0 ≤ P) (hx : 0 ≤ P * cos x + Q * sin x) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hxp : x < π) : 0 ≤ P * cos y + Q * sin y := by
  rcases hy.eq_or_lt with rfl | hy'
  · simpa using h0
  have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi (hy'.trans_le hyx) hxp
  have h1 : 0 ≤ sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
  have h2 : 0 ≤ sin (x - y) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have : (P * cos y + Q * sin y) * sin x = sin (x - y) * P + sin y * (P * cos x + Q * sin x) := by
    rw [Real.sin_sub]; ring
  have : 0 ≤ (P * cos y + Q * sin y) * sin x := by rw [this]; positivity
  exact nonneg_of_mul_nonneg_left this hs

/-- One of the two right triangles at a side that contains its foot: it ends at a corner, whose
distance is at least `ρ₀`. -/
theorem half_arc {g : ℝ → ℝ} {c c₀ : ℝ} (hg : Continuous g) (hc0 : 0 < c₀) (hcg : ∀ x, c₀ ≤ g x)
    (h0 : g 0 = c)
    (hconv : ∀ x y, 0 ≤ y → y ≤ x → x ≤ π / 2 → g x = c * cos x → g y = c * cos y)
    (hbig : ∀ x, √2 < c * cos x → g x = c * cos x) :
    ∃ s, 0 ≤ s ∧ s < π / 2 ∧ c * cos s ≤ √2 ∧ ∀ x, 0 ≤ x → x ≤ π → (g x = c * cos x ↔ x ≤ s) := by
  have hpi := Real.pi_pos
  let P : Set ℝ := Icc 0 (π / 2) ∩ {x | g x = c * cos x}
  have hPc : IsCompact P := isCompact_Icc.inter_right (isClosed_eq hg (by fun_prop))
  have hP0 : (0 : ℝ) ∈ P := ⟨⟨le_rfl, by linarith⟩, by simp [h0]⟩
  have hs := hPc.sSup_mem ⟨0, hP0⟩
  have hub : ∀ x ∈ P, x ≤ sSup P := fun x hx => le_csSup hPc.bddAbove hx
  set s := sSup P
  have hc : 0 < c := by rw [← h0]; exact hc0.trans_le (hcg 0)
  have hlt : s < π / 2 := by
    refine lt_of_le_of_ne hs.1.2 fun e => ?_
    have := hs.2
    rw [mem_ofPred_eq, e, Real.cos_pi_div_two, mul_zero] at this
    linarith [hcg (π / 2)]
  refine ⟨s, hs.1.1, hlt, ?_, fun x hx hxp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hcon
    push Not at hcon
    have ho : IsOpen {x : ℝ | √2 < c * cos x ∧ x < π / 2} :=
      (isOpen_lt (f := fun _ : ℝ => √2) (g := fun x => c * cos x) continuous_const
        (by fun_prop)).and (isOpen_lt (f := fun x : ℝ => x) (g := fun _ => π / 2) continuous_id
        continuous_const)
    obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.1 ho s ⟨hcon, hlt⟩
    have hm : s + ε / 2 ∈ {x : ℝ | √2 < c * cos x ∧ x < π / 2} := hb (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have := hub (s + ε / 2) ⟨⟨by linarith [hs.1.1], hm.2.le⟩, hbig _ hm.1⟩
    linarith
  · refine hub x ⟨⟨hx, ?_⟩, h⟩
    by_contra hcon
    push Not at hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hcon.le (by linarith)
    nlinarith [hcg x]
  · exact hconv s x hx h hs.1.2 hs.2

variable {ι : Type*} [Fintype ι]

/-- the boundary of the cell: `cot R(ψ)` for finitely many sides and the circle of radius `α` -/
structure Bdry (z : ι → ℂ) (c₀ : ℝ) (G : ℝ → ℝ) : Prop where
  pos : 0 < c₀
  lt : c₀ < √2
  /-- every leg is at least `π/6` -/
  leg : ∀ i, ‖z i‖ ≤ √3
  cont : Continuous G
  ge : ∀ ψ, c₀ ≤ G ψ
  geH : ∀ i ψ, H (z i) ψ ≤ G ψ
  eq : ∀ ψ, G ψ = c₀ ∨ ∃ i, G ψ = H (z i) ψ
  /-- no point nearer than `ρ₀` lies beyond two bisectors (corners) -/
  corner : ∀ ψ i j, i ≠ j → √2 < H (z i) ψ → H (z j) ψ ≤ √2

variable {z : ι → ℂ} {c₀ : ℝ} {G : ℝ → ℝ}

theorem Bdry.eq_of_gt (h : Bdry z c₀ G) {i : ι} {ψ : ℝ} (hi : √2 < H (z i) ψ) :
    G ψ = H (z i) ψ := by
  rcases h.eq ψ with e | ⟨j, e⟩
  · linarith [h.geH i ψ, h.lt]
  · by_cases hij : i = j
    · rw [hij, e]
    · linarith [h.geH i ψ, h.corner ψ i j hij hi]

theorem Bdry.half (h : Bdry z c₀ G) {i : ι} (hi : √2 < ‖z i‖) (δ : ℝ) (hδ : δ = 1 ∨ δ = -1) :
    ∃ s, 0 ≤ s ∧ s < π / 2 ∧ ‖z i‖ * cos s ≤ √2 ∧ ∀ x, 0 ≤ x → x ≤ π →
      (G ((z i).arg + δ * x) = ‖z i‖ * cos x ↔ x ≤ s) := by
  have hcd (x : ℝ) : cos (δ * x) = cos x := by rcases hδ with rfl | rfl <;> simp
  have hsd (x : ℝ) : sin (δ * x) = δ * sin x := by rcases hδ with rfl | rfl <;> simp
  have hH (x : ℝ) : H (z i) ((z i).arg + δ * x) = ‖z i‖ * cos x := by rw [H_arg, hcd]
  refine half_arc (g := fun x => G ((z i).arg + δ * x)) (h.cont.comp (by fun_prop)) h.pos
    (fun x => h.ge _) ?_ ?_ ?_
  · have := h.eq_of_gt (i := i) (ψ := (z i).arg + δ * 0) (by rw [hH]; simpa using hi)
    simp only [this, hH]; simp
  · intro x y hy hyx hx hxx
    refine le_antisymm ?_ (hH y ▸ h.geH i _)
    have hpi := Real.pi_pos
    have h1 : cos x ≤ cos y := Real.cos_le_cos_of_nonneg_of_le_pi hy (by linarith) hyx
    have h1' : ‖z i‖ * cos x ≤ ‖z i‖ * cos y := by gcongr
    rcases h.eq ((z i).arg + δ * y) with e | ⟨j, e⟩
    · rw [e]; linarith [h.ge ((z i).arg + δ * x)]
    · rw [e]
      set a := (z i).arg
      have ex (u : ℝ) : H (z j) (a + δ * u) = H (z j) a * cos u +
          (δ * ((z j).im * cos a - (z j).re * sin a)) * sin u := by
        simp only [H, Real.cos_add, Real.sin_add, hcd, hsd]; ring
      have a0 : H (z j) a ≤ ‖z i‖ := by
        have h2 := h.geH j a
        rwa [h.eq_of_gt (i := i) (ψ := a) (by simpa [H_arg] using (H_arg (z i) 0 ▸ (by simpa using hi) :
          √2 < H (z i) ((z i).arg + 0))), show a = (z i).arg + 0 by simp [a], H_arg, Real.cos_zero,
          mul_one, add_zero] at h2
      have ax : H (z j) (a + δ * x) ≤ ‖z i‖ * cos x := hxx ▸ h.geH j _
      rw [ex] at ax ⊢
      have := sinusoid (P := ‖z i‖ - H (z j) a)
        (Q := -(δ * ((z j).im * cos a - (z j).re * sin a))) (x := x) (y := y)
        (by linarith) (by linarith) hy hyx (by linarith)
      linarith
  · intro x hx
    rw [h.eq_of_gt (i := i) (by rw [hH]; exact hx), hH]

/-- the directions in which side `i` bounds the cell -/
def Side (z : ι → ℂ) (G : ℝ → ℝ) (i : ι) : Set ℝ := {ψ | G ψ = H (z i) ψ}

theorem Bdry.side (h : Bdry z c₀ G) (hper : Function.Periodic G (2 * π)) {i : ι}
    (hi : √2 < ‖z i‖) : ∃ s s', (0 ≤ s ∧ s < π / 2 ∧ ‖z i‖ * cos s ≤ √2) ∧
      (0 ≤ s' ∧ s' < π / 2 ∧ ‖z i‖ * cos s' ≤ √2) ∧
      ∀ q : ℝ → ℝ, Continuous q → ∫ ψ in (-π)..π, (Side z G i).indicator (fun ψ => q (G ψ)) ψ =
        (∫ x in (0 : ℝ)..s, q (‖z i‖ * cos x)) + ∫ x in (0 : ℝ)..s', q (‖z i‖ * cos x) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h.half hi 1 (Or.inl rfl)
  obtain ⟨s', h1', h2', h3', h4'⟩ := h.half hi (-1) (Or.inr rfl)
  refine ⟨s, s', ⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩, fun q hq => ?_⟩
  have hpi := Real.pi_pos
  set a := (z i).arg with ha
  have hp : Function.Periodic ((Side z G i).indicator (fun ψ => q (G ψ))) (2 * π) := by
    intro ψ
    have : ψ + 2 * π ∈ Side z G i ↔ ψ ∈ Side z G i := by
      simp only [Side, mem_ofPred_eq, hper ψ, H_periodic (z i) ψ]
    by_cases hm : ψ ∈ Side z G i
    · rw [indicator_of_mem hm, indicator_of_mem (this.2 hm), hper ψ]
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt this.1 hm)]
  have e1 := hp.intervalIntegral_add_eq (-π) (a + -π)
  rw [show -π + 2 * π = π by ring, show a + -π + 2 * π = a + π by ring] at e1
  rw [e1, ← intervalIntegral.integral_comp_add_left
    (f := (Side z G i).indicator (fun ψ => q (G ψ))) a]
  have mem (x : ℝ) (hx : x ∈ Ioc (-π) π) : a + x ∈ Side z G i ↔ x ∈ Icc (-s') s := by
    rw [Side, mem_ofPred_eq, H_arg]
    rcases le_total 0 x with hx0 | hx0
    · have := h4 x hx0 hx.2
      rw [one_mul] at this
      rw [this, mem_Icc]
      exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
    · have := h4' (-x) (by linarith) (by linarith [hx.1])
      rw [neg_mul_neg, one_mul, Real.cos_neg] at this
      rw [this, mem_Icc]
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩
  rw [intervalIntegral.integral_of_le (by linarith)]
  have e2 : ∫ x in Ioc (-π) π, (Side z G i).indicator (fun ψ => q (G ψ)) (a + x) =
      ∫ x in Ioc (-π) π, (Icc (-s') s).indicator (fun x => q (‖z i‖ * cos x)) x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    by_cases hm : x ∈ Icc (-s') s
    · have hm' := (mem x hx).2 hm
      simp only [indicator_of_mem hm, indicator_of_mem hm']
      rw [show G (a + x) = H (z i) (a + x) from hm', H_arg]
    · simp only [indicator_of_notMem hm, indicator_of_notMem (mt (mem x hx).1 hm)]
  have hqc : Continuous fun x => q (‖z i‖ * cos x) := hq.comp (by fun_prop)
  rw [e2, setIntegral_indicator measurableSet_Icc, inter_eq_right.2
    (by intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hqc.intervalIntegrable _ _)
      (hqc.intervalIntegrable _ _), add_comm]
  congr 1
  have := intervalIntegral.integral_comp_neg (a := 0) (b := s') fun x => q (‖z i‖ * cos x)
  simp only [Real.cos_neg, neg_zero] at this
  exact this.symm

/-- `|Z| = ∫ (1 - cos R) dψ ≥ 2πκ + ε(2π) = 10 b(ρ₀) + b(2π - 5A)` -/
theorem Bdry.area (h : Bdry z c₀ G) (hper : Function.Periodic G (2 * π)) :
    5 / 3 * sig + bfun (2 * π - 5 * Astar) ≤ ∫ ψ in (-π)..π, F (G ψ) := by
  classical
  have hpi := Real.pi_pos
  let J : Finset ι := Finset.univ.filter fun i => √2 < ‖z i‖
  have hJ (i : ι) (hi : i ∈ J) := h.side hper (Finset.mem_filter.1 hi).2
  choose! s s' h1 h2 h3 using hJ
  have mS (i : ι) : MeasurableSet (Side z G i) := (isClosed_eq h.cont (H_continuous _)).measurableSet
  have hii (i : ι) (q : ℝ → ℝ) (hq : Continuous q) : IntervalIntegrable
      ((Side z G i).indicator fun ψ => q (G ψ)) volume (-π) π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (((hq.comp h.cont).integrableOn_Icc (a := -π) (b := π)).mono_set
      Ioc_subset_Icc_self).indicator (mS i)
  have hsum (q : ℝ → ℝ) (hq : Continuous q) : IntervalIntegrable (fun ψ =>
      ∑ i ∈ J, (Side z G i).indicator (fun ψ => q (G ψ)) ψ) volume (-π) π := by
    have := IntervalIntegrable.sum J fun i _ => hii i q hq
    convert this using 1; ext ψ; simp
  -- almost every direction lies in at most one side
  have hae : ∀ᵐ ψ : ℝ, ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ψ ∈ Side z G i → ψ ∉ Side z G j := by
    refine (Filter.eventually_all_finset J).2 fun i hi => (Filter.eventually_all_finset J).2 fun j hj => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    have hne : z i ≠ z j := by
      intro e
      have hi' := (Finset.mem_filter.1 hi).2
      have e1 : H (z i) ((z i).arg + 0) = ‖z i‖ := by rw [H_arg]; simp
      have := h.corner ((z i).arg + 0) i j hij (by rw [e1]; exact hi')
      rw [← e, e1] at this; linarith
    have := measure_eq_zero_iff_ae_notMem.1 (H_null hne)
    filter_upwards [this] with ψ hψ _ a c
    exact hψ (show H (z i) ψ = H (z j) ψ by rw [← show G ψ = H (z i) ψ from a]; exact c)
  have hone (ψ : ℝ) (hψ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ψ ∈ Side z G i → ψ ∉ Side z G j)
      (q : ℝ) : (∃ i ∈ J, ψ ∈ Side z G i ∧ ∑ j ∈ J, (Side z G j).indicator (fun _ => q) ψ = q) ∨
        ((∀ i ∈ J, ψ ∉ Side z G i) ∧ ∑ j ∈ J, (Side z G j).indicator (fun _ => q) ψ = 0) := by
    by_cases hc : ∃ i ∈ J, ψ ∈ Side z G i
    · obtain ⟨i, hi, hm⟩ := hc
      refine Or.inl ⟨i, hi, hm, ?_⟩
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hji =>
        indicator_of_notMem (hψ i hi j hj (Ne.symm hji) hm) _, indicator_of_mem hm]
    · push Not at hc
      exact Or.inr ⟨hc, Finset.sum_eq_zero fun j hj => indicator_of_notMem (hc j hj) _⟩
  have hsw (i : ι) (q : ℝ → ℝ) (ψ : ℝ) : (Side z G i).indicator (fun ψ => q (G ψ)) ψ =
      (Side z G i).indicator (fun _ => q (G ψ)) ψ := by simp [indicator]
  -- the angles of the sectors add up to at most `2π`
  have hang : ∑ i ∈ J, (s i + s' i) ≤ 2 * π := by
    have e : ∑ i ∈ J, (s i + s' i) =
        ∫ ψ in (-π)..π, ∑ i ∈ J, (Side z G i).indicator (fun ψ => (fun _ => (1 : ℝ)) (G ψ)) ψ := by
      rw [intervalIntegral.integral_finsetSum fun i _ => hii i (fun _ => 1) continuous_const]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [h3 i hi (fun _ => 1) continuous_const]; simp
    rw [e]
    have : ∫ ψ in (-π)..π, (1 : ℝ) = 2 * π := by simp; ring
    rw [← this]
    refine intervalIntegral.integral_mono_ae (by linarith)
      (hsum (fun _ => 1) continuous_const) (by simp) ?_
    filter_upwards [hae] with ψ hψ
    rcases hone ψ hψ 1 with ⟨_, _, _, e⟩ | ⟨_, e⟩ <;> simp only [e] <;> norm_num
  -- the area is at least the sum over the sectors
  have hq : Continuous fun c => F c - F √2 := F_continuous.sub continuous_const
  have hFs (i : ι) (hi : i ∈ J) : ∫ ψ in (-π)..π, (Side z G i).indicator
      (fun ψ => (fun c => F c - F √2) (G ψ)) ψ =
      T ‖z i‖ (s i) + T ‖z i‖ (s' i) - F √2 * (s i + s' i) := by
    rw [h3 i hi (fun c => F c - F √2) hq,
      intervalIntegral.integral_sub ((Fc_continuous _).intervalIntegrable _ _) (by simp),
      intervalIntegral.integral_sub ((Fc_continuous _).intervalIntegrable _ _) (by simp)]
    simp only [T, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlow : F √2 * (2 * π) + ∑ i ∈ J, (T ‖z i‖ (s i) + T ‖z i‖ (s' i) - F √2 * (s i + s' i)) ≤
      ∫ ψ in (-π)..π, F (G ψ) := by
    have e : F √2 * (2 * π) + ∑ i ∈ J, (T ‖z i‖ (s i) + T ‖z i‖ (s' i) - F √2 * (s i + s' i)) =
        ∫ ψ in (-π)..π, (F √2 + ∑ i ∈ J, (Side z G i).indicator
          (fun ψ => (fun c => F c - F √2) (G ψ)) ψ) := by
      rw [intervalIntegral.integral_add (by simp) (hsum (fun c => F c - F √2) hq),
        intervalIntegral.integral_finsetSum fun i _ => hii i (fun c => F c - F √2) hq, Finset.sum_congr rfl hFs]
      simp; ring
    rw [e]
    refine intervalIntegral.integral_mono_ae (by linarith)
      ((by simp : IntervalIntegrable (fun _ => F √2) volume (-π) π).add
        (hsum (fun c => F c - F √2) hq))
      ((F_continuous.comp h.cont).intervalIntegrable _ _) ?_
    filter_upwards [hae] with ψ hψ
    simp only [hsw _ (fun c => F c - F √2)]
    rcases hone ψ hψ (F (G ψ) - F √2) with ⟨_, _, _, e⟩ | ⟨hn, e⟩
    · rw [e]; linarith
    · rw [e, add_zero]
      refine F_anti ?_
      by_contra hcon
      push Not at hcon
      rcases h.eq ψ with e | ⟨j, e⟩
      · linarith [h.lt]
      · exact hn j (Finset.mem_filter.2 ⟨Finset.mem_univ _, (e ▸ hcon).trans_le (H_le _ _)⟩) e
  -- every sector has area at least `κ t + ε(t)`
  refine le_trans ?_ hlow
  rw [← kap_eps_two_pi, F_sqrt2]
  have r1 := kap_eps_le (sub_nonneg.2 hang)
  have r2 : ∑ i ∈ J, (kap * (s i + s' i) + (eps (s i) + eps (s' i))) ≤
      ∑ i ∈ J, (T ‖z i‖ (s i) + T ‖z i‖ (s' i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have a := sector_tri (h1 i hi).1 (h1 i hi).2.1 (h.leg i) (h1 i hi).2.2
    have c := sector_tri (h2 i hi).1 (h2 i hi).2.1 (h.leg i) (h2 i hi).2.2
    linarith
  have r3 := eps_add (2 * π - ∑ i ∈ J, (s i + s' i)) (∑ i ∈ J, (s i + s' i))
  rw [sub_add_cancel] at r3
  have r4 := eps_sum J fun i => s i + s' i
  have r5 : ∑ i ∈ J, eps (s i + s' i) ≤ ∑ i ∈ J, (eps (s i) + eps (s' i)) :=
    Finset.sum_le_sum fun i _ => eps_add _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at r2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

end
end KeplerHand.Cons.Exposed
