module

public import KeplerHand.Cons.Deficit

/-! Theorem 24.3 (a): a periodic packing has density `π/√18` if and only if it is a Barlow packing.
* `frac_defi`: (eq:deficitsum) as a bound for the occupied fraction, with the error `O(1/R)`.
* `sum_defi_ge`: "if some `D_v` were positive, its translates under the periods would make the left side
  at least a constant times `R³`".
* `equalityA`. -/

@[expose] public section

open MeasureTheory Metric Filter Topology
open scoped BigOperators
namespace KeplerHand.Cons.Equal

theorem frac_eq (V : Set V3) (x : V3) {R : ℝ} (hR : 0 < R) :
    frac V x R = occ V x R / (4 * Real.pi / 3 * R ^ 3) := by
  unfold frac fracR occ; rw [Density.vol_ball x hR.le]

/-- the sum of the deficits in `B_R(x)` -/
noncomputable def dsum (V : Set V3) (x : V3) (R : ℝ) : ℝ := ∑ᶠ v ∈ V ∩ ball x R, defi V v

theorem dsum_eq {V : Set V3} (hV : Separated V) (x : V3) (R : ℝ) :
    dsum V x R = ∑ v ∈ (fin_ball hV x R).toFinset, defi V v :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem dsum_nonneg (hA : TheoremA2) {V : Set V3} (hV : Separated V) (x : V3) (R : ℝ) :
    0 ≤ dsum V x R := by
  rw [dsum_eq hV]
  exact Finset.sum_nonneg fun v hv => defi_nonneg hA hV ((fin_ball hV x R).mem_toFinset.1 hv).1

/-- the coefficient of the deficits -/
noncomputable def cD : ℝ := Real.pi * k₂ / (4 * Real.sqrt 2)
theorem cD_pos : 0 < cD := div_pos (mul_pos Real.pi_pos k₂_pos) (by positivity)

theorem frac_defi (hA : TheoremA2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ V, Separated V → ∀ (x : V3) (R : ℝ), 2 ≤ R →
    frac V x R + cD * (dsum V x R / R ^ 3) ≤ Real.pi / Real.sqrt 18 + K / R := by
  obtain ⟨K₀, hK⟩ := deficitSum hA
  have hs : 0 < 4 * Real.sqrt 2 := by positivity
  refine ⟨|K₀| / (4 * Real.sqrt 2) + 27, by positivity, fun V hV x R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 := hK V hV x R (by linarith)
  have h2 := (abs_le.1 (occ_cnt hV x hR)).2
  rw [Density.vol_ball x hR0.le] at h1
  change Real.pi * k₂ * dsum V x R ≤ _ - 4 * Real.sqrt 2 * cnt V x R + _ at h1
  have h3 : K₀ * R ^ 2 ≤ |K₀| * R ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg R)
  have hp : 0 < 4 * Real.pi / 3 := by positivity
  have hR3 : 0 < R ^ 3 := by positivity
  have h4 : occ V x R / (4 * Real.pi / 3) ≤ cnt V x R + 27 * R ^ 2 := by
    rw [div_le_iff₀ hp]; linarith
  have h5 : cnt V x R ≤ (4 * Real.pi / 3 * R ^ 3 + |K₀| * R ^ 2 - Real.pi * k₂ * dsum V x R) /
      (4 * Real.sqrt 2) := by
    rw [le_div_iff₀ hs]; linarith
  have h6 : frac V x R ≤ ((4 * Real.pi / 3 * R ^ 3 + |K₀| * R ^ 2 - Real.pi * k₂ * dsum V x R) /
      (4 * Real.sqrt 2) + 27 * R ^ 2) / R ^ 3 := by
    rw [frac_eq V x hR0, ← div_div]
    exact div_le_div_of_nonneg_right (by linarith) hR3.le
  have h7 : ((4 * Real.pi / 3 * R ^ 3 + |K₀| * R ^ 2 - Real.pi * k₂ * dsum V x R) /
      (4 * Real.sqrt 2) + 27 * R ^ 2) / R ^ 3 = (4 * Real.pi / 3) / (4 * Real.sqrt 2) +
      (|K₀| / (4 * Real.sqrt 2) + 27) / R - cD * (dsum V x R / R ^ 3) := by
    unfold cD; field_simp; ring
  rw [h7, Density.const_eq] at h6
  linarith

theorem frac_le (hA : TheoremA2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ V, Separated V → ∀ (x : V3) (R : ℝ), 2 ≤ R →
    frac V x R ≤ Real.pi / Real.sqrt 18 + K / R := by
  obtain ⟨K, hK0, hK⟩ := frac_defi hA
  refine ⟨K, hK0, fun V hV x R hR => ?_⟩
  have := hK V hV x R hR
  have : 0 ≤ cD * (dsum V x R / R ^ 3) :=
    mul_nonneg cD_pos.le (div_nonneg (dsum_nonneg hA hV x R) (by positivity))
  linarith

theorem frac_nonneg (V : Set V3) (x : V3) (R : ℝ) : 0 ≤ frac V x R := by
  unfold frac fracR; positivity

/-! ### Periods -/

theorem period_sum {V : Set V3} {t : Fin 3 → V3} (ht : ∀ i x, x + t i ∈ V ↔ x ∈ V) (z : Fin 3 → ℕ) :
    ∀ x, x + ∑ i, z i • t i ∈ V ↔ x ∈ V := by
  let P : AddSubmonoid V3 :=
    { carrier := {y | ∀ x, x + y ∈ V ↔ x ∈ V}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by rw [← add_assoc, hb, ha] }
  exact P.sum_mem fun i _ => P.nsmul_mem (show t i ∈ P from ht i) (z i)

theorem sum_defi_ge (hA : TheoremA2) {V : Set V3} (hV : Separated V) (hP : IsPeriodic V) {v : V3}
    (hv : v ∈ V) (h0 : 0 < defi V v) : ∃ c > 0, ∃ R₀ > 0, ∀ R ≥ R₀, c * R ^ 3 ≤ dsum V 0 R := by
  obtain ⟨t, hli, ht⟩ := hP
  set T := ∑ i, ‖t i‖ + 1 with hT
  have hT0 : 0 < T := by positivity
  refine ⟨defi V v * (1 / (2 * T)) ^ 3, by positivity, 2 * (‖v‖ + T), by positivity, fun R hR => ?_⟩
  have hRv : 0 ≤ (R - ‖v‖) / T := div_nonneg (by linarith [norm_nonneg v]) hT0.le
  set N := ⌊(R - ‖v‖) / T⌋₊ with hN
  have hN1 : (N : ℝ) * T ≤ R - ‖v‖ := by
    have := Nat.floor_le hRv
    rwa [le_div_iff₀ hT0] at this
  have hN2 : R / (2 * T) ≤ N + 1 := by
    have h1 := (Nat.lt_floor_add_one ((R - ‖v‖) / T)).le
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) hT0]
    nlinarith [norm_nonneg v]
  have hf := fin_ball hV 0 R
  let g : (Fin 3 → Fin (N + 1)) → V3 := fun z => v + ∑ i, (z i : ℕ) • t i
  have ginj : Function.Injective g := by
    intro z z' h
    have h := add_left_cancel h
    have h2 : ∑ i, (((z i : ℕ) : ℝ) - ((z' i : ℕ) : ℝ)) • t i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
      rw [h, sub_self]
    have h3 := Fintype.linearIndependent_iff.1 hli _ h2
    funext i
    have := h3 i
    exact Fin.ext (by exact_mod_cast sub_eq_zero.1 this)
  have gmem : ∀ z, g z ∈ hf.toFinset := by
    intro z
    refine hf.mem_toFinset.2 ⟨(period_sum ht (fun i => z i) v).2 hv, ?_⟩
    rw [mem_ball_zero_iff]
    have h1 : ‖∑ i, (z i : ℕ) • t i‖ ≤ N * ∑ i, ‖t i‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 (z i).2) (norm_nonneg _)
    have h2 := norm_add_le v (∑ i, (z i : ℕ) • t i)
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have e : (N : ℝ) * ∑ i, ‖t i‖ = 0 := by rw [h0, Nat.cast_zero, zero_mul]
      have := norm_nonneg v
      change ‖v + _‖ < R
      linarith
    · have : (0 : ℝ) < N := by exact_mod_cast h0
      change ‖v + _‖ < R
      rw [hT] at hN1
      nlinarith
  have gd : ∀ z, defi V (g z) = defi V v := by
    intro z
    have : shift V (∑ i, (z i : ℕ) • t i) = V := Set.ext (period_sum ht (fun i => z i))
    rw [← defi_shift, this]
  have h1 : ∑ w ∈ Finset.univ.image g, defi V w ≤ dsum V 0 R := by
    rw [dsum_eq hV]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w hw _ =>
      defi_nonneg hA hV (hf.mem_toFinset.1 hw).1
    intro w hw
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hw
    exact gmem z
  rw [Finset.sum_image ginj.injOn, Finset.sum_congr rfl fun z _ => gd z] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at h1
  refine le_trans ?_ h1
  have h2 : (R / (2 * T)) ^ 3 ≤ ((N : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ (div_nonneg (by linarith [norm_nonneg v]) (by positivity)) hN2 3
  calc defi V v * (1 / (2 * T)) ^ 3 * R ^ 3 = (R / (2 * T)) ^ 3 * defi V v := by ring
    _ ≤ ((N : ℝ) + 1) ^ 3 * defi V v := mul_le_mul_of_nonneg_right h2 h0.le
    _ = _ := by push_cast; ring

theorem frac_isBdd (hA : TheoremA2) {V : Set V3} (hV : Separated V) :
    IsBoundedUnder (· ≤ ·) atTop (frac V 0) := by
  obtain ⟨K, hK0, hK⟩ := frac_le hA
  refine ⟨Real.pi / Real.sqrt 18 + K / 2, ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop 2] with R hR
  refine (hK V hV 0 R hR).trans ?_
  gcongr

theorem const_pos : 0 < Real.pi / Real.sqrt 18 := div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))

/-- a periodic packing of upper density `π/√18` has no deficits -/
theorem defi_zero (hA : TheoremA2) {V : Set V3} (hV : Separated V) (hP : IsPeriodic V)
    (hd : upperDensity V = Real.pi / Real.sqrt 18) {v : V3} (hv : v ∈ V) : defi V v = 0 := by
  by_contra hne
  have h0 := lt_of_le_of_ne (defi_nonneg hA hV hv) (Ne.symm hne)
  obtain ⟨c, hc, R₀, -, hR⟩ := sum_defi_ge hA hV hP hv h0
  obtain ⟨K, hK0, hK⟩ := frac_defi hA
  have hc' : 0 < cD * c := mul_pos cD_pos hc
  have key : ∀ᶠ R in atTop, frac V 0 R ≤ Real.pi / Real.sqrt 18 - cD * c / 2 := by
    filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 2,
      eventually_ge_atTop (2 * K / (cD * c))] with R h1 h2 h3
    have hR0 : 0 < R := by linarith
    have h4 := hK V hV 0 R h2
    have h5 : c ≤ dsum V 0 R / R ^ 3 := by
      rw [le_div_iff₀ (by positivity)]; exact hR R h1
    have h6 := mul_le_mul_of_nonneg_left h5 cD_pos.le
    have h7 : K / R ≤ cD * c / 2 := by
      rw [div_le_iff₀ hc'] at h3
      rw [div_le_iff₀ hR0]; linarith
    linarith
  have h1 : upperDensity V ≤ Real.pi / Real.sqrt 18 - cD * c / 2 :=
    limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun R => frac_nonneg V 0 R) key
  linarith

theorem nonempty_of_density {V : Set V3} (hd : upperDensity V = Real.pi / Real.sqrt 18) : V.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  have : frac ∅ 0 = fun _ => 0 := by funext R; simp [frac, fracR]
  unfold upperDensity at hd
  rw [this, limsup_const] at hd
  exact const_pos.ne hd

/-- **Theorem 24.3 (a)** -/
theorem equalityA (hA : TheoremA2) (hB : TheoremB) (hT : BarlowTheorem) (hD : BarlowDensity) :
    EqualityA := by
  intro V hV hP
  have key : upperDensity V = Real.pi / Real.sqrt 18 → IsBarlow V := fun hd =>
    hT V (nonempty_of_density hd) hV fun v hv => touching_of_defi hB hV hv (defi_zero hA hV hP hd hv)
  exact ⟨⟨fun h => key h.limsup_eq, fun h => (hD V h).1⟩, key, fun h => (hD V h).2.1⟩

end KeplerHand.Cons.Equal
