module

public import KeplerHand.Cons.EqualityA

/-! Section 24.7, proof of Theorem 24.3 (a): "the right side of (eq:deficitsum) is `O(R²)` for `x = 0`, because the
number of centers in `B_R` is `|B_R|/(4√2) + O(R²)`", for a periodic packing `V` of density `π/√18`.
The cells `z + F` of the period lattice tile space, each contains the same number `m` of centers, and the
cells that meet the boundary of `B_R` lie in a shell of bounded width.
* `lat_count`: lattice points in a ball. `per_count`: centers in a ball. `periodic_count`: the statement.
* `periodic_dsum`: the sum of the deficits in `B_R` is `O(R²)`. -/

@[expose] public section

open MeasureTheory Metric Filter Topology
open scoped BigOperators
namespace KeplerHand.Cons.Equal
variable (b : Module.Basis (Fin 3) ℝ V3)

/-- the lattice vector with integer coordinates `z` -/
noncomputable def lam (z : Fin 3 → ℤ) : V3 := ∑ i, (z i : ℝ) • b i
/-- the integer parts of the coordinates -/
noncomputable def fl (x : V3) : Fin 3 → ℤ := fun i => ⌊b.repr x i⌋

theorem repr_lam (z : Fin 3 → ℤ) (i : Fin 3) : b.repr (lam b z) i = z i := by
  unfold lam; rw [b.repr_sum_self]

theorem lam_inj : Function.Injective (lam b) := fun z z' h => by
  funext i
  have := congrArg (fun x => b.repr x i) h
  simp only [repr_lam] at this
  exact_mod_cast this

theorem fl_add (x : V3) (z : Fin 3 → ℤ) : fl b (x + lam b z) = fl b x + z := by
  funext i
  simp only [fl, map_add, add_apply, repr_lam, Int.floor_add_intCast, Pi.add_apply]

theorem lam_neg (z : Fin 3 → ℤ) : lam b (-z) = -lam b z := by
  simp [lam, Finset.sum_neg_distrib]

/-- a bound for the diameter of the cell -/
noncomputable def dia : ℝ := ∑ i, ‖b i‖ + 1
theorem dia_pos : 0 < dia b := by unfold dia; positivity

theorem norm_cell {x : V3} (hx : fl b x = 0) : ‖x‖ < dia b := by
  have h : ‖x‖ ≤ ∑ i, ‖b i‖ := by
    conv_lhs => rw [← b.sum_repr x]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h0 : ⌊b.repr x i⌋ = 0 := congrFun hx i
    rw [Int.floor_eq_iff] at h0
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by simpa using h0.1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by have := h0.2; simp at this; exact this.le)
  unfold dia; linarith

theorem fl_sub (x : V3) : fl b (x - lam b (fl b x)) = 0 := by
  rw [sub_eq_add_neg, ← lam_neg, fl_add, add_neg_cancel]

theorem norm_sub_lam (x : V3) : ‖x - lam b (fl b x)‖ < dia b := norm_cell b (fl_sub b x)

theorem fin_lat (ρ : ℝ) : {z | ‖lam b z‖ < ρ}.Finite := by
  let e := LinearMap.toContinuousLinearMap (b.equivFun : V3 →ₗ[ℝ] (Fin 3 → ℝ))
  refine (isCompact_closedBall (0 : Fin 3 → ℤ) (‖e‖ * |ρ|)).finite_of_discrete.subset fun z hz => ?_
  have hz' : ‖lam b z‖ < ρ := by simpa using hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : ‖e (lam b z)‖ ≤ ‖e‖ * |ρ| := (e.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hz'.le.trans (le_abs_self ρ)) (norm_nonneg _))
  have h2 := (norm_le_pi_norm (e (lam b z)) i).trans h1
  have h3 : e (lam b z) i = z i := repr_lam b z i
  rw [h3] at h2
  rw [Int.norm_eq_abs]; rwa [Real.norm_eq_abs] at h2

/-! ### The cells -/

theorem meas_cell (z : Fin 3 → ℤ) : MeasurableSet {x | fl b x = z} := by
  have : {x | fl b x = z} = ⋂ i, {x | ⌊b.repr x i⌋ = z i} := by
    ext x; simp [fl, funext_iff]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have hc : Continuous fun x => b.repr x i := (b.coord i).continuous_of_finiteDimensional
  exact (Int.measurable_floor.comp hc.measurable) (measurableSet_singleton (z i))

theorem vol_cell_eq (z : Fin 3 → ℤ) : volume {x | fl b x = z} = volume {x | fl b x = 0} := by
  have : {x | fl b x = 0} = (fun x => x + lam b z) ⁻¹' {x | fl b x = z} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, fl_add]
    constructor
    · intro h; rw [h, zero_add]
    · intro h; exact add_eq_right.1 h
  rw [this, measure_preimage_add_right]

/-- the volume of the cell -/
noncomputable def vF : ℝ := (volume {x | fl b x = 0}).toReal

theorem lat_count (ρ : ℝ) :
    ({z | ‖lam b z‖ < ρ}.ncard : ℝ) * vF b ≤ 4 * Real.pi / 3 * max (ρ + dia b) 0 ^ 3 ∧
      4 * Real.pi / 3 * (ρ - dia b) ^ 3 ≤ ({z | ‖lam b z‖ < ρ}.ncard : ℝ) * vF b := by
  classical
  have hf := fin_lat b ρ
  have hfin : ∀ z, volume {x | fl b x = z} ≠ ⊤ := fun z => by
    rw [vol_cell_eq]
    refine ((measure_mono (t := ball 0 (dia b)) fun x hx => ?_).trans_lt measure_ball_lt_top).ne
    exact mem_ball_zero_iff.2 (norm_cell b hx)
  have hvol : (volume (⋃ z ∈ hf.toFinset, {x | fl b x = z})).toReal =
      ({z | ‖lam b z‖ < ρ}.ncard : ℝ) * vF b := by
    rw [measure_biUnion_finset (fun z _ z' _ h => Set.disjoint_left.2 fun x (hx : fl b x = z) (hx' : fl b x = z') =>
        h (hx.symm.trans hx'))
      (fun z _ => meas_cell b z), ENNReal.toReal_sum fun z _ => hfin z,
      Finset.sum_congr rfl fun z _ => by rw [vol_cell_eq b z], Finset.sum_const, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card _ hf]
    rfl
  have htop : volume (⋃ z ∈ hf.toFinset, {x | fl b x = z}) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _) fun z _ => (hfin z).lt_top).ne
  rw [← hvol]
  constructor
  · rw [← Density.vol_ball 0 (le_max_right _ _)]
    refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono ?_)
    refine Set.iUnion₂_subset fun z hz x hx => ?_
    have hz : ‖lam b z‖ < ρ := hf.mem_toFinset.1 hz
    have hx : fl b x = z := hx
    have h1 := norm_sub_lam b x
    rw [hx] at h1
    have h2 := norm_add_le (x - lam b z) (lam b z)
    rw [sub_add_cancel] at h2
    exact mem_ball_zero_iff.2 (lt_max_of_lt_left (by linarith))
  · rcases le_or_gt 0 (ρ - dia b) with h | h
    · rw [← Density.vol_ball 0 h]
      refine ENNReal.toReal_mono htop (measure_mono fun x hx => ?_)
      refine Set.mem_iUnion₂.2 ⟨fl b x, hf.mem_toFinset.2 ?_, rfl⟩
      have h1 := norm_sub_lam b x
      have h2 := norm_sub_le x (x - lam b (fl b x))
      rw [sub_sub_cancel] at h2
      have := mem_ball_zero_iff.1 hx
      have h3 : ‖lam b (fl b x)‖ < ρ := by linarith
      simpa using h3
    · have h3 : (ρ - dia b) ^ 3 ≤ 0 := (Odd.pow_nonpos_iff (by decide)).2 h.le
      have := mul_nonneg_of_nonpos_of_nonpos h3 (neg_nonpos.2 (show 0 ≤ 4 * Real.pi / 3 by positivity))
      have h4 : 0 ≤ (volume (⋃ z ∈ hf.toFinset, {x | fl b x = z})).toReal := ENNReal.toReal_nonneg
      linarith

theorem vF_pos : 0 < vF b := by
  have h := (lat_count b (dia b + 1)).2
  have h1 : 0 < 4 * Real.pi / 3 * (dia b + 1 - dia b) ^ 3 := by
    rw [add_sub_cancel_left]; positivity
  exact pos_of_mul_pos_right (h1.trans_le h) (Nat.cast_nonneg _)

/-! ### Centers of a periodic packing -/

variable {b} {V : Set V3}

theorem mem_add_lam (ht : ∀ i x, x + b i ∈ V ↔ x ∈ V) (z : Fin 3 → ℤ) (x : V3) : x + lam b z ∈ V ↔ x ∈ V := by
  let P : AddSubgroup V3 :=
    { carrier := {y | ∀ x, x + y ∈ V ↔ x ∈ V}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha x => by have := ha (x + -a); rwa [neg_add_cancel_right, iff_comm] at this }
  have : lam b z ∈ P := by
    unfold lam
    refine P.sum_mem fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul]
    exact P.zsmul_mem (show b i ∈ P from ht i) (z i)
  exact this x

/-- the number of centers in a cell -/
noncomputable def perCell (b : Module.Basis (Fin 3) ℝ V3) (V : Set V3) : ℝ := (V ∩ {x | fl b x = 0}).ncard

theorem fin_cell (hV : Separated V) : (V ∩ {x | fl b x = 0}).Finite :=
  (fin_ball hV 0 (dia b)).subset fun _ hx => ⟨hx.1, mem_ball_zero_iff.2 (norm_cell b hx.2)⟩

theorem per_count (hV : Separated V) (ht : ∀ i x, x + b i ∈ V ↔ x ∈ V) (R : ℝ) :
    cnt V 0 R ≤ perCell b V * {z | ‖lam b z‖ < R + dia b}.ncard ∧
      perCell b V * {z | ‖lam b z‖ < R - dia b}.ncard ≤ cnt V 0 R := by
  have hf := fin_cell (b := b) hV
  unfold cnt perCell
  constructor
  · rw [← Nat.cast_mul, ← Set.ncard_prod]
    refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn (fun v => (v - lam b (fl b v), fl b v)) ?_ ?_
      (hf.prod (fin_lat b _)))
    · rintro v ⟨hv, hvR⟩
      refine ⟨⟨?_, fl_sub b v⟩, ?_⟩
      · rw [sub_eq_add_neg, ← lam_neg]; exact (mem_add_lam ht _ _).2 hv
      · have h1 := norm_sub_lam b v
        have h2 := norm_sub_le v (v - lam b (fl b v))
        rw [sub_sub_cancel] at h2
        have := mem_ball_zero_iff.1 hvR
        have h3 : ‖lam b (fl b v)‖ < R + dia b := by linarith
        simpa using h3
    · intro v _ w _ h
      have h := Prod.ext_iff.1 h
      have h2 : fl b v = fl b w := h.2
      have h1 : v - lam b (fl b v) = w - lam b (fl b w) := h.1
      rw [h2] at h1
      exact sub_left_inj.1 h1
  · rw [← Nat.cast_mul, ← Set.ncard_prod]
    refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn (fun p => p.1 + lam b p.2) ?_ ?_ (fin_ball hV 0 R))
    · rintro ⟨v, z⟩ ⟨⟨hv, hv0⟩, hz⟩
      refine ⟨(mem_add_lam ht z v).2 hv, mem_ball_zero_iff.2 ?_⟩
      have h1 := norm_cell b hv0
      have h2 := norm_add_le v (lam b z)
      have hz : ‖lam b z‖ < R - dia b := hz
      change ‖v + lam b z‖ < R
      linarith
    · rintro ⟨v, z⟩ ⟨⟨-, hv0⟩, -⟩ ⟨w, z'⟩ ⟨⟨-, hw0⟩, -⟩ h
      have h : v + lam b z = w + lam b z' := h
      have h1 := congrArg (fl b) h
      rw [fl_add, fl_add, show fl b v = 0 from hv0, show fl b w = 0 from hw0, zero_add, zero_add] at h1
      subst h1
      rw [add_right_cancel h]

/-- upper and lower bounds with an unknown density `m/|F|` -/
theorem per_bounds (hV : Separated V) (ht : ∀ i x, x + b i ∈ V ↔ x ∈ V) {R : ℝ} (hR : 0 ≤ R) :
    cnt V 0 R ≤ perCell b V / vF b * (4 * Real.pi / 3) * (R + 2 * dia b) ^ 3 ∧
      perCell b V / vF b * (4 * Real.pi / 3) * (R - 2 * dia b) ^ 3 ≤ cnt V 0 R := by
  have hv := vF_pos b
  have hd := dia_pos b
  have hm : 0 ≤ perCell b V := Nat.cast_nonneg _
  obtain ⟨h1, h2⟩ := per_count hV ht R
  have h3 := (lat_count b (R + dia b)).1
  have h4 := (lat_count b (R - dia b)).2
  rw [max_eq_left (by linarith), ← le_div_iff₀ hv] at h3
  rw [← div_le_iff₀ hv] at h4
  constructor
  · refine h1.trans ((mul_le_mul_of_nonneg_left h3 hm).trans (le_of_eq ?_))
    ring
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h4 hm).trans h2)
    ring

/-- the number of centers in `B_R` is `|B_R|/(4√2) + O(R²)` for a periodic packing of density `π/√18` -/
theorem periodic_count (hV : Separated V) (hP : IsPeriodic V)
    (hd : HasDensity V (Real.pi / Real.sqrt 18)) : ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
      |((V ∩ ball 0 R).ncard : ℝ) - (volume (ball (0 : V3) R)).toReal / (4 * Real.sqrt 2)| ≤ K * R ^ 2 := by
  obtain ⟨t, hli, ht⟩ := hP
  let b : Module.Basis (Fin 3) ℝ V3 := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ∀ i, b i = t i := fun i => by simp [b]
  have ht : ∀ i x, x + b i ∈ V ↔ x ∈ V := fun i x => by rw [hb]; exact ht i x
  set c := perCell b V / vF b * (4 * Real.pi / 3) with hc
  -- the density determines the constant
  have h1 : Tendsto (fun R => cnt V 0 R / R ^ 3) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (Density.tendsto_ratio c (-(2 * dia b)))
      (Density.tendsto_ratio c (2 * dia b)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with R hR
      rw [div_pow, ← mul_div_assoc, ← sub_eq_add_neg]
      exact div_le_div_of_nonneg_right (per_bounds hV ht hR.le).2 (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with R hR
      rw [div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (per_bounds hV ht hR.le).1 (by positivity)
  have h2 : Tendsto (fun R => frac V 0 R - cnt V 0 R / R ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_id.const_div_atTop 27)
    filter_upwards [eventually_ge_atTop 2] with R hR
    have hR0 : 0 < R := by linarith
    have hp : 0 < 4 * Real.pi / 3 := by positivity
    have h := occ_cnt hV 0 hR
    have e : frac V 0 R - cnt V 0 R / R ^ 3 =
        (occ V 0 R - 4 * Real.pi / 3 * cnt V 0 R) / (4 * Real.pi / 3 * R ^ 3) := by
      rw [frac_eq V 0 hR0]; field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 4 * Real.pi / 3 * R ^ 3 by positivity),
      div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    simp only [id]
    field_simp
  have h3 : c = Real.pi / Real.sqrt 18 := by
    have := (h2.add h1).congr fun R => by rw [sub_add_cancel]
    rw [zero_add] at this
    exact tendsto_nhds_unique this hd
  have hd0 := dia_pos b
  have hc0 : 0 ≤ c := h3 ▸ const_pos.le
  refine ⟨c * (3 * (2 * dia b) + 3 * (2 * dia b) ^ 2 + (2 * dia b) ^ 3), fun R hR => ?_⟩
  obtain ⟨h4, h5⟩ := per_bounds hV ht (R := R) (by linarith)
  change |cnt V 0 R - _| ≤ _
  rw [Density.vol_ball 0 (by linarith)]
  have e : 4 * Real.pi / 3 * R ^ 3 / (4 * Real.sqrt 2) = c * R ^ 3 := by
    rw [h3, ← Density.const_eq]; ring
  rw [e]
  rw [← hc] at h4 h5
  set D := 2 * dia b with hD
  have hD0 : 0 < D := by positivity
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hD2 : D ^ 2 * R ≤ D ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hD2' : 0 ≤ D ^ 2 * R := mul_nonneg (by positivity) (by linarith)
  have hD3 : D ^ 3 ≤ D ^ 3 * R ^ 2 := le_mul_of_one_le_right (by positivity) hR2
  have a1 : (R + D) ^ 3 ≤ R ^ 3 + (3 * D + 3 * D ^ 2 + D ^ 3) * R ^ 2 := by nlinarith
  have a2 : R ^ 3 - (3 * D + 3 * D ^ 2 + D ^ 3) * R ^ 2 ≤ (R - D) ^ 3 := by nlinarith
  have b1 := mul_le_mul_of_nonneg_left a1 hc0
  have b2 := mul_le_mul_of_nonneg_left a2 hc0
  rw [abs_le]; constructor <;> linarith

/-- "The right side of (eq:deficitsum) is `O(R²)` for `x = 0`": the deficits in `B_R` add to `O(R²)`. -/
theorem periodic_dsum (hA : TheoremA2) (hV : Separated V) (hP : IsPeriodic V)
    (hd : HasDensity V (Real.pi / Real.sqrt 18)) : ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
      Real.pi * k₂ * ∑ᶠ v ∈ V ∩ ball 0 R, defi V v ≤ K * R ^ 2 := by
  obtain ⟨K₁, h1⟩ := deficitSum hA
  obtain ⟨K₂, h2⟩ := periodic_count hV hP hd
  refine ⟨4 * Real.sqrt 2 * K₂ + K₁, fun R hR => (h1 V hV 0 R hR).trans ?_⟩
  have hs : 0 < 4 * Real.sqrt 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (abs_le.1 (h2 R hR)).1 hs.le
  rw [mul_sub, mul_div_cancel₀ _ hs.ne'] at h3
  linarith

/-- "If some `D_v` were positive, its translates under the periods would make the left side at least a constant
times `R³`. So all deficits vanish." The printed argument, with the error `O(R²)`. -/
theorem defi_zero_printed (hA : TheoremA2) (hV : Separated V) (hP : IsPeriodic V)
    (hd : HasDensity V (Real.pi / Real.sqrt 18)) {v : V3} (hv : v ∈ V) : defi V v = 0 := by
  by_contra hne
  obtain ⟨c, hc, R₀, -, h1⟩ := sum_defi_ge hA hV hP hv
    (lt_of_le_of_ne (defi_nonneg hA hV hv) (Ne.symm hne))
  obtain ⟨K, h2⟩ := periodic_dsum hA hV hP hd
  have hk : 0 < Real.pi * k₂ * c := mul_pos (mul_pos Real.pi_pos k₂_pos) hc
  obtain ⟨R, h3, h4, h5⟩ := ((eventually_ge_atTop R₀).and ((eventually_ge_atTop 1).and
    (eventually_gt_atTop (K / (Real.pi * k₂ * c))))).exists
  have h6 := (mul_le_mul_of_nonneg_left (h1 R h3) (mul_pos Real.pi_pos k₂_pos).le).trans (h2 R h4)
  rw [div_lt_iff₀ hk] at h5
  have h7 : 0 < R ^ 2 := by positivity
  have h8 := mul_lt_mul_of_pos_right h5 h7
  linarith

end KeplerHand.Cons.Equal
