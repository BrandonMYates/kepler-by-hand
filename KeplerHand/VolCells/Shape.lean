module

public import KeplerHand.VolCells.Bond
public import KeplerHand.VolCells.TetAngle
public import KeplerHand.VolCells.Triple
public import KeplerHand.VolCells.Disjoint
public import KeplerHand.VolCells.Cover

/-! Chapter 23, Section 1: the table of the four types. For a set `T` of one, two, three or four
sites, the volume of its cell and, in small balls around a corner or around the midpoint of an edge,
the share of the ball that the cell fills (its solid angle or its angle at the edge). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

abbrev small : Filter ℝ := 𝓝[>] (0 : ℝ)

lemma small_of {P : ℝ → Prop} {e : ℝ} (he : e > 0) (h : ∀ ε, 0 < ε → ε < e → P ε) :
    ∀ᶠ ε in small, P ε := by
  filter_upwards [Ioo_mem_nhdsGT he] with ε hε using h ε hε.1 hε.2

/-! ### Which part of `tile` is present -/

lemma joinCell_big (S : Finset V3) {T : Finset V3} (h : 4 ≤ T.card) : joinCell S T = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨y, -, hL, -⟩
  have := hL.fintype_card_le_finrank
  simp at this
  omega

lemma simpCell_ne {T : Finset V3} (h : T.card ≠ 4) : simpCell T = ∅ := by
  ext z; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨h', -⟩; exact h h'.1

lemma tile_small (S : Finset V3) {T : Finset V3} (h : T.card < 4) : tile S T = joinCell S T := by
  rw [tile, simpCell_ne h.ne, Set.union_empty]
lemma tile_four (S : Finset V3) {T : Finset V3} (h : T.card = 4) : tile S T = simpCell T := by
  rw [tile, joinCell_big S h.ge, Set.empty_union]
lemma tile_big (S : Finset V3) {T : Finset V3} (h : 5 ≤ T.card) : tile S T = ∅ := by
  rw [tile, joinCell_big S (by omega), simpCell_ne (by omega), Set.empty_union]

/-! ### Type 1 -/

/-- total solid angle of the type 1 cells at `A` -/
def sphOf (S : Finset V3) (A : V3) : ℝ := 3 * volume.real (joinCell S {A}) / (2 * √2)

lemma sqrt2_cube : √2 ^ 3 = 2 * √2 := by
  rw [pow_succ, Real.sq_sqrt (by norm_num)]

lemma vol_one (S : Finset V3) (A : V3) :
    volume.real (tile S {A}) = 2 * √2 / 3 * sphOf S A := by
  have : (0 : ℝ) < √2 := by positivity
  rw [tile_small S (by simp), sphOf]; field_simp

lemma mem_join_one (S : Finset V3) (A z : V3) : z ∈ joinCell S {A} ↔
    ∃ y ∈ Apex S {A}, ∃ s : ℝ, 0 < s ∧ s < 1 ∧ z = A + s • (y - A) := by
  constructor
  · rintro ⟨y, hy, -, c, hc, h1, rfl⟩
    simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton] at hc h1 ⊢
    exact ⟨y, hy, 1 - c A, by linarith, by linarith, by module⟩
  · rintro ⟨y, hy, s, h0, h1, rfl⟩
    refine ⟨y, hy, ?_, fun _ => 1 - s, ?_, ?_, ?_⟩
    · have hd : dist y A = √2 := hy.2 A (by simp)
      refine LinearIndependent.of_subsingleton ⟨A, by simp⟩ ?_
      intro h
      have : A = y := sub_eq_zero.1 h
      rw [this, dist_self] at hd
      exact (by positivity : (0:ℝ) < √2).ne hd
    · intro w _; linarith
    · simp; linarith
    · simp only [Finset.sum_singleton]; module

lemma ball_one (S : Finset V3) (A : V3) : ∀ᶠ ε in small,
    volume.real (tile S {A} ∩ Metric.ball A ε) = sphOf S A * (ε ^ 3 / 3) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  refine small_of h2 fun ε h0 h1 => ?_
  rw [tile_small S (by simp)]
  have e : joinCell S {A} ∩ Metric.ball A ε =
      AffineMap.homothety A (ε / √2) '' joinCell S {A} := by
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      obtain ⟨y, hy, s, hs, hs1, rfl⟩ := (mem_join_one S A z).1 hz
      have hd : dist y A = √2 := hy.2 A (by simp)
      have hb' : s * √2 < ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, hd,
          Real.norm_of_nonneg hs.le] at hb
        exact hb
      refine ⟨A + (s * √2 / ε) • (y - A), (mem_join_one S A _).2
        ⟨y, hy, _, by positivity, (div_lt_one h0).2 hb', rfl⟩, ?_⟩
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
        add_comm]
      congr 2; field_simp
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hy, s, hs, hs1, rfl⟩ := (mem_join_one S A w).1 hw
      have hd : dist y A = √2 := hy.2 A (by simp)
      have hr : 0 < ε / √2 := by positivity
      have hr1 : ε / √2 < 1 := (div_lt_one h2).2 h1
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
        add_comm]
      refine ⟨(mem_join_one S A _).2 ⟨y, hy, _, by positivity, by nlinarith, rfl⟩, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, hd,
        Real.norm_of_nonneg (by positivity)]
      calc ε / √2 * s * √2 = ε * s := by field_simp
        _ < ε := by nlinarith
  rw [e, measureReal_def, Measure.addHaar_image_homothety, ENNReal.toReal_mul, ← measureReal_def,
    sphOf, ENNReal.toReal_ofReal (abs_nonneg _)]
  have : Module.finrank ℝ V3 = 3 := by simp
  rw [this, abs_of_nonneg (by positivity), div_pow, sqrt2_cube]
  field_simp

/-! ### Type 2 -/

lemma join_two_empty (S : Finset V3) {A C : V3} (hAC : A ≠ C) (h : 2 * √2 ≤ dist A C) :
    joinCell S {A, C} = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨y, hy, hL, -⟩
  have hA : ‖A - y‖ = √2 := by rw [← dist_eq_norm, dist_comm]; exact hy.2 A (by simp)
  have hC : ‖C - y‖ = √2 := by rw [← dist_eq_norm, dist_comm]; exact hy.2 C (by simp)
  have hs := parallelogram_law_with_norm ℝ (A - y) (C - y)
  rw [show A - y - (C - y) = A - C by abel, ← dist_eq_norm A C, hA, hC,
    Real.sq_sqrt (by norm_num)] at hs
  have h4 : (8 : ℝ) ≤ dist A C ^ 2 := by
    nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h0 : ‖A - y + (C - y)‖ = 0 := by nlinarith [norm_nonneg (A - y + (C - y))]
  have h0 := norm_eq_zero.1 h0
  have hp : LinearIndependent ℝ ![A - y, C - y] := by
    let e : Fin 2 → ({A, C} : Finset V3) := ![⟨A, by simp⟩, ⟨C, by simp⟩]
    have he : Function.Injective e := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [e]
    convert hL.comp e he using 1
    funext i; fin_cases i <;> rfl
  have := (LinearIndependent.pair_iff.1 hp 1 1 (by simpa using h0)).1
  norm_num at this

/-- total angle of the type 2 cells around the bond `A C` -/
def arcOf (S : Finset V3) (A C : V3) : ℝ :=
  if A ∈ S ∧ C ∈ S ∧ A ≠ C ∧ dist A C < 2 * √2 then
    volume.real (joinCell S {A, C}) / (dist A C / 2 / 3 * (2 - (dist A C / 2) ^ 2)) else 0

variable {S : Finset V3} (hS : Separated (S : Set V3))
include hS

lemma two_le {A C : V3} (hA : A ∈ S) (hC : C ∈ S) (h : A ≠ C) : 2 ≤ dist A C := hS hA hC h

omit hS in
lemma coef_pos {A C : V3} (h : 2 ≤ dist A C) (h' : dist A C < 2 * √2) :
    0 < dist A C / 2 / 3 * (2 - (dist A C / 2) ^ 2) := by
  have : (dist A C / 2) ^ 2 < 2 := by
    nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have : 0 < 2 - (dist A C / 2) ^ 2 := by linarith
  positivity

lemma bond_spec {A C : V3} (hA : A ∈ S) (hC : C ∈ S) (h : A ≠ C) :
    volume.real (tile S {A, C}) =
      dist A C / 2 * (2 - (dist A C / 2) ^ 2) / 3 * arcOf S A C ∧ 0 ≤ arcOf S A C ∧
    (∀ᶠ ε in small, volume.real (tile S {A, C} ∩ Metric.ball A ε) =
      (1 - dist A C / 2 / √2) * arcOf S A C * (ε ^ 3 / 3)) ∧
    (dist A C < 2 * √2 → ∀ᶠ ε in small,
      volume.real (tile S {A, C} ∩ Metric.ball (midpoint ℝ A C) ε) =
        arcOf S A C * (2 / 3 * ε ^ 3)) := by
  have h2 := two_le hS hA hC h
  rw [tile_small S (by rw [Finset.card_pair h]; norm_num)]
  by_cases hd : dist A C < 2 * √2
  · obtain ⟨γ, g0, gv, e, he, H⟩ := bondCell cylPreserving cylWedge S A C hA hC h2 hd
    have hp := coef_pos h2 hd
    have gv' : volume.real (joinCell S {A, C}) =
        dist A C / 2 / 3 * (2 - (dist A C / 2) ^ 2) * γ := by
      rw [measureReal_def, gv, ENNReal.toReal_ofReal (by positivity)]
    have hγ : arcOf S A C = γ := by
      rw [arcOf, ite_eq_left ⟨hA, hC, h, hd⟩, gv', mul_div_cancel_left₀ _ hp.ne']
    have h1 : 0 ≤ 1 - dist A C / 2 / √2 := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    rw [hγ]
    refine ⟨by rw [gv']; ring, g0, small_of he fun ε h0 h1' => ?_, fun _ =>
      small_of he fun ε h0 h1' => ?_⟩
    · rw [measureReal_def, (H ε h0 h1').1, ENNReal.toReal_ofReal (by positivity)]; ring
    · rw [measureReal_def, (H ε h0 h1').2.2, ENNReal.toReal_ofReal (by positivity)]
  · have h0 : arcOf S A C = 0 := ite_eq_right fun h' => hd h'.2.2.2
    rw [join_two_empty S h (not_lt.1 hd), h0]
    exact ⟨by simp, le_rfl, by simp, fun h' => absurd h' hd⟩

lemma arcOf_nonneg (A C : V3) : 0 ≤ arcOf S A C := by
  by_cases h : A ∈ S ∧ C ∈ S ∧ A ≠ C ∧ dist A C < 2 * √2
  · exact (bond_spec hS h.1 h.2.1 h.2.2.1).2.1
  · rw [arcOf, ite_eq_right h]

omit hS in
lemma arcOf_symm (A C : V3) : arcOf S A C = arcOf S C A := by
  unfold arcOf
  rw [dist_comm C A, Finset.pair_comm C A]
  congr 1
  exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2⟩,
    fun h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2⟩⟩

/-! ### Tetrahedra, in real numbers -/

omit hS in
lemma tet_vol {A B C D : V3} (h : AffineIndependent ℝ ![A, B, C, D]) :
    volume.real (openTet A B C D) = at4 tetW A B C D / 6 := by
  rw [measureReal_def, tetVolume A B C D h, ENNReal.toReal_ofReal]
  unfold at4 tetW
  positivity

omit hS in
lemma tet_edge {A B C D : V3} (h : AffineIndependent ℝ ![A, B, C, D]) : ∀ᶠ ε in small,
    volume.real (openTet A B C D ∩ Metric.ball (midpoint ℝ A C) ε) =
      at4 dih A B C D * (2 / 3 * ε ^ 3) := by
  obtain ⟨e, he, H⟩ := tetEdge cylPreserving cylWedge A B C D h
  refine small_of he fun ε h0 h1 => ?_
  rw [measureReal_def, H ε h0 h1, ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.arccos_nonneg _) (by positivity)

omit hS in
lemma tet_solid {A B C D : V3} (h : AffineIndependent ℝ ![A, B, C, D]) : ∀ᶠ ε in small,
    volume.real (openTet A B C D ∩ Metric.ball A ε) = at4 solidA A B C D * (ε ^ 3 / 3) := by
  obtain ⟨e, he, H⟩ := tetSolid_real cylPreserving cylWedge A B C D h
  exact small_of he H

omit hS in
/-- the open tetrahedron is convex, hence null measurable -/
lemma openTet_meas {A B C D : V3} : NullMeasurableSet (openTet A B C D) := by
  refine Convex.nullMeasurableSet (μ := volume) ?_
  rintro _ ⟨a, b, c, d, ha, hb, hc, hd, h, rfl⟩ _ ⟨a', b', c', d', ha', hb', hc', hd', h', rfl⟩
    s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs
  · obtain rfl : t = 1 := by linarith
    exact ⟨a', b', c', d', ha', hb', hc', hd', h', by simp⟩
  · refine ⟨s * a + t * a', s * b + t * b', s * c + t * c', s * d + t * d', by positivity,
      by positivity, by positivity, by positivity, ?_, by module⟩
    linear_combination s * h + t * h' + hst

/-! ### Type 3 -/

/-- number of type 3 cells over `A B C` -/
def freeOf (S : Finset V3) (A B C : V3) : ℕ :=
  if A ∈ S ∧ B ∈ S ∧ C ∈ S ∧ TriCell A B C then (apexSet S A B C).ncard else 0

omit hS in
lemma tri_symm {A B C : V3} : TriCell A B C ↔
    2 ≤ dist A B ∧ 2 ≤ dist A C ∧ 2 ≤ dist B C ∧
    0 < 2 * (dist A B ^ 2 * dist A C ^ 2 + dist A C ^ 2 * dist B C ^ 2 + dist A B ^ 2 * dist B C ^ 2)
        - (dist A B ^ 4 + dist A C ^ 4 + dist B C ^ 4) ∧
    dist A B ^ 2 * dist A C ^ 2 * dist B C ^ 2 < 2 * (2 * (dist A B ^ 2 * dist A C ^ 2
      + dist A C ^ 2 * dist B C ^ 2 + dist A B ^ 2 * dist B C ^ 2)
        - (dist A B ^ 4 + dist A C ^ 4 + dist B C ^ 4)) := by
  unfold TriCell TriOK Corner
  generalize dist A C = x; generalize dist A B = p; generalize dist B C = q
  by_cases hx : 2 ≤ x
  swap
  · tauto
  have hx0 : 0 < x := by linarith
  have e : 4 * x ^ 2 * rad2 x p q =
      2 * (p ^ 2 * x ^ 2 + x ^ 2 * q ^ 2 + p ^ 2 * q ^ 2) - (p ^ 4 + x ^ 4 + q ^ 4) := by
    unfold rad2 axial; field_simp; ring
  have h4 : 0 < 4 * x ^ 2 := by positivity
  rw [← e]
  have a : 0 < 4 * x ^ 2 * rad2 x p q ↔ 0 < rad2 x p q := mul_pos_iff_of_pos_left h4
  have b : p ^ 2 * x ^ 2 * q ^ 2 < 2 * (4 * x ^ 2 * rad2 x p q) ↔ p ^ 2 * q ^ 2 < 8 * rad2 x p q := by
    rw [show p ^ 2 * x ^ 2 * q ^ 2 = x ^ 2 * (p ^ 2 * q ^ 2) by ring,
      show 2 * (4 * x ^ 2 * rad2 x p q) = x ^ 2 * (8 * rad2 x p q) by ring]
    exact mul_lt_mul_iff_right₀ (by positivity)
  rw [a, b]; tauto

omit hS in
lemma freeOf_swap₁ (A B C : V3) : freeOf S A B C = freeOf S B A C := by
  have e : apexSet S A B C = apexSet S B A C := by ext y; simp only [apexSet, Set.mem_ofPred_eq]; tauto
  have t : TriCell A B C ↔ TriCell B A C := by
    rw [tri_symm, tri_symm, dist_comm B A]
    constructor <;> rintro ⟨a, b, c, d, e⟩ <;> exact ⟨a, c, b, by linarith, by linarith⟩
  unfold freeOf; rw [e]
  congr 1
  exact propext (by rw [t]; tauto)

omit hS in
lemma freeOf_swap₂ (A B C : V3) : freeOf S A B C = freeOf S A C B := by
  have e : apexSet S A B C = apexSet S A C B := by ext y; simp only [apexSet, Set.mem_ofPred_eq]; tauto
  have t : TriCell A B C ↔ TriCell A C B := by
    rw [tri_symm, tri_symm, dist_comm C B]
    constructor <;> rintro ⟨a, b, c, d, e⟩ <;> exact ⟨b, a, c, by linarith, by linarith⟩
  unfold freeOf; rw [e]
  congr 1
  exact propext (by rw [t]; tauto)

omit hS in
lemma freeOf_tri {A B C : V3} (h : freeOf S A B C ≠ 0) : A ∈ S ∧ B ∈ S ∧ C ∈ S ∧ TriCell A B C := by
  by_contra h'; exact h (ite_eq_right h')

omit hS in
/-- a type 3 cell as a tetrahedron -/
lemma at4_apex (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {A B C y : V3} (hy : y ∈ apexSet S A B C) :
    at4 F A B C y = F (dist A C) (dist A B) (dist B C) √2 √2 √2 := by
  unfold at4
  rw [dist_comm A y, dist_comm B y, dist_comm C y, hy.1, hy.2.1, hy.2.2.1]

lemma tri_sum {A B C : V3} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (h1 : A ≠ B) (h2 : B ≠ C)
    (h3 : A ≠ C) (M : ℝ → Set V3) (hM : ∀ ε, MeasurableSet (M ε)) (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ) (l : Filter ℝ)
    (H : ∀ y, AffineIndependent ℝ ![A, B, C, y] → ∀ᶠ ε in l,
      volume.real (openTet A B C y ∩ M ε) = at4 F A B C y * u ε) :
    ∀ᶠ ε in l, volume.real (tile S {A, B, C} ∩ M ε) =
      freeOf S A B C * F (dist A C) (dist A B) (dist B C) √2 √2 √2 * u ε := by
  rw [tile_small S (by rw [Finset.card_eq_three.2 ⟨A, B, C, h1, h3, h2, rfl⟩]; norm_num)]
  obtain ⟨T0, T1⟩ := tripleCell S hS A hA B hB C hC h1 h2 h3
  by_cases ht : TriCell A B C
  swap
  · rw [T0 ht, freeOf, ite_eq_right fun h => ht h.2.2.2]; simp
  obtain ⟨fin, eq, ind, dis⟩ := T1 ht
  have hf : freeOf S A B C = fin.toFinset.card := by
    rw [freeOf, ite_eq_left ⟨hA, hB, hC, ht⟩, Set.ncard_eq_toFinset_card _ fin]
  have ev : ∀ᶠ ε in l, ∀ y ∈ fin.toFinset,
      volume.real (openTet A B C y ∩ M ε) = at4 F A B C y * u ε :=
    (Filter.eventually_all_finset _).2 fun y hy => H y (ind y (fin.mem_toFinset.1 hy))
  filter_upwards [ev] with ε hε
  have e2 : joinCell S {A, B, C} ∩ M ε = ⋃ y ∈ fin.toFinset, openTet A B C y ∩ M ε := by
    rw [eq, Set.iUnion₂_inter]; simp
  have hv : ∀ y ∈ fin.toFinset, volume (openTet A B C y) ≠ ⊤ := fun y hy => by
    rw [tetVolume _ _ _ _ (ind y (fin.mem_toFinset.1 hy))]; exact ENNReal.ofReal_ne_top
  rw [e2, measureReal_biUnion_finset₀ _ _ _]
  · rw [Finset.sum_congr rfl hε, hf, ← Finset.sum_mul, Finset.sum_congr rfl
      (fun y hy => at4_apex F (fin.mem_toFinset.1 hy)), Finset.sum_const, nsmul_eq_mul]
  · intro y hy y' hy' hne
    exact ((dis (fin.mem_toFinset.1 hy) (fin.mem_toFinset.1 hy') hne).mono
      Set.inter_subset_left Set.inter_subset_left).aedisjoint
  · intro y hy
    exact openTet_meas.inter (hM ε).nullMeasurableSet
  · intro y hy
    exact ((measure_mono Set.inter_subset_left).trans_lt (hv y hy).lt_top).ne

/-! ### Type 4 -/

omit hS in
lemma cell4_ne {A B C D : V3} (h : IsCell4 A B C D) :
    A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := by
  obtain ⟨-, ⟨a, b, c, d, e, f⟩, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at * <;> linarith

lemma tile_quad {A B C D : V3} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S)
    (h1 : A ≠ B) (h2 : A ≠ C) (h3 : A ≠ D) (h4 : B ≠ C) (h5 : B ≠ D) (h6 : C ≠ D) :
    tile S {A, B, C, D} = if IsCell4 A B C D then openTet A B C D else ∅ := by
  have hc : ({A, B, C, D} : Finset V3).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
      Finset.card_eq_three.2 ⟨B, C, D, h4, h5, h6, rfl⟩]
  rw [tile_four S hc]
  let e : Fin 4 → ({A, B, C, D} : Finset V3) :=
    ![⟨A, by simp⟩, ⟨B, by simp⟩, ⟨C, by simp⟩, ⟨D, by simp⟩]
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [e]
    · rintro ⟨w, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hiff : Small4 {A, B, C, D} ↔ IsCell4 A B C D := by
    have ha : AffineIndependent ℝ (fun w : ({A, B, C, D} : Finset V3) => (w : V3)) ↔
        AffineIndependent ℝ ![A, B, C, D] := by
      rw [← affineIndependent_equiv (Equiv.ofBijective e he)]
      have : (fun w : ({A, B, C, D} : Finset V3) => (w : V3)) ∘ (Equiv.ofBijective e he) =
          ![A, B, C, D] := by funext i; fin_cases i <;> rfl
      rw [this]
    constructor
    · rintro ⟨-, h, o, c, hc, ho⟩
      exact ⟨ha.1 h, ⟨two_le hS hA hB h1, two_le hS hA hC h2, two_le hS hA hD h3,
        two_le hS hB hC h4, two_le hS hB hD h5, two_le hS hC hD h6⟩, o, c, hc,
        ho A (by simp), ho B (by simp), ho C (by simp), ho D (by simp)⟩
    · rintro ⟨h, -, o, c, hc', a, b, c', d⟩
      refine ⟨hc, ha.2 h, o, c, hc', ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro w (rfl | rfl | rfl | rfl) <;> assumption
  have hs : ∀ {M : Type} [AddCommMonoid M] (f : V3 → M),
      ∑ w ∈ ({A, B, C, D} : Finset V3), f w = f A + f B + f C + f D := by
    intro M _ f
    rw [Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
      Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
    simp only [add_assoc]
  split_ifs with h
  · ext z
    constructor
    · rintro ⟨-, c, hc, h1, rfl⟩
      rw [hs] at h1 ⊢
      exact ⟨c A, c B, c C, c D, hc A (by simp), hc B (by simp), hc C (by simp), hc D (by simp),
        h1, rfl⟩
    · rintro ⟨a, b, c, d, ha, hb, hc', hd, hsum, rfl⟩
      refine ⟨hiff.2 h, fun w => if w = A then a else if w = B then b else if w = C then c else d,
        ?_, ?_, ?_⟩
      · intro w _; dsimp only; split_ifs <;> assumption
      · rw [hs]; simp [h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, hsum]
      · rw [hs]; simp [h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]
  · ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h', -⟩; exact h (hiff.1 h')

lemma quad_sum {A B C D : V3} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S)
    (h1 : A ≠ B) (h2 : A ≠ C) (h3 : A ≠ D) (h4 : B ≠ C) (h5 : B ≠ D) (h6 : C ≠ D)
    (M : ℝ → Set V3) (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (l : Filter ℝ)
    (H : AffineIndependent ℝ ![A, B, C, D] → ∀ᶠ ε in l,
      volume.real (openTet A B C D ∩ M ε) = at4 F A B C D * u ε) :
    ∀ᶠ ε in l, volume.real (tile S {A, B, C, D} ∩ M ε) =
      (if IsCell4 A B C D then at4 F A B C D else 0) * u ε := by
  rw [tile_quad hS hA hB hC hD h1 h2 h3 h4 h5 h6]
  split_ifs with h
  · exact H h.indep
  · simp

end
end KeplerHand.Vol
