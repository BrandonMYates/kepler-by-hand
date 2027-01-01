module

public import KeplerHand.VolCells.Shape
public import KeplerHand.VolCells.Count
public import KeplerHand.VolCells.ArcComb
public import KeplerHand.VolCells.ArcGeo

/-! Chapter 23, Section 1: assembly. The cells fill the union (`vol`), their solid angles at a site
add to `4π` (`solid`) and their angles at a bond add to `2π` (`turn`). As in the paper the last two
come from a small ball around the site, resp. around the midpoint of the bond, which meets only the
cells having the site as a corner, resp. the bond as an edge. The result `cellsExist'` needs no
general position; `cellsExist` is the contract. -/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

variable {S : Finset V3} (hS : Separated (S : Set V3))
include hS

/-- A set inside the union is the disjoint sum of its parts in the cells. -/
lemma parts {M : Set V3} (hM : MeasurableSet M) (hsub : M ⊆ ballU S) (hfin : volume M ≠ ⊤) :
    volume.real M = ∑ T ∈ S.powerset, volume.real (tile S T ∩ M) := by
  have hmeas : ∀ T ∈ S.powerset, MeasurableSet (tile S T ∩ M) := fun T _ =>
    ((meas_join S T).union (meas_simp T)).inter hM
  have h0 : tile S ∅ ∩ M = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hzM
    rw [tile_small S (by simp)] at hz
    obtain ⟨y, hy, -, c, -, -, rfl⟩ := hz
    have := hsub hzM
    simp only [Finset.sum_empty, add_zero, ballU, Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨v, hv, h⟩ := this
    exact absurd h (not_lt.2 (hy.1 v hv))
  have hdis : (S.powerset : Set (Finset V3)).PairwiseDisjoint fun T => tile S T ∩ M := by
    intro T hT T' hT' hne
    have hT := Finset.mem_powerset.1 hT
    have hT' := Finset.mem_powerset.1 hT'
    rcases T.eq_empty_or_nonempty with rfl | h
    · simp only [Function.onFun, h0]; exact Set.empty_disjoint _
    rcases T'.eq_empty_or_nonempty with rfl | h'
    · simp only [Function.onFun, h0]; exact Set.disjoint_empty _
    exact (tileDisjoint S hS T hT T' hT' h h' hne).mono Set.inter_subset_left Set.inter_subset_left
  have hle : ∀ T ∈ S.powerset, volume (tile S T ∩ M) ≠ ⊤ := fun T _ =>
    ((measure_mono Set.inter_subset_right).trans_lt hfin.lt_top).ne
  rw [← measureReal_biUnion_finset hdis hmeas hle, measureReal_def, measureReal_def]
  congr 1
  refine le_antisymm ?_ (measure_mono (Set.iUnion₂_subset fun T _ => Set.inter_subset_right))
  obtain ⟨N, hN, hcov⟩ := tileCover S hS
  calc volume M ≤ volume (N ∪ ⋃ T ∈ S.powerset, tile S T ∩ M) := by
        refine measure_mono fun z hz => ?_
        rcases hcov (hsub hz) with h | h
        · exact Or.inl h
        · right
          simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop] at h ⊢
          obtain ⟨T, ⟨h1, -⟩, h2⟩ := h
          exact ⟨T, h1, h2, hz⟩
    _ ≤ volume N + _ := measure_union_le _ _
    _ = _ := by rw [hN, zero_add]

omit hS in
lemma arcOf_self (A : V3) : arcOf S A A = 0 := ite_eq_right fun h => h.2.2.1 rfl

omit hS in
lemma tri_ne {A B C : V3} (h : TriCell A B C) : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  obtain ⟨a, b, c, -⟩ := tri_symm.1 h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at * <;> linarith

omit hS in
lemma freeOf_zero {A B C : V3} (h : A = B ∨ A = C ∨ B = C) : freeOf S A B C = 0 := by
  by_contra h'
  obtain ⟨a, b, c⟩ := tri_ne (freeOf_tri h').2.2.2
  tauto

omit hS in
lemma cell4_zero {A B C D : V3} (x : ℝ) (h : A = B ∨ A = C ∨ A = D ∨ B = C ∨ B = D ∨ C = D) :
    (if IsCell4 A B C D then x else 0) = 0 := by
  refine ite_eq_right fun h' => ?_
  obtain ⟨a, b, c, d, e, f⟩ := cell4_ne h'
  tauto

omit hS in
lemma sum_five (f : ℕ → ℝ) : ∑ k ∈ Finset.range 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Finset.sum_range_succ]

/-- The volume of the union, cell by cell. -/
theorem cells_vol : (volume (⋃ v ∈ S, Metric.ball v √2)).toReal =
    tetSum S (at4 fun x p q a b z => tetW x p q a b z / 6) / 24
    + (∑ A ∈ S, ∑ B ∈ S, ∑ C ∈ S, freeOf S A B C * at3 pyrVol A B C) / 6
    + (∑ v ∈ S, ∑ w ∈ S, dist v w / 2 * (2 - (dist v w / 2) ^ 2) / 3 * arcOf S v w) / 2
    + ∑ v ∈ S, 2 * √2 / 3 * sphOf S v := by
  have hm : MeasurableSet (ballU S) :=
    Finset.measurableSet_biUnion _ fun _ _ => Metric.isOpen_ball.measurableSet
  have hf : volume (ballU S) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun _ _ => measure_ball_lt_top)).ne
  have e := parts hS hm subset_rfl hf
  have e0 : volume.real (tile S ∅ ∩ ballU S) = 0 := by
    have : tile S ∅ ∩ ballU S = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hzM
      rw [tile_small S (by simp)] at hz
      obtain ⟨y, hy, -, c, -, -, rfl⟩ := hz
      simp only [Finset.sum_empty, add_zero, ballU, Set.mem_iUnion, Metric.mem_ball] at hzM
      obtain ⟨v, hv, h⟩ := hzM
      exact absurd h (not_lt.2 (hy.1 v hv))
    rw [this]; simp
  have hin : ∀ T ⊆ S, T.Nonempty → volume.real (tile S T ∩ ballU S) = volume.real (tile S T) :=
    fun T hT h => by rw [Set.inter_eq_left.2 (tileSub S hS T hT h)]
  rw [sum_powerset_lt S 5 _ (fun T _ h => by rw [tile_big S h]; simp), sum_five,
    Finset.powersetCard_zero, Finset.sum_singleton, e0, zero_add] at e
  have s1 := tup1 S (fun T => volume.real (tile S T ∩ ballU S)) (fun v => 2 * √2 / 3 * sphOf S v)
    fun A hA => by rw [← vol_one, hin _ (by simpa using hA) (by simp)]
  have s2 := tup2 S (fun T => volume.real (tile S T ∩ ballU S))
    (fun v w => dist v w / 2 * (2 - (dist v w / 2) ^ 2) / 3 * arcOf S v w)
    (fun A hA B hB hAB => by
      rw [hin _ (by simp [Finset.insert_subset_iff, hA, hB]) (by simp), (bond_spec hS hA hB hAB).1])
    (fun A => by simp)
  have s3 := tup3 S (fun T => volume.real (tile S T ∩ ballU S))
    (fun A B C => freeOf S A B C * at3 pyrVol A B C)
    (fun A hA B hB C hC h1 h2 h3 => by
      have := (tri_sum hS hA hB hC h1 h3 h2 (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
        (fun x p q a b z => tetW x p q a b z / 6) (fun _ => 1) small (fun y hy => by
          simp only [Set.inter_univ, mul_one, tet_vol hy]; exact Eventually.of_forall fun _ => rfl)).exists
      obtain ⟨_, h⟩ := this
      rw [Set.inter_univ, mul_one] at h
      rw [hin _ (by simp [Finset.insert_subset_iff, hA, hB, hC]) (by simp), h]; rfl)
    (fun A B => by simp [freeOf_zero]) (fun A B => by simp [freeOf_zero])
    (fun A B => by simp [freeOf_zero])
  have s4 := tup4 S (fun T => volume.real (tile S T ∩ ballU S))
    (fun A B C D => if IsCell4 A B C D then
      at4 (fun x p q a b z => tetW x p q a b z / 6) A B C D else 0)
    (fun A hA B hB C hC D hD h1 h2 h3 h4 h5 h6 => by
      have := (quad_sum hS hA hB hC hD h1 h2 h3 h4 h5 h6 (fun _ => Set.univ)
        (fun x p q a b z => tetW x p q a b z / 6) (fun _ => 1) small (fun hy => by
          simp only [Set.inter_univ, mul_one, tet_vol hy]; exact Eventually.of_forall fun _ => rfl)).exists
      obtain ⟨_, h⟩ := this
      rw [Set.inter_univ, mul_one] at h
      rw [hin _ (by simp [Finset.insert_subset_iff, hA, hB, hC, hD]) (by simp), h])
    (fun _ _ _ => cell4_zero _ (by simp)) (fun _ _ _ => cell4_zero _ (by simp))
    (fun _ _ _ => cell4_zero _ (by simp)) (fun _ _ _ => cell4_zero _ (by simp))
    (fun _ _ _ => cell4_zero _ (by simp)) (fun _ _ _ => cell4_zero _ (by simp))
  rw [tetSum, s4, s3, s2, s1]
  change volume.real (ballU S) = _
  rw [e]; ring

omit hS in
lemma ball_real (A : V3) {ε : ℝ} (h : 0 < ε) :
    volume.real (Metric.ball A ε) = 4 * π * (ε ^ 3 / 3) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow h.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The solid angles at a site add to `4π`. -/
theorem cells_solid {A : V3} (hA : A ∈ S) :
    (∑ B ∈ S, ∑ C ∈ S, ∑ D ∈ S, if IsCell4 A B C D then at4 solidA A B C D else 0) / 6
    + (∑ B ∈ S, ∑ C ∈ S, freeOf S A B C * at3 pyrSolid A B C) / 2
    + ∑ w ∈ S, (1 - dist A w / 2 / √2) * arcOf S A w
    + sphOf S A = 4 * π := by
  set R := S.erase A with hR
  have hRS : ∀ {B}, B ∈ R → B ∈ S := fun h => Finset.mem_of_mem_erase h
  have hRA : ∀ {B}, B ∈ R → A ≠ B := fun h => (Finset.ne_of_mem_erase h).symm
  have far : ∀ᶠ ε in small, ∀ T ∈ S.powerset, A ∉ T →
      volume.real (tile S T ∩ Metric.ball A ε) = 0 ∨ T = ∅ := by
    refine (Filter.eventually_all_finset _).2 fun T hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun _ _ => Or.inr rfl
    by_cases h : A ∈ T
    · exact Eventually.of_forall fun _ h' => absurd h h'
    obtain ⟨e, he, hd⟩ := tileFarSite S hS T (Finset.mem_powerset.1 hT) hne A hA h
    refine small_of he fun ε _ h1 _ => Or.inl ?_
    rw [Set.inter_comm, (hd.mono_left (Metric.ball_subset_ball h1.le)).inter_eq]; simp
  have ev2 : ∀ᶠ ε in small, ∀ B ∈ R, volume.real (tile S {A, B} ∩ Metric.ball A ε) =
      (1 - dist A B / 2 / √2) * arcOf S A B * (ε ^ 3 / 3) :=
    (Filter.eventually_all_finset _).2 fun B hB => (bond_spec hS hA (hRS hB) (hRA hB)).2.2.1
  have ev3 : ∀ᶠ ε in small, ∀ B ∈ R, ∀ C ∈ R, B ≠ C →
      volume.real (tile S {A, B, C} ∩ Metric.ball A ε) =
        freeOf S A B C * at3 pyrSolid A B C * (ε ^ 3 / 3) := by
    refine (Filter.eventually_all_finset _).2 fun B hB => (Filter.eventually_all_finset _).2
      fun C hC => ?_
    by_cases h : B = C
    · exact Eventually.of_forall fun _ h' => absurd h h'
    filter_upwards [tri_sum hS hA (hRS hB) (hRS hC) (hRA hB) h (hRA hC) (Metric.ball A)
      (fun _ => Metric.isOpen_ball.measurableSet) solidA (fun ε => ε ^ 3 / 3) small
      (fun y hy => tet_solid hy)] with ε h _ using h
  have ev4 : ∀ᶠ ε in small, ∀ B ∈ R, ∀ C ∈ R, ∀ D ∈ R, B ≠ C → B ≠ D → C ≠ D →
      volume.real (tile S {A, B, C, D} ∩ Metric.ball A ε) =
        (if IsCell4 A B C D then at4 solidA A B C D else 0) * (ε ^ 3 / 3) := by
    refine (Filter.eventually_all_finset _).2 fun B hB => (Filter.eventually_all_finset _).2
      fun C hC => (Filter.eventually_all_finset _).2 fun D hD => ?_
    by_cases h : B ≠ C ∧ B ≠ D ∧ C ≠ D
    · filter_upwards [quad_sum hS hA (hRS hB) (hRS hC) (hRS hD) (hRA hB) (hRA hC) (hRA hD) h.1
        h.2.1 h.2.2 (Metric.ball A) solidA (fun ε => ε ^ 3 / 3) small
        (fun hy => tet_solid hy)] with ε h _ _ _ using h
    · exact Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ h
  obtain ⟨ε, far, e1, e2, e3, e4, h0, h2⟩ := (far.and ((ball_one S A).and (ev2.and (ev3.and
    (ev4.and (small_of (e := √2) (by positivity) fun ε a b => And.intro a b)))))).exists
  have hsub : Metric.ball A ε ⊆ ballU S := fun z hz =>
    Set.mem_iUnion₂.2 ⟨A, hA, Metric.ball_subset_ball h2.le hz⟩
  have e := parts hS Metric.isOpen_ball.measurableSet hsub measure_ball_lt_top.ne
  have z0 : volume.real (tile S ∅ ∩ Metric.ball A ε) = 0 := by
    have : tile S ∅ ∩ Metric.ball A ε = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hzM
      rw [tile_small S (by simp)] at hz
      obtain ⟨y, hy, -, c, -, -, rfl⟩ := hz
      simp only [Finset.sum_empty, add_zero, Metric.mem_ball] at hzM
      exact absurd (hzM.trans h2) (not_lt.2 (hy.1 A hA))
    rw [this]; simp
  rw [ball_real A h0, sum_powerset_erase hA _ (fun T hT h => by
      rcases far T (Finset.mem_powerset.2 hT) h with h | rfl
      exacts [h, z0]), ← hR,
    sum_powerset_lt R 4 _ (fun T hT h => by
      have : A ∉ T := fun h' => Finset.notMem_erase A S (hT h')
      rw [tile_big S (by rw [Finset.card_insert_of_notMem this]; omega)]; simp)] at e
  rw [show Finset.range 4 = {0, 1, 2, 3} by decide] at e
  simp only [Finset.sum_insert (show (0:ℕ) ∉ ({1, 2, 3} : Finset ℕ) by decide),
    Finset.sum_insert (show (1:ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
    Finset.sum_insert (show (2:ℕ) ∉ ({3} : Finset ℕ) by decide), Finset.sum_singleton,
    Finset.powersetCard_zero, insert_empty_eq] at e
  rw [e1] at e
  let f : Finset V3 → ℝ := fun T => volume.real (tile S (insert A T) ∩ Metric.ball A ε)
  have s1 := tup1 R f (fun B => (1 - dist A B / 2 / √2) * arcOf S A B * (ε ^ 3 / 3))
    fun B hB => (e2 B hB).symm
  have s2 := tup2 R f (fun B C => freeOf S A B C * at3 pyrSolid A B C * (ε ^ 3 / 3))
    (fun B hB C hC h => (e3 B hB C hC h).symm) (fun B => by simp [freeOf_zero])
  have s3 := tup3 R f
    (fun B C D => (if IsCell4 A B C D then at4 solidA A B C D else 0) * (ε ^ 3 / 3))
    (fun B hB C hC D hD h1 h2 h3 => (e4 B hB C hC D hD h1 h2 h3).symm)
    (fun _ _ => by rw [cell4_zero _ (by simp), zero_mul])
    (fun _ _ => by rw [cell4_zero _ (by simp), zero_mul])
    (fun _ _ => by rw [cell4_zero _ (by simp), zero_mul])
  simp only [← Finset.sum_mul] at s1 s2 s3
  have t1 : ∑ w ∈ S, (1 - dist A w / 2 / √2) * arcOf S A w =
      ∑ w ∈ R, (1 - dist A w / 2 / √2) * arcOf S A w :=
    sum_erase_of S A _ (by rw [arcOf_self, mul_zero])
  have t2 : ∑ B ∈ S, ∑ C ∈ S, (freeOf S A B C : ℝ) * at3 pyrSolid A B C =
      ∑ B ∈ R, ∑ C ∈ R, (freeOf S A B C : ℝ) * at3 pyrSolid A B C := by
    rw [sum_erase_of S A _ (Finset.sum_eq_zero fun C _ => by simp [freeOf_zero])]
    exact Finset.sum_congr rfl fun B _ => sum_erase_of S A _ (by simp [freeOf_zero])
  have t3 : ∑ B ∈ S, ∑ C ∈ S, ∑ D ∈ S, (if IsCell4 A B C D then at4 solidA A B C D else 0) =
      ∑ B ∈ R, ∑ C ∈ R, ∑ D ∈ R, (if IsCell4 A B C D then at4 solidA A B C D else 0) := by
    rw [sum_erase_of S A _ (Finset.sum_eq_zero fun C _ => Finset.sum_eq_zero fun D _ =>
      cell4_zero _ (by simp))]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [sum_erase_of S A _ (Finset.sum_eq_zero fun D _ => cell4_zero _ (by simp))]
    exact Finset.sum_congr rfl fun C _ => sum_erase_of S A _ (cell4_zero _ (by simp))
  rw [t1, t2, t3]
  have hu : 0 < ε ^ 3 / 3 := by positivity
  refine mul_right_cancel₀ hu.ne' ?_
  simp only [f] at s1 s2 s3
  linarith

/-- The angles at a bond add to `2π`. -/
theorem cells_bond {A C : V3} (hA : A ∈ S) (hC : C ∈ S) (hAC : A ≠ C) (hd : dist A C < 2 * √2) :
    arcOf S A C + ∑ B ∈ S, freeOf S A B C * at3 pyrDih A B C
      + (∑ B ∈ S, ∑ D ∈ S, if IsCell4 A B C D then at4 dih A B C D else 0) / 2 = 2 * π := by
  set m := midpoint ℝ A C with hm
  set R := (S.erase A).erase C with hR
  have hRS : ∀ {B}, B ∈ R → B ∈ S := fun h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
  have hRC : ∀ {B}, B ∈ R → B ≠ C := fun h => Finset.ne_of_mem_erase h
  have hRA : ∀ {B}, B ∈ R → A ≠ B := fun h =>
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)).symm
  have hC' : C ∈ S.erase A := Finset.mem_erase.2 ⟨hAC.symm, hC⟩
  have far : ∀ᶠ ε in small, ∀ T ∈ S.powerset, ¬ (A ∈ T ∧ C ∈ T) →
      volume.real (tile S T ∩ Metric.ball m ε) = 0 ∨ T = ∅ := by
    refine (Filter.eventually_all_finset _).2 fun T hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun _ _ => Or.inr rfl
    by_cases h : A ∈ T ∧ C ∈ T
    · exact Eventually.of_forall fun _ h' => absurd h h'
    obtain ⟨e, he, hd⟩ := tileFarBond S hS T (Finset.mem_powerset.1 hT) hne A hA C hC hAC hd h
    refine small_of he fun ε _ h1 _ => Or.inl ?_
    rw [Set.inter_comm, (hd.mono_left (Metric.ball_subset_ball h1.le)).inter_eq]; simp
  have ev3 : ∀ᶠ ε in small, ∀ B ∈ R, volume.real (tile S {A, B, C} ∩ Metric.ball m ε) =
        freeOf S A B C * at3 pyrDih A B C * (2 / 3 * ε ^ 3) :=
    (Filter.eventually_all_finset _).2 fun B hB =>
      tri_sum hS hA (hRS hB) hC (hRA hB) (hRC hB) hAC (Metric.ball m)
        (fun _ => Metric.isOpen_ball.measurableSet) dih (fun ε => 2 / 3 * ε ^ 3) small
        (fun y hy => tet_edge hy)
  have ev4 : ∀ᶠ ε in small, ∀ B ∈ R, ∀ D ∈ R, B ≠ D →
      volume.real (tile S {A, B, C, D} ∩ Metric.ball m ε) =
        (if IsCell4 A B C D then at4 dih A B C D else 0) * (2 / 3 * ε ^ 3) := by
    refine (Filter.eventually_all_finset _).2 fun B hB => (Filter.eventually_all_finset _).2
      fun D hD => ?_
    by_cases h : B = D
    · exact Eventually.of_forall fun _ h' => absurd h h'
    filter_upwards [quad_sum hS hA (hRS hB) hC (hRS hD) (hRA hB) hAC (hRA hD) (hRC hB) h
        (hRC hD).symm (Metric.ball m) dih (fun ε => 2 / 3 * ε ^ 3) small
        (fun hy => tet_edge hy)] with ε h _ using h
  have hmA : dist m A < √2 := by
    rw [hm, dist_midpoint_left, Real.norm_of_nonneg (by norm_num)]; linarith
  obtain ⟨ε, far, e2, e3, e4, h0, h2⟩ := (far.and (((bond_spec hS hA hC hAC).2.2.2 hd).and (ev3.and
    (ev4.and (small_of (e := √2 - dist m A) (by linarith) fun ε a b => And.intro a b))))).exists
  have hb : Metric.ball m ε ⊆ Metric.ball A √2 := Metric.ball_subset_ball' (by linarith)
  have hsub : Metric.ball m ε ⊆ ballU S := fun z hz => Set.mem_iUnion₂.2 ⟨A, hA, hb hz⟩
  have e := parts hS Metric.isOpen_ball.measurableSet hsub measure_ball_lt_top.ne
  have z0 : volume.real (tile S ∅ ∩ Metric.ball m ε) = 0 := by
    have : tile S ∅ ∩ Metric.ball m ε = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hzM
      rw [tile_small S (by simp)] at hz
      obtain ⟨y, hy, -, c, -, -, rfl⟩ := hz
      simp only [Finset.sum_empty, add_zero] at hzM
      exact absurd (Metric.mem_ball.1 (hb hzM)) (not_lt.2 (hy.1 A hA))
    rw [this]; simp
  have hz : ∀ T ⊆ S, ¬ (A ∈ T ∧ C ∈ T) → volume.real (tile S T ∩ Metric.ball m ε) = 0 :=
    fun T hT h => by
      rcases far T (Finset.mem_powerset.2 hT) h with h | rfl
      exacts [h, z0]
  rw [ball_real m h0, sum_powerset_erase hA _ (fun T hT h => hz T hT fun h' => h h'.1),
    sum_powerset_erase hC' _ (fun T hT h => hz _ (Finset.insert_subset hA
      (hT.trans (Finset.erase_subset _ _))) fun h' => by
        rcases Finset.mem_insert.1 h'.2 with h'' | h''
        exacts [hAC h''.symm, h h'']), ← hR,
    sum_powerset_lt R 3 _ (fun T hT h => by
      have h1 : C ∉ T := fun h' => hRC (hT h') rfl
      have h2 : A ∉ insert C T := fun h' => by
        rcases Finset.mem_insert.1 h' with h'' | h''
        exacts [hAC h'', hRA (hT h'') rfl]
      rw [tile_big S (by
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]; omega)]
      simp)] at e
  rw [show Finset.range 3 = {0, 1, 2} by decide] at e
  simp only [Finset.sum_insert (show (0:ℕ) ∉ ({1, 2} : Finset ℕ) by decide),
    Finset.sum_insert (show (1:ℕ) ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton,
    Finset.powersetCard_zero, insert_empty_eq] at e
  rw [e2] at e
  let f : Finset V3 → ℝ := fun T => volume.real (tile S (insert A (insert C T)) ∩ Metric.ball m ε)
  have s1 := tup1 R f (fun B => freeOf S A B C * at3 pyrDih A B C * (2 / 3 * ε ^ 3))
    fun B hB => by
      dsimp only [f]; rw [Finset.pair_comm C B]; exact (e3 B hB).symm
  have s2 := tup2 R f
    (fun B D => (if IsCell4 A B C D then at4 dih A B C D else 0) * (2 / 3 * ε ^ 3))
    (fun B hB D hD h => by
      dsimp only [f]; rw [Finset.insert_comm C B]; exact (e4 B hB D hD h).symm)
    (fun _ => by rw [cell4_zero _ (by simp), zero_mul])
  simp only [← Finset.sum_mul] at s1 s2
  have t1 : ∑ B ∈ S, (freeOf S A B C : ℝ) * at3 pyrDih A B C =
      ∑ B ∈ R, (freeOf S A B C : ℝ) * at3 pyrDih A B C := by
    rw [sum_erase_of S A _ (by simp [freeOf_zero]),
      sum_erase_of (S.erase A) C _ (by simp [freeOf_zero])]
  have t2 : ∑ B ∈ S, ∑ D ∈ S, (if IsCell4 A B C D then at4 dih A B C D else 0) =
      ∑ B ∈ R, ∑ D ∈ R, (if IsCell4 A B C D then at4 dih A B C D else 0) := by
    rw [sum_erase_of S A _ (Finset.sum_eq_zero fun D _ => cell4_zero _ (by simp)),
      sum_erase_of (S.erase A) C _ (Finset.sum_eq_zero fun D _ => cell4_zero _ (by simp))]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [sum_erase_of S A _ (cell4_zero _ (by simp)),
      sum_erase_of (S.erase A) C _ (cell4_zero _ (by simp))]
  rw [t1, t2]
  have hu : 0 < 2 / 3 * ε ^ 3 := by positivity
  refine mul_right_cancel₀ hu.ne' ?_
  simp only [f] at s1 s2
  linarith

omit hS in
lemma mem_link {A B C : V3} : B ∈ link S A C ↔ B ∈ S ∧ TriCell A B C := by
  simp [link]

omit hS in
lemma finRotate_apply_ne (m : ℕ) (i : Fin (m + 2)) : finRotate (m + 2) i ≠ i := by
  have h : i ∈ (finRotate (m + 2)).supportFinset := by rw [supportFinset_finRotate]; exact Finset.mem_univ i
  exact Equiv.Perm.mem_supportFinset_iff.1 h

/-- One turn around a bond. -/
theorem cells_turn {A C : V3} (hA : A ∈ S) (hC : C ∈ S) (hAC : A ≠ C) (hd : dist A C < 2 * √2) :
    ∃ (T : Turn (dist A C)) (u : Fin T.n → V3),
      (∀ i, u i ∈ S ∧ u i ≠ A ∧ u i ≠ C) ∧ Function.Injective u ∧
      (∀ i, T.a i = dist A (u i) ∧ T.b i = dist C (u i) ∧
        T.z i = dist (u i) (u (finRotate T.n i))) ∧
      (T.n = 0 → arcOf S A C = 2 * π) ∧
      (T.n ≠ 0 → arcOf S A C = ∑ i, if T.full i then 0 else T.arc i) ∧
      (∀ F : V3 → V3 → ℝ, (∀ B D, F B D = F D B) →
        (∑ B ∈ S, ∑ D ∈ S, if IsCell4 A B C D then F B D else 0) =
          2 * ∑ i, if T.full i then F (u i) (u (finRotate T.n i)) else 0) ∧
      (∀ F : V3 → ℝ, (∑ B ∈ S, freeOf S A B C * F B) =
          ∑ i, if T.full i then 0 else F (u i) + F (u (finRotate T.n i))) := by
  obtain ⟨ar, ψ, sys, hψ, hpair, hcell⟩ := arcGeo S hS A hA C hC hAC hd
  have tot := cells_bond hS hA hC hAC hd
  -- the sums over `S` are sums over the link
  have hsub : link S A C ⊆ S := Finset.filter_subset _ _
  have r1 : ∀ F : V3 → ℝ, (∑ B ∈ S, (freeOf S A B C : ℝ) * F B) =
      ∑ B ∈ link S A C, (endCnt (link S A C) ar ψ B : ℝ) * F B := by
    intro F
    rw [← Finset.sum_subset hsub (fun B hB h => ?_)]
    · refine Finset.sum_congr rfl fun B hB => ?_
      rw [← (hψ B hB).2, freeOf,
        ite_eq_left ⟨hA, (mem_link.1 hB).1, hC, (mem_link.1 hB).2⟩]
    · rw [freeOf, ite_eq_right fun h' => h (mem_link.2 ⟨h'.2.1, h'.2.2.2⟩)]; simp
  have r2 : ∀ F : V3 → V3 → ℝ, (∑ B ∈ S, ∑ D ∈ S, if IsCell4 A B C D then F B D else 0) =
      ∑ B ∈ link S A C, ∑ D ∈ link S A C,
        if B ≠ D ∧ adist (ar B) (ar D) < ψ B + ψ D then F B D else 0 := by
    intro F
    rw [← Finset.sum_subset hsub (fun B hB h => ?_)]
    · refine Finset.sum_congr rfl fun B hB => ?_
      rw [← Finset.sum_subset hsub (fun D hD h => ?_)]
      · refine Finset.sum_congr rfl fun D hD => ?_
        exact if_congr (hpair B hB D hD).2.2 rfl rfl
      · exact ite_eq_right fun h' => h (hcell B (hsub hB) D hD h').2
    · exact Finset.sum_eq_zero fun D hD => ite_eq_right fun h' => h (hcell B hB D hD h').1
  rcases (link S A C).eq_empty_or_nonempty with hL | hL
  · refine ⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
      fun h => by omega, fun i => i.elim0, fun h => absurd rfl h, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, Fin.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun _ => ?_, fun h => absurd rfl h, fun F _ => ?_,
      fun F => ?_⟩
    · rw [r1, r2, hL] at tot; simpa using tot
    · rw [r2, hL]; simp
    · rw [r1, hL]; simp
  obtain ⟨n, u, φ, full, hn, inj, hu, φpos, φsum, φcos, hfull, hgap, hF2, hF1⟩ :=
    arcComb _ ar ψ sys hL
  have ul : ∀ i, u i ∈ link S A C := fun i => (hu _).2 ⟨i, rfl⟩
  have hdih : ∀ i, full i = true → at4 dih A (u i) C (u (finRotate n i)) = φ i := fun i h => by
    rw [(hpair _ (ul i) _ (ul _)).1, (hfull i h).2.1]
  let T : Turn (dist A C) :=
    { n := n
      a := fun i => dist A (u i)
      b := fun i => dist C (u i)
      z := fun i => dist (u i) (u (finRotate n i))
      θ := φ
      full := full
      arc := fun i => φ i - ψ (u i) - ψ (u (finRotate n i))
      tri := fun i => by rw [dist_comm C]; exact (mem_link.1 (ul i)).2
      z_ge := fun h2 i => by
        refine two_le hS (hsub (ul i)) (hsub (ul _)) fun h => ?_
        have h := inj h
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have h' := finRotate_apply_ne m i
        exact h' h.symm
      pos := φpos
      sum := fun _ => φsum
      cos_eq := fun i => by
        rw [φcos, ← Real.cos_neg, neg_sub, (hpair _ (ul i) _ (ul _)).2.1, dist_comm C (u i)]
      tet := fun i h => by
        have hc := (hpair _ (ul i) _ (ul (finRotate n i))).2.2.2
          ⟨(hfull i h).1, (hfull i h).2.1 ▸ (hfull i h).2.2⟩
        refine ⟨⟨A, u i, C, u (finRotate n i), hc, rfl, rfl, dist_comm _ _, rfl, rfl, rfl⟩, ?_⟩
        rw [← hdih i h, at4, dist_comm C (u i)]
      arc_nonneg := fun i h => by have := hgap i h; linarith
      gap := fun i h => by
        rw [dist_comm C (u i), dist_comm C (u (finRotate n i))]
        have h1 := (hψ _ (ul i)).1
        have h2 := (hψ _ (ul (finRotate n i))).1
        simp only [at3] at h1 h2
        rw [← h1, ← h2]; ring }
  refine ⟨T, u, fun i => ?_, inj, fun i => ⟨rfl, rfl, rfl⟩, fun h => absurd h hn, fun _ => ?_,
    fun F hF => ?_, fun F => ?_⟩
  · have := tri_ne (mem_link.1 (ul i)).2
    exact ⟨hsub (ul i), this.1.symm, this.2.2⟩
  · change arcOf S A C = ∑ i, if full i then 0 else φ i - ψ (u i) - ψ (u (finRotate n i))
    have a1 := (r1 (at3 pyrDih A · C)).trans (hF1 (at3 pyrDih A · C))
    have a2 := (r2 fun B D => at4 dih A B C D).trans
      ((Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun D hD => by
        rw [(hpair B hB D hD).1]).trans (hF2 (fun B D => adist (ar B) (ar D)) fun B D => by
          unfold adist
          rw [← neg_sub (ar D) (ar B), Real.Angle.coe_neg, Real.Angle.abs_toReal_neg]))
    rw [a1, a2] at tot
    have key : ∑ i, φ i = ∑ i, ((if full i then 0 else φ i - ψ (u i) - ψ (u (finRotate n i)))
        + (if full i then 0 else at3 pyrDih A (u i) C + at3 pyrDih A (u (finRotate n i)) C)
        + (if full i then adist (ar (u i)) (ar (u (finRotate n i))) else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : full i = true
      · simp only [h, ite_true]; rw [← (hfull i h).2.1]; ring
      · simp only [h]; rw [← (hψ _ (ul i)).1, ← (hψ _ (ul _)).1]; simp
    rw [φsum, Finset.sum_add_distrib, Finset.sum_add_distrib] at key
    linarith
  · exact (r2 F).trans (hF2 F hF)
  · exact (r1 F).trans (hF1 F)

/-- The cells of a separated set, without any assumption of general position. -/
theorem cellsExist' : Nonempty (Cells S) :=
  ⟨{ free := freeOf S
     arc := arcOf S
     sph := sphOf S
     free_swap₁ := freeOf_swap₁
     free_swap₂ := freeOf_swap₂
     free_tri := fun _ _ _ h => freeOf_tri h
     arc_symm := arcOf_symm
     arc_nonneg := arcOf_nonneg hS
     arc_bond := fun v w h => by by_contra h'; exact h (ite_eq_right h')
     sph_nonneg := fun v => by unfold sphOf; positivity
     vol := cells_vol hS
     solid := fun _ h => cells_solid hS h
     turn := fun _ hv _ hw h hd => cells_turn hS hv hw h hd }⟩

omit hS in
/-- The contract of Section 1. -/
theorem cellsExist : CellsExist := fun _ hS _ => cellsExist' hS

end
end KeplerHand.Vol
