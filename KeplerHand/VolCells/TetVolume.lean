module

public import KeplerHand.VolCells.Defs

/-! Chapter 23, Section 1: the volume of a type 4 cell, `V = W / 6`.

The open tetrahedron `A B C D` is the translate by `A` of the image of the open standard simplex
`{a, b, c > 0, a + b + c < 1}` of `ℝ³` under the linear map with columns `B - A, C - A, D - A`. The
simplex has volume `1/6` by an iterated integral, so the tetrahedron has volume `|det| / 6`. The
square of the determinant is the Gram determinant, and with `x = |AC| > 0` this is
`x² (rad2 · rad2 - perp²) = W²`, an identity in the coordinates. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section

/-- The determinant with columns `B - A`, `C - A`, `D - A`. -/
def det4 (A B C D : V3) : ℝ :=
  (B 0 - A 0) * ((C 1 - A 1) * (D 2 - A 2) - (C 2 - A 2) * (D 1 - A 1))
  - (B 1 - A 1) * ((C 0 - A 0) * (D 2 - A 2) - (C 2 - A 2) * (D 0 - A 0))
  + (B 2 - A 2) * ((C 0 - A 0) * (D 1 - A 1) - (C 1 - A 1) * (D 0 - A 0))

theorem dist_sq_coord (P Q : V3) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 + (P 2 - Q 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- `W² = det²`, before taking roots. -/
theorem det4_sq (A B C D : V3) (h : A ≠ C) :
    dist A C ^ 2 * (rad2 (dist A C) (dist A B) (dist B C) * rad2 (dist A C) (dist A D) (dist C D)
      - perp (dist A C) (dist A B) (dist B C) (dist A D) (dist C D) (dist B D) ^ 2)
      = det4 A B C D ^ 2 := by
  have hx : dist A C ≠ 0 := dist_ne_zero.2 h
  have e : dist A C ^ 2 * (rad2 (dist A C) (dist A B) (dist B C)
        * rad2 (dist A C) (dist A D) (dist C D)
      - perp (dist A C) (dist A B) (dist B C) (dist A D) (dist C D) (dist B D) ^ 2)
      = dist A C ^ 2 * dist A B ^ 2 * dist A D ^ 2
        - dist A B ^ 2 * ((dist A C ^ 2 + dist A D ^ 2 - dist C D ^ 2) / 2) ^ 2
        - dist A D ^ 2 * ((dist A C ^ 2 + dist A B ^ 2 - dist B C ^ 2) / 2) ^ 2
        - dist A C ^ 2 * ((dist A B ^ 2 + dist A D ^ 2 - dist B D ^ 2) / 2) ^ 2
        + 2 * ((dist A C ^ 2 + dist A D ^ 2 - dist C D ^ 2) / 2)
          * ((dist A C ^ 2 + dist A B ^ 2 - dist B C ^ 2) / 2)
          * ((dist A B ^ 2 + dist A D ^ 2 - dist B D ^ 2) / 2) := by
    unfold rad2 perp axial
    field_simp
    ring
  rw [e]
  simp only [dist_sq_coord, det4]
  ring

theorem tetW_eq_abs_det (A B C D : V3) (h : A ≠ C) : at4 tetW A B C D = |det4 A B C D| := by
  unfold at4 tetW
  rw [← Real.sqrt_sq_eq_abs, ← det4_sq A B C D h, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq dist_nonneg]

/-! ### The standard simplex -/

theorem volume_triangle (r : ℝ) :
    volume {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < r} =
      ENNReal.ofReal (max r 0 ^ 2 / 2) := by
  have h : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < r} =
      regionBetween (fun _ => 0) (fun a => r - a) (Set.Ioo 0 (max r 0)) := by
    ext ⟨a, b⟩
    simp only [regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo, lt_max_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, Or.inl (by linarith)⟩, h2, by linarith⟩
    · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, h2, by linarith⟩
  have hc : Continuous fun a : ℝ => r - a := by fun_prop
  rw [h, Measure.volume_eq_prod, volume_regionBetween_eq_integral
    (integrableOn_const (by simp)) ((hc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
    measurableSet_Ioo]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_max_right _ _)]
    simp only [Pi.sub_apply, sub_zero]
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    rcases max_cases r 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> ring
  · intro a ha
    rcases lt_max_iff.1 ha.2 with h | h
    · linarith [ha.2]
    · linarith [ha.1]

def stdS : Set (Fin 3 → ℝ) := {v | 0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2 ∧ v 0 + v 1 + v 2 < 1}

theorem volume_stdS : volume stdS = ENNReal.ofReal (1 / 6) := by
  let P : Set (ℝ × ℝ × ℝ) := {t | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 < 1}
  have mP : MeasurableSet P := by
    have h1 : IsOpen {t : ℝ × ℝ × ℝ | 0 < t.1} := isOpen_lt (by fun_prop) (by fun_prop)
    have h2 : IsOpen {t : ℝ × ℝ × ℝ | 0 < t.2.1} := isOpen_lt (by fun_prop) (by fun_prop)
    have h3 : IsOpen {t : ℝ × ℝ × ℝ | 0 < t.2.2} := isOpen_lt (by fun_prop) (by fun_prop)
    have h4 : IsOpen {t : ℝ × ℝ × ℝ | t.1 + t.2.1 + t.2.2 < 1} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact (h1.inter (h2.inter (h3.inter h4))).measurableSet
  have m1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have m2 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  have e : volume stdS = volume P := by
    have := (m2.comp m1).measure_preimage mP.nullMeasurableSet
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod] at *
    rw [← this]
    congr 1
  have sl : ∀ a : ℝ, volume (Prod.mk a ⁻¹' P) =
      (Set.Ioo (0:ℝ) 1).indicator (fun a => ENNReal.ofReal ((1 - a) ^ 2 / 2)) a := by
    intro a
    by_cases ha : a ∈ Set.Ioo (0:ℝ) 1
    · have : Prod.mk a ⁻¹' P = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 - a} := by
        ext p
        simp only [P, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, h2, h3, h4⟩; exact ⟨h2, h3, by linarith⟩
        · rintro ⟨h2, h3, h4⟩; exact ⟨ha.1, h2, h3, by linarith⟩
      rw [this, volume_triangle, Set.indicator_of_mem ha, max_eq_left (by linarith [ha.2])]
    · have : Prod.mk a ⁻¹' P = ∅ := by
        ext p
        simp only [P, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3, h4⟩
        exact ha ⟨h1, by linarith⟩
      rw [this, Set.indicator_of_notMem ha, measure_empty]
  rw [e, Measure.volume_eq_prod, Measure.prod_apply mP]
  simp_rw [sl]
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) 1]
    norm_num [integral_pow]
  · have hc : Continuous fun a : ℝ => (1 - a) ^ 2 / 2 := by fun_prop
    exact (hc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · exact Filter.Eventually.of_forall fun a => by positivity

/-! ### The tetrahedron -/

theorem volume_openTet (A B C D : V3) :
    volume (openTet A B C D) = ENNReal.ofReal (|det4 A B C D| / 6) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![B 0 - A 0, C 0 - A 0, D 0 - A 0;
    B 1 - A 1, C 1 - A 1, D 1 - A 1; B 2 - A 2, C 2 - A 2, D 2 - A 2]
  have hM : M.det = det4 A B C D := by
    simp [M, Matrix.det_fin_three, det4]; ring
  let I : Set (Fin 3 → ℝ) := (fun v => A.ofLp + v) '' (M.mulVecLin '' stdS)
  have h : openTet A B C D = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' I := by
    ext z
    simp only [openTet, I, stdS, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨a, b, c, d, ha, hb, hc, hd, hs, rfl⟩
      refine ⟨![b, c, d], ⟨by simpa, by simpa, by simpa, by simp; linarith⟩, ?_⟩
      have : a = 1 - b - c - d := by linarith
      subst this
      ext i
      fin_cases i <;> simp [M] <;> ring
    · rintro ⟨v, ⟨h0, h1, h2, h3⟩, hz⟩
      refine ⟨1 - v 0 - v 1 - v 2, v 0, v 1, v 2, by linarith, h0, h1, h2, by ring, ?_⟩
      ext i
      have hi := congrFun hz i
      change _ = z i at hi
      rw [← hi]
      fin_cases i <;> simp [M, dotProduct, Fin.sum_univ_three] <;> ring
  rw [h, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv]
  simp only [I]
  rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    Matrix.det_mulVecLin, hM, volume_stdS, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

/-- The volume of a tetrahedron from its six lengths. -/
theorem tetVolume : TetVolume := by
  intro A B C D h
  have hAC : A ≠ C := fun e => by
    have := h.injective (a₁ := 0) (a₂ := 2) (by simpa using e)
    simp at this
  rw [volume_openTet, tetW_eq_abs_det A B C D hAC]

end
end KeplerHand.Vol
