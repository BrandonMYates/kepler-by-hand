module

public import KeplerHand.Conclusion

/-! The weighted neighbor bound as printed on the first page (opening.tex, "Two local estimates"),
with its case of equality.

* `weightedNeighborBound` : `∑ (1.26 - |pᵢ|)/.26 ≤ 12`.
* `weightedNeighborBound_eq_iff` : equality exactly for `n = 12` and twelve contacts `|pᵢ| = 1`.
* `exists_twelve_contacts` : such a configuration exists (the twelve shortest vectors of the
  face-centered cubic lattice), so the bound twelve is attained.

The strict inequalities come from Chapter 1 (`HarmonicBound`, `n ≥ 15`), Chapter 2
(`FourteenBound`, `n = 14`) and Chapters 3 to 20 (`ThirteenBound`, `n = 13`); for `n ≤ 12` every
summand is at most one. This is the argument of Chapter 21, in Conclusion.lean. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand

theorem weighted_sum_eq {n : ℕ} (p : Fin n → V3) :
    ∑ i, (1.26 - ‖p i‖) / 0.26 = (n : ℝ) - U p / 0.26 := by
  have h : ∀ i, (1.26 - ‖p i‖) / 0.26 = 1 - lift p i / 0.26 := fun i => by
    unfold lift; ring
  simp only [h, Finset.sum_sub_distrib, U, Finset.sum_div]
  simp

theorem weightedNeighborBound (hN : NeighborBound) {n : ℕ} (p : Fin n → V3)
    (h1 : ∀ i, 1 ≤ ‖p i‖ ∧ ‖p i‖ ≤ 1.26) (h2 : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖) :
    ∑ i, (1.26 - ‖p i‖) / 0.26 ≤ 12 := by
  rw [weighted_sum_eq]
  exact hN n p ⟨fun i => (h1 i).1, fun i => (h1 i).2, fun i j h => by
    rw [dist_eq_norm]; exact h2 i j h⟩

theorem weightedNeighborBound_eq_iff (h15 : HarmonicBound) (h14 : FourteenBound)
    (h13 : ThirteenBound) {n : ℕ} (p : Fin n → V3)
    (h1 : ∀ i, 1 ≤ ‖p i‖ ∧ ‖p i‖ ≤ 1.26) (h2 : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖) :
    ∑ i, (1.26 - ‖p i‖) / 0.26 = 12 ↔ n = 12 ∧ ∀ i, ‖p i‖ = 1 := by
  rw [weighted_sum_eq, neighborBound_eq_iff h15 h14 h13 p
    ⟨fun i => (h1 i).1, fun i => (h1 i).2, fun i j h => by
      rw [dist_eq_norm]; exact h2 i j h⟩]
  simp only [lift, sub_eq_zero]

/-- The twelve vectors `(±1,±1,0)`, `(±1,0,±1)`, `(0,±1,±1)`. -/
def fccInt : Fin 12 → Fin 3 → ℤ :=
  ![![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0],
    ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
    ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

theorem exists_twelve_contacts : ∃ p : Fin 12 → V3,
    (∀ i, ‖p i‖ = 1) ∧ (∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖) ∧
      ∑ i, (1.26 - ‖p i‖) / 0.26 = 12 := by
  let p : Fin 12 → V3 := fun i => WithLp.toLp 2 fun k => (fccInt i k : ℝ) / √2
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ∀ i, ‖p i‖ = 1 := by
    intro i
    have hz : ∑ k, fccInt i k ^ 2 = 2 := by revert i; decide
    have hr : ∑ k, (fccInt i k : ℝ) ^ 2 = 2 := by exact_mod_cast hz
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [p, Real.norm_eq_abs, sq_abs, div_pow, hs, ← Finset.sum_div, hr]
    norm_num
  refine ⟨p, hn, fun i j hij => ?_, ?_⟩
  · have hz : 2 ≤ ∑ k, (fccInt i k - fccInt j k) ^ 2 := by revert i j; decide
    have hr : (2 : ℝ) ≤ ∑ k, ((fccInt i k : ℝ) - fccInt j k) ^ 2 := by exact_mod_cast hz
    rw [EuclideanSpace.norm_eq, Real.one_le_sqrt]
    simp only [p, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← sub_div, div_pow, hs,
      ← Finset.sum_div]
    linarith
  · simp only [hn]
    norm_num

end KeplerHand
