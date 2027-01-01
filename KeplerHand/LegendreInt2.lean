module

public import KeplerHand.LegendreInt1

/-! Part 2: a homogeneous harmonic polynomial of degree `j` invariant under rotations about the
third axis is determined by its value at the pole. -/

@[expose] public section

open MvPolynomial
open scoped BigOperators

namespace KeplerHand
namespace LegendreInt

/-- `x₁, x₂`-rotation invariance of a polynomial. -/
def RotInv (p : MvPolynomial (Fin 3) ℝ) : Prop := ∀ θ x y z : ℝ,
  eval ![Real.cos θ * x - Real.sin θ * y, Real.sin θ * x + Real.cos θ * y, z] p
    = eval ![x, y, z] p

/-- `∑ h_k (x₁² + x₂²)^k x₃^(j-2k)`. -/
noncomputable def axial (j : ℕ) (h : ℕ → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ k ∈ Finset.range (j / 2 + 1), C (h k) * ((X 0 ^ 2 + X 1 ^ 2) ^ k * X 2 ^ (j - 2 * k))

theorem meridian {j : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous j) :
    ∃ a : ℕ → ℝ, ∀ x z : ℝ,
      eval ![x, 0, z] p = ∑ m ∈ Finset.range (j + 1), a m * x ^ m * z ^ (j - m) := by
  classical
  refine ⟨fun m => ∑ d ∈ p.support, if d 0 = m ∧ d 1 = 0 then p.coeff d else 0, fun x z => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = j := by
    have := hp (mem_support_iff.1 hd)
    rw [← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [Finset.sum_eq_single (d 0)]
  · by_cases h1 : d 1 = 0
    · have : j - d 0 = d 2 := by omega
      simp [h1, this, Fin.prod_univ_three, mul_assoc]
    · simp [h1, Fin.prod_univ_three]
  · intro m _ hm
    simp [Ne.symm hm]
  · intro h; simp at h; omega

/-- Rotation invariance gives the axial form. -/
theorem eq_axial {j : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous j) (hr : RotInv p) :
    ∃ h : ℕ → ℝ, p = axial j h := by
  obtain ⟨a, ha⟩ := meridian hp
  refine ⟨fun k => a (2 * k), ?_⟩
  -- on the half plane `x₂ = 0` the odd powers of `x₁` cancel, by the rotation through `π`
  have hev : ∀ x z : ℝ, eval ![x, 0, z] p
      = ∑ k ∈ Finset.range (j / 2 + 1), a (2 * k) * (x ^ 2) ^ k * z ^ (j - 2 * k) := by
    intro x z
    have h1 : eval ![-x, 0, z] p = eval ![x, 0, z] p := by
      simpa using hr Real.pi x 0 z
    have h2 : eval ![x, 0, z] p = ∑ m ∈ Finset.range (j + 1),
        a m * ((x ^ m + (-x) ^ m) / 2) * z ^ (j - m) := by
      have : eval ![x, 0, z] p = (eval ![x, 0, z] p + eval ![-x, 0, z] p) / 2 := by
        rw [h1]; ring
      rw [this, ha, ha, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h2]
    symm
    apply Finset.sum_of_injOn (fun k => 2 * k)
    · intro a _ b _ h; simpa using h
    · intro k hk; simp at hk ⊢; omega
    · intro m hm hn
      have hodd : Odd m := by
        rw [← Nat.not_even_iff_odd]
        rintro ⟨k, rfl⟩
        apply hn
        simp at hm ⊢
        exact ⟨k, by omega, by omega⟩
      rw [hodd.neg_pow]; ring
    · intro k _
      rw [(even_two_mul k).neg_pow, ← pow_mul]; ring
  apply MvPolynomial.funext
  intro v
  set w : ℂ := ⟨v 0, v 1⟩ with hw
  have hx : v 0 = ‖w‖ * Real.cos w.arg := by rw [Complex.norm_mul_cos_arg]
  have hy : v 1 = ‖w‖ * Real.sin w.arg := by rw [Complex.norm_mul_sin_arg]
  have hv : v = ![Real.cos w.arg * ‖w‖ - Real.sin w.arg * 0,
      Real.sin w.arg * ‖w‖ + Real.cos w.arg * 0, v 2] := by
    ext i; fin_cases i
    · simp [hx, mul_comm]
    · simp [hy, mul_comm]
    · simp
  have hn : ‖w‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  calc eval v p = eval ![‖w‖, 0, v 2] p := by rw [hv, hr]; simp
    _ = _ := by
      rw [hev, axial, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hn, mul_assoc]

/-- The Laplacian of `(x₁² + x₂²)^k x₃^m`. -/
theorem eval_lap_term (c : ℝ) (k m : ℕ) (x : ℝ) :
    eval ![x, 0, 1] (lap (C c * ((X 0 ^ 2 + X 1 ^ 2) ^ k * X 2 ^ m) : MvPolynomial (Fin 3) ℝ))
      = c * (4 * (k : ℝ) ^ 2 * (x ^ 2) ^ (k - 1) + (m : ℝ) * (m - 1) * (x ^ 2) ^ k) := by
  have hm : (m : ℝ) * ((m - 1 : ℕ) : ℝ) = m * (m - 1) := by
    rcases m with _ | m <;> simp
  have hk : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (x ^ 2) ^ (k - 1 - 1) * x ^ 2
      = k * (k - 1) * (x ^ 2) ^ (k - 1) := by
    rcases k with _ | _ | k
    · simp
    · simp
    · simp; ring
  have h2 : ∀ i, pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := fun i =>
    Derivation.map_natCast (pderiv i) 2
  simp only [lap, Fin.sum_univ_three, pderiv_C_mul, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, pderiv_X, Pi.single_apply, map_nsmul, smul_eq_mul, nsmul_eq_mul, map_mul, map_pow,
    eval_C, eval_X, map_natCast]
  simp [h2]
  linear_combination c * hm * (x ^ 2) ^ k + 4 * c * hk

/-- Applying the Laplacian gives `4(k+1)² h_{k+1} = -(j-2k)(j-2k-1) h_k`. -/
theorem axial_rec {j : ℕ} {h : ℕ → ℝ} (hl : lap (axial j h) = 0) (k : ℕ) (hk : k + 1 ≤ j / 2) :
    4 * ((k : ℝ) + 1) ^ 2 * h (k + 1)
      = -(((j : ℝ) - 2 * k) * ((j : ℝ) - 2 * k - 1)) * h k := by
  let U : Polynomial ℝ := ∑ k ∈ Finset.range (j / 2 + 1), Polynomial.C (h k) *
    (Polynomial.C (4 * (k : ℝ) ^ 2) * Polynomial.X ^ (k - 1)
      + Polynomial.C (((j - 2 * k : ℕ) : ℝ) * (((j - 2 * k : ℕ) : ℝ) - 1)) * Polynomial.X ^ k)
  have hU : U = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ici_infinite (0 : ℝ)).mono fun u hu => ?_
    have h1 := congrArg (eval ![Real.sqrt u, 0, 1]) hl
    have h2 : lap (axial j h) = ∑ k ∈ Finset.range (j / 2 + 1),
        lap (C (h k) * ((X 0 ^ 2 + X 1 ^ 2) ^ k * X 2 ^ (j - 2 * k))) := by
      simp only [lap, axial, map_sum]; rw [Finset.sum_comm]
    rw [h2, map_sum, map_zero] at h1
    simp only [eval_lap_term, Real.sq_sqrt hu] at h1
    simpa [U, Polynomial.eval_finsetSum] using h1
  have hc := congrArg (fun q => q.coeff k) hU
  simp only [U, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_add, Finset.sum_add_distrib] at hc
  rw [Finset.sum_eq_single (k + 1), Finset.sum_eq_single k] at hc
  · have : ((j - 2 * k : ℕ) : ℝ) = (j : ℝ) - 2 * k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this] at hc
    simp at hc
    linear_combination hc
  · intro b _ hb; simp [Ne.symm hb]
  · intro hb; simp at hb; omega
  · intro b _ hb
    rcases b with _ | b
    · simp
    · have : k ≠ b := by omega
      simp [this]
  · intro hb; simp at hb; omega

/-- A homogeneous harmonic polynomial invariant about the third axis that vanishes at the pole
is zero. -/
theorem eq_zero_of_pole {j : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous j)
    (hr : RotInv p) (hl : lap p = 0) (h0 : eval ![0, 0, 1] p = 0) : p = 0 := by
  obtain ⟨h, rfl⟩ := eq_axial hp hr
  have hz : ∀ k, k ≤ j / 2 → h k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [axial, map_sum, Finset.sum_eq_single 0] at h0
      · simpa using h0
      · intro b _ hb; simp [hb]
      · simp
    | succ k ih =>
      intro hk
      have := axial_rec hl k hk
      rw [ih (by omega), mul_zero] at this
      have h4 : (4 * ((k : ℝ) + 1) ^ 2) ≠ 0 := by positivity
      exact (mul_eq_zero.1 this).resolve_left h4
  rw [axial]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [hz k (by simp at hk; omega)]; simp

end LegendreInt
end KeplerHand
