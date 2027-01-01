module

public import KeplerHand.Contracts.Cons

/-! Section 25: "For `λ < √2 - 1` … the balls of radius `1 + λ` no longer cover space in the
face-centered cubic packing." -/

@[expose] public section

namespace KeplerHand.Intro
open Cons

/-- The point `√2 (1,0,0)` has distance at least `√2` from every center. -/
theorem not_covered {lam : ℝ} (h : lam < √2 - 1) :
    ∃ x : V3, ∀ v ∈ fccSet, x ∉ Metric.ball v (1 + lam) := by
  refine ⟨√2 • (!₂[1, 0, 0] : V3), ?_⟩
  rintro v ⟨i, j, k, he, rfl⟩ hx
  have hz : 1 ≤ (1 - i) ^ 2 + j ^ 2 + k ^ 2 := by
    by_contra hc
    have h1 : 1 - i = 0 := by nlinarith [sq_nonneg j, sq_nonneg k]
    have h2 : j = 0 := by nlinarith [sq_nonneg (1 - i), sq_nonneg k]
    have h3 : k = 0 := by nlinarith [sq_nonneg (1 - i), sq_nonneg j]
    obtain rfl : i = 1 := by omega
    subst h2 h3
    exact absurd he (by decide)
  have hr : (1 : ℝ) ≤ (1 - i) ^ 2 + j ^ 2 + k ^ 2 := by exact_mod_cast hz
  have hd : 1 ≤ ‖(!₂[1, 0, 0] : V3) - !₂[(i : ℝ), (j : ℝ), (k : ℝ)]‖ := by
    rw [EuclideanSpace.norm_eq, Real.one_le_sqrt]
    simpa [Fin.sum_univ_three, sq_abs] using hr
  rw [Metric.mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < √2)] at hx
  nlinarith [show 0 < √2 by positivity]

end KeplerHand.Intro
