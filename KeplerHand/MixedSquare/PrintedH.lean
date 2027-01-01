module

public import KeplerHand.MixedSquare

/-! Section 12, "At `s = m > a` both positive factors decrease convexly in `r` and increase convexly in `u`".
Nothing depends on this file. The factors of `H(m,r)` are `P u r = 1 + (m-a)/(c+√(c(c+r)))` and `1/M`,
`M = √(2a(c+m)(c+r))`, `a = (1-u)/2`, `c = 16/27`. -/

@[expose] public section

namespace KeplerHand.MixedSquare.Printed
open Real KeplerHand KeplerHand.MixedSquare

/-- the reciprocal of a positive concave function is convex -/
theorem convex_inv {S : Set ℝ} {z : ℝ → ℝ} (h : ConcaveOn ℝ S z) (hp : ∀ x ∈ S, 0 < z x) :
    ConvexOn ℝ S (fun x => 1 / z x) := by
  refine ⟨h.1, fun x hx y hy p q hp' hq hpq => ?_⟩
  have k := h.2 hx hy hp' hq hpq
  simp only [smul_eq_mul] at k ⊢
  have hp1 : p = 1 - q := by linarith
  subst hp1
  exact chord_inv (hp x hx) (hp y hy) hq (by linarith) k

/-- the root of a nonnegative affine function is concave -/
theorem concave_root {S : Set ℝ} (hS : Convex ℝ S) (α β : ℝ) (h : ∀ x ∈ S, 0 ≤ α + β * x) :
    ConcaveOn ℝ S (fun x => √(α + β * x)) := by
  refine ⟨hS, fun x hx y hy p q hp hq hpq => ?_⟩
  have := strictConcaveOn_sqrt.concaveOn.2 (Set.mem_Ici.2 (h x hx)) (Set.mem_Ici.2 (h y hy)) hp hq hpq
  simp only [smul_eq_mul] at this ⊢
  refine this.trans (le_of_eq ?_)
  congr 1
  linear_combination α * hpq

/-- the first factor of `H(m,r)` -/
noncomputable def P (u r : ℝ) : ℝ := 1 + (mm - (1 - u) / 2) / (16/27 + √(16/27 * (16/27 + r)))

theorem H_factors {l : ℝ} (hl : l ≤ 1) (r : ℝ) : H l mm r = P (0.26 * l) r * (1 / MM (0.26 * l) mm r) := by
  have hm : 0 < mm := by unfold mm; norm_num
  have hu : 0 ≤ 1 - 0.26 * l := by linarith
  unfold H P MM
  rw [sqrt_mul (by norm_num), sqrt_mul (by positivity), sqrt_mul hu]
  ring

variable {u : ℝ}
theorem m_gt (hu : 0 ≤ u) : (1 - u) / 2 < mm := by unfold mm; linarith
theorem root_mono {r r' : ℝ} (h : r ≤ r') : √(16/27 * (16/27 + r)) ≤ √(16/27 * (16/27 + r')) :=
  sqrt_le_sqrt (by linarith)

/-- in `r`: both factors are positive, decreasing and convex -/
theorem factors_r (hu : 0 ≤ u) (hu1 : u < 1) :
    (∀ r ∈ Set.Ici (0:ℝ), 0 < P u r ∧ 0 < 1 / MM u mm r) ∧
    AntitoneOn (P u) (Set.Ici 0) ∧ AntitoneOn (fun r => 1 / MM u mm r) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (P u) ∧ ConvexOn ℝ (Set.Ici 0) (fun r => 1 / MM u mm r) := by
  have hm : 0 < mm := by unfold mm; norm_num
  have hd : 0 < mm - (1 - u) / 2 := by linarith [m_gt hu]
  have h1 : 0 < 1 - u := by linarith
  have den : ∀ r : ℝ, 0 < 16/27 + √(16/27 * (16/27 + r)) := fun r => by positivity
  have mp : ∀ r ∈ Set.Ici (0:ℝ), 0 < MM u mm r := fun r hr => by
    have : (0:ℝ) ≤ r := hr
    exact sqrt_pos.2 (by positivity)
  refine ⟨fun r hr => ⟨?_, one_div_pos.2 (mp r hr)⟩, fun r _ r' _ h => ?_, fun r hr r' hr' h => ?_, ?_, ?_⟩
  · have := div_pos hd (den r); unfold P; linarith
  · unfold P
    have := div_le_div_of_nonneg_left hd.le (den r) (add_le_add_right (root_mono h) (16/27))
    linarith
  · refine one_div_le_one_div_of_le (mp r hr) (sqrt_le_sqrt ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have c1 : ConcaveOn ℝ (Set.Ici (0:ℝ)) (fun r => 16/27 + √(16/27 * (16/27) + 16/27 * r)) :=
      (concaveOn_const _ (convex_Ici 0)).add (concave_root (convex_Ici 0) _ _ fun x hx => by
        have : (0:ℝ) ≤ x := hx
        positivity)
    have c2 := ((convex_inv c1 fun x _ => by positivity).smul hd.le).add_const 1
    refine c2.congr fun r _ => ?_
    simp only [Pi.add_apply, smul_eq_mul, P]
    rw [mul_add (16/27:ℝ)]; ring
  · refine (convex_inv (concave_root (convex_Ici 0) ((1 - u) * (16/27 + mm) * (16/27)) ((1 - u) * (16/27 + mm)) fun x hx => ?_)
      fun x hx => ?_).congr fun r _ => ?_
    · have : (0:ℝ) ≤ x := hx
      positivity
    · have : (0:ℝ) ≤ x := hx
      exact sqrt_pos.2 (by positivity)
    · simp only [MM]; rw [mul_add ((1 - u) * (16/27 + mm))]

/-- in `u`: both factors are positive, increasing and convex -/
theorem factors_u {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (fun u => P u r) (Set.Icc 0 0.26) ∧ MonotoneOn (fun u => 1 / MM u mm r) (Set.Icc 0 0.26) ∧
    ConvexOn ℝ (Set.Icc 0 0.26) (fun u => P u r) ∧ ConvexOn ℝ (Set.Icc 0 0.26) (fun u => 1 / MM u mm r) := by
  have hm : 0 < mm := by unfold mm; norm_num
  have den : 0 < 16/27 + √(16/27 * (16/27 + r)) := by positivity
  have k : 0 < (16/27 + mm) * (16/27 + r) := by positivity
  have mp : ∀ u ∈ Set.Icc (0:ℝ) 0.26, 0 < MM u mm r := fun u hu => by
    have : 0 < 1 - u := by linarith [hu.2]
    exact sqrt_pos.2 (by positivity)
  refine ⟨fun u _ v _ h => ?_, fun u _ v hv h => ?_, ?_, ?_⟩
  · simp only [P]; gcongr
  · refine one_div_le_one_div_of_le (mp v hv) (sqrt_le_sqrt ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) k.le
  · refine ⟨convex_Icc _ _, fun x _ y _ p q _ _ hpq => le_of_eq ?_⟩
    simp only [smul_eq_mul, P]
    generalize 16/27 + √(16/27 * (16/27 + r)) = z
    linear_combination (-(1 + (mm - 1/2) / z)) * hpq
  · refine (convex_inv (concave_root (convex_Icc 0 0.26) ((16/27 + mm) * (16/27 + r)) (-((16/27 + mm) * (16/27 + r))) fun x hx => ?_)
      fun x hx => ?_).congr fun u _ => ?_
    · have : 0 ≤ (1 - x) * ((16/27 + mm) * (16/27 + r)) := mul_nonneg (by linarith [hx.2]) k.le
      linarith
    · have : 0 < (1 - x) * ((16/27 + mm) * (16/27 + r)) := mul_pos (by linarith [hx.2]) k
      exact sqrt_pos.2 (by linarith)
    · simp only [MM]
      rw [show (16/27 + mm) * (16/27 + r) + -((16/27 + mm) * (16/27 + r)) * u = (1 - u) * (16/27 + mm) * (16/27 + r) by ring]

end KeplerHand.MixedSquare.Printed
