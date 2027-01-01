module

public import KeplerHand.CircleCurv
public import KeplerHand.Numerics

/-! Chapter 8, Section 2, "Pair concavity for `HMX`": the angular constraints on a circle.

`x₁ x₂ x₃` are the complements `θ` of the planar angles, `h ≥ .63` the plane height and
`circT h xᵢ` the dots, all at most `.63`. The labels of the face play no role here, and Section 4
uses the same facts. `x₁ = -s` is the nonpositive angle.

* `circ_abs_lt`: `|θ| ≤ φ < .984`
* `circ_neg`: at `x₁ ≤ 0` we have `t ≤ .26`, `s < .398` (even `.3973`), `h < .795`, and the partner
  is at least `.586 + s`
* `circ_neg_h`: `h < .70` if `s ≥ .28`
* `sin_two_gt`: `sin 2z > .922`; `cos_two_gt`: `cos 2z > -.387`; `cos_two_neg`: `cos 2s > .70`
* the table: `J_small`, `J_small'`, `J_large`, `J_large'` -/

@[expose] public section

open Real
namespace KeplerHand.Hex

/-- `(1-h²) cos² x ≥ .185` -/
theorem circ_cos_sq {h x : ℝ} (ht : circT h x ≤ 0.63) : 0.185 ≤ (1 - h ^ 2) * cos x ^ 2 := by
  unfold circT at ht; linarith

theorem circ_abs_lt {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hx : |x| < π / 2)
    (ht : circT h x ≤ 0.63) : |x| < 0.984 := by
  by_contra hc
  have hc := not_lt.1 hc
  have a := circ_cos_sq ht
  have b : cos |x| ≤ cos 0.984 :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) hc
  rw [cos_abs] at b
  have c := cos_pos_of_abs hx
  have d : 0.6031 * cos 0.984 ^ 2 < 0.185 := by num_bound
  have e : cos x ^ 2 ≤ cos 0.984 ^ 2 := by gcongr
  have p : 1 - h ^ 2 ≤ 0.6031 := by nlinarith
  nlinarith [sq_nonneg (cos x)]

/-- `S ≤ .815` -/
theorem circS_le {h x : ℝ} (ht : circT h x ≤ 0.63) : circS h x ≤ 0.815 := by
  rw [circT_eq] at ht; linarith

section pair
variable {h x₁ x₂ x₃ : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (H : IsComp x₁ x₂ x₃)
include hh h1 H

/-- Every pair of coordinates has sum greater than `.5867`. -/
theorem circ_pair (h₃ : circT h x₃ ≤ 0.63) : 0.5867 < x₁ + x₂ := by
  have := (abs_lt.1 (circ_abs_lt hh h1 H.2.2.1 h₃)).2
  have e := H.2.2.2
  have := pi_gt_d4
  linarith

variable (h₂ : circT h x₂ ≤ 0.63) (h₃ : circT h x₃ ≤ 0.63) (hs : x₁ ≤ 0)
include h₂ h₃ hs

/-- A nonpositive angle: `t ≤ .26`, `s < .3973`, `h < .795`, partner at least `.586 + s`. -/
theorem circ_neg : circT h x₁ ≤ 0.26 ∧ -x₁ < 0.3973 ∧ h < 0.795 ∧
    0.586 - x₁ < x₂ ∧ 0.586 - x₁ < x₃ := by
  have a₂ := (abs_lt.1 (circ_abs_lt hh h1 H.2.1 h₂)).2
  have a₃ := (abs_lt.1 (circ_abs_lt hh h1 H.2.2.1 h₃)).2
  have e := H.2.2.2
  have pi1 := pi_gt_d4
  have pi2 := pi_lt_d4
  refine ⟨?_, by linarith, ?_, by linarith, by linarith⟩
  · have f := (circleFormulas h x₁ x₂ x₃ (by linarith) h1 H).2.2.2.2
    have c₂ := cos_pos_of_abs H.2.1
    have c₃ := cos_pos_of_abs H.2.2.1
    have s1 : sin x₁ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hs (by linarith [(abs_lt.1 H.1).1])
    have p0 : 0 < 1 - h ^ 2 := by nlinarith
    have : 4 * (1 - h ^ 2) * sin x₁ * cos x₂ * cos x₃ ≤ 0 := by
      have := mul_nonneg (mul_nonneg (mul_pos p0 c₂).le c₃.le) (neg_nonneg.2 s1)
      linarith
    linarith
  · -- one of the other two is at least `π/4`
    have key : ∀ x, circT h x ≤ 0.63 → π / 4 ≤ x → x < 0.984 → h < 0.795 := by
      intro x hx hl hu
      have a := circ_cos_sq hx
      have b : cos x ≤ cos (π / 4) :=
        cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hl
      have c : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have d : cos x ^ 2 ≤ 1 / 2 := by
        have : cos (π / 4) ^ 2 = 1 / 2 := by
          rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
        rw [← this]; gcongr
      by_contra hc
      have hc := not_lt.1 hc
      have p1 : 1 - h ^ 2 ≤ 0.367975 := by nlinarith
      have := mul_le_mul p1 d (sq_nonneg _) (by norm_num)
      linarith
    rcases le_total (π / 4) x₂ with g | g
    · exact key x₂ h₂ g a₂
    · exact key x₃ h₃ (by linarith) a₃

/-- If `s ≥ .28` then `h < .70`. -/
theorem circ_neg_h (hs' : 0.28 ≤ -x₁) : h < 0.70 := by
  have a₂ := (abs_lt.1 (circ_abs_lt hh h1 H.2.1 h₂)).2
  have a₃ := (abs_lt.1 (circ_abs_lt hh h1 H.2.2.1 h₃)).2
  have e := H.2.2.2
  have pi1 := pi_gt_d4
  have key : ∀ x, circT h x ≤ 0.63 → 0.9253 ≤ x → x < 0.984 → h < 0.70 := by
    intro x hx hl hu
    have a := circ_cos_sq hx
    have b : cos x ≤ cos 0.9253 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) hl
    have c : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have d : cos 0.9253 ^ 2 < 0.3625 := by num_bound
    have f : cos x ^ 2 ≤ cos 0.9253 ^ 2 := by gcongr
    by_contra hc
    have hc := not_lt.1 hc
    have p1 : 1 - h ^ 2 ≤ 0.51 := by nlinarith
    have := mul_le_mul p1 (f.trans d.le) (sq_nonneg _) (by norm_num)
    linarith
  rcases le_total 0.9253 x₂ with g | g
  · exact key x₂ h₂ g a₂
  · exact key x₃ h₃ (by linarith) a₃

end pair

/-- Heights and caps bound the dots below by `-1`. -/
theorem neg_one_lt_of_height {t₁ t₂ t₃ : ℝ} (a₁ : t₁ < 1) (a₂ : t₂ < 1) (a₃ : t₃ < 1)
    (H : HeightGe 0.63 t₁ t₂ t₃) : -1 < t₁ ∧ -1 < t₂ ∧ -1 < t₃ := by
  obtain ⟨h, x₁, x₂, x₃, hh, h1, -, rfl, rfl, rfl⟩ :=
    circleExists 0.63 t₁ t₂ t₃ (by norm_num) (by norm_num) a₁ a₂ a₃ H
  exact ⟨circT_gt (by linarith) h1 _, circT_gt (by linarith) h1 _, circT_gt (by linarith) h1 _⟩

theorem sin_two_gt {z : ℝ} (l : 0.5867 ≤ z) (u : z ≤ 0.984) : 0.922 < sin (2 * z) := by
  have pi1 := pi_gt_d4
  have pi2 := pi_lt_d4
  rw [← cos_pi_div_two_sub, ← cos_abs]
  have a : |π / 2 - 2 * z| ≤ 0.3974 := abs_le.2 ⟨by linarith, by linarith⟩
  have b := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith : (0.3974 : ℝ) ≤ π) a
  have c : (0.922 : ℝ) < cos 0.3974 := by num_bound
  linarith

theorem cos_two_gt {z : ℝ} (l : 0 ≤ z) (u : z ≤ 0.984) : -0.387 < cos (2 * z) := by
  have b := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * z)
    (by linarith [pi_gt_three] : (1.968 : ℝ) ≤ π) (by linarith)
  have c : (-0.387 : ℝ) < cos 1.968 := by num_bound
  linarith

/-- `cos 2s > .70` for a nonpositive angle `-s` -/
theorem cos_two_neg {s : ℝ} (l : 0 ≤ s) (u : s ≤ 0.3973) : 0.70 < cos (2 * s) := by
  have b := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * s)
    (by linarith [pi_gt_three] : (0.7946 : ℝ) ≤ π) (by linarith)
  have c : (0.70 : ℝ) < cos 0.7946 := by num_bound
  linarith

/-! ### The table for `J = J_{1/3}`, in the form `J/(1-h²)` against `h` -/
section table
variable {h s : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1)
include hh h1

theorem J_le_of {s₀ c : ℝ} (s0 : 0 ≤ s) (hs : s ≤ s₀) (s1 : s₀ < 1.5)
    (hc : curvJ (1/3) 0.63 s₀ < c * (0.63 * (1 - 0.63 ^ 2))) :
    curvJ (1/3) h s ≤ c * (h * (1 - h ^ 2)) := by
  have p0 : 0 < h * (1 - h ^ 2) := mul_pos (by linarith) (by nlinarith)
  have pi1 := pi_gt_d4
  have a := (curvJ_third_strictMono hh h1).monotoneOn ⟨s0, by linarith⟩
    ⟨by linarith, by linarith⟩ hs
  have b := curvJ_third_div_anti le_rfl hh h1 (by linarith : 0 ≤ s₀) (by linarith)
  have d := (div_lt_iff₀ (by norm_num)).2 hc
  exact a.trans ((div_le_iff₀ p0).1 (b.trans d.le))

theorem le_J_of {z₀ h₀ c : ℝ} (z0 : 0 ≤ z₀) (hz : z₀ ≤ s) (s1 : s < 1.5) (hh₀ : h ≤ h₀)
    (h₀1 : h₀ < 1) (hc : c * (h₀ * (1 - h₀ ^ 2)) < curvJ (1/3) h₀ z₀) :
    c * (h * (1 - h ^ 2)) ≤ curvJ (1/3) h s := by
  have p0 : 0 < h * (1 - h ^ 2) := mul_pos (by linarith) (by nlinarith)
  have p1 : 0 < h₀ * (1 - h₀ ^ 2) := mul_pos (by linarith) (by nlinarith)
  have pi1 := pi_gt_d4
  have a := (curvJ_third_strictMono hh h1).monotoneOn ⟨z0, by linarith⟩
    ⟨by linarith, by linarith⟩ hz
  have b := curvJ_third_div_anti hh hh₀ h₀1 z0 (by linarith)
  have d := (lt_div_iff₀ p1).2 hc
  exact ((le_div_iff₀ p0).1 (d.le.trans b)).trans a

/-- `|J(-s)|/h ≤ .161` for `s ≤ .28` -/
theorem J_small (s0 : 0 ≤ s) (hs : s ≤ 0.28) :
    curvJ (1/3) h s ≤ 0.161 * (h * (1 - h ^ 2)) :=
  J_le_of hh h1 s0 hs (by norm_num) (by num_bound)
/-- `|J(-s)|/h ≤ .375` for `s ≤ .398` -/
theorem J_small' (s0 : 0 ≤ s) (hs : s ≤ 0.398) :
    curvJ (1/3) h s ≤ 0.375 * (h * (1 - h ^ 2)) :=
  J_le_of hh h1 s0 hs (by norm_num) (by num_bound)
/-- `J(z)/h ≥ .40` for `z ≥ .586`, `h ≤ .795` -/
theorem J_large (hh' : h ≤ 0.795) (hz : 0.586 ≤ s) (s1 : s < 1.5) :
    0.40 * (h * (1 - h ^ 2)) ≤ curvJ (1/3) h s :=
  le_J_of hh h1 (by norm_num) hz s1 hh' (by norm_num) (by num_bound)
/-- `J(z)/h ≥ 1.09` for `z ≥ .866`, `h ≤ .70` -/
theorem J_large' (hh' : h ≤ 0.70) (hz : 0.866 ≤ s) (s1 : s < 1.5) :
    1.09 * (h * (1 - h ^ 2)) ≤ curvJ (1/3) h s :=
  le_J_of hh h1 (by norm_num) hz s1 hh' (by norm_num) (by num_bound)

omit hh in
/-- The curvature of `β` alone is `h sin(2z)/S²`, here with the factor `1-h²`. -/
theorem curvJ_zero_exp (h0 : 0 < h) (z : ℝ) :
    curvJ 0 h z = h * sin (2 * z) / circS h z ^ 2 * (1 - h ^ 2) := by
  unfold curvJ
  rw [rpow_zero]; ring
end table

end KeplerHand.Hex
