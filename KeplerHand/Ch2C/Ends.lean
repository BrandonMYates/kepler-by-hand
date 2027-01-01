module

public import KeplerHand.Ch2C.Mixed

/-! Chapter 2, section 8, "Endpoint lifts": the cost per unit lift is concave. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

/-- `D₀ = .26`, `T = 3Ā - π̄` -/
noncomputable def D0 : ℝ := 0.26
noncomputable def TT : ℝ := 3 * AB - piB

/-- The cost per unit lift `h_j(t) = (F_j(t) - F₀)/t`, with its limiting value at zero.
`e` is the constant skew `E/t` on the `b` axis of row 7; `u (D-.23t)(.948+.08t-L)/(2d)` is the one
on the `c` axis of rows 2, 3, 7. `ε = 1` when `p = 0`. -/
noncomputable def hc (p s m0 k ε B0 β e u Dd D t : ℝ) : ℝ :=
  p - s * TT / 2 - (m0 + s * t / 2) * (RB / 2 - 0.0491 * t + 0.012875 * t ^ 2)
    + D * (s / 2 - β - ε * ((B0 + β * t) * (1 / 6 - k * t / 4)))
    - 0.04 * (m0 + s * t / 2) * (t / (1 - t / 2) ^ 2) + e
    - u * ((Dd - 0.23 * t) * (0.948 + 0.08 * t - D) / (2 * (1 - t / 2)))

noncomputable def hc' (s m0 k ε B0 β u Dd D t : ℝ) : ℝ :=
  -(s / 2 * (RB / 2 - 0.0491 * t + 0.012875 * t ^ 2) + (m0 + s * t / 2) * (-0.0491 + 0.02575 * t))
    - D * (ε * (β * (1 / 6 - k * t / 4) - (B0 + β * t) * (k / 4)))
    - 0.04 * (s / 2 * (t / (1 - t / 2) ^ 2) + (m0 + s * t / 2) * ((1 + t / 2) / (1 - t / 2) ^ 3))
    - u * ((-0.23 * (0.948 + 0.08 * t - D) + (Dd - 0.23 * t) * 0.08) / (2 * (1 - t / 2))
        + (Dd - 0.23 * t) * (0.948 + 0.08 * t - D) / (4 * (1 - t / 2) ^ 2))

/-- the second derivative, term by term as in the text -/
noncomputable def hc'' (s m0 k ε β u Dd D t : ℝ) : ℝ :=
  (-0.02575 * m0 + 0.0491 * s - 0.038625 * s * t + D * ε * β * k / 2)
    - 0.04 * (s * ((1 + t / 2) / (1 - t / 2) ^ 3) + (m0 + s * t / 2) * ((2 + t / 2) / (1 - t / 2) ^ 4))
    + u * ((0.46 - Dd) * (1.108 - D) / (4 * (1 - t / 2) ^ 3))

section
variable {t : ℝ}
lemma d_deriv : HasDerivAt (fun t : ℝ => 1 - t / 2) (-(1 / 2)) t :=
  ((hasDerivAt_id t).div_const 2).const_sub 1
lemma A_deriv (h : 1 - t / 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => t / (1 - t / 2) ^ 2) ((1 + t / 2) / (1 - t / 2) ^ 3) t := by
  have h2 : HasDerivAt (fun t : ℝ => (1 - t / 2) ^ 2) (2 * (1 - t / 2) * (-(1 / 2))) t :=
    ((d_deriv (t := t)).pow 2).congr_deriv (by norm_num)
  refine ((hasDerivAt_id t).div h2 (pow_ne_zero 2 h)).congr_deriv ?_
  simp only [id]; field_simp; ring
lemma A_deriv2 (h : 1 - t / 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 + t / 2) / (1 - t / 2) ^ 3) ((2 + t / 2) / (1 - t / 2) ^ 4) t := by
  have h2 : HasDerivAt (fun t : ℝ => (1 - t / 2) ^ 3) (3 * (1 - t / 2) ^ 2 * (-(1 / 2))) t :=
    ((d_deriv (t := t)).pow 3).congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => 1 + t / 2) (1 / 2) t :=
    ((hasDerivAt_id t).div_const 2).const_add 1
  refine (h1.div h2 (pow_ne_zero 3 h)).congr_deriv ?_
  field_simp; ring

variable {p s m0 k ε B0 β e u Dd D : ℝ}

lemma lin_deriv (x y : ℝ) : HasDerivAt (fun t : ℝ => x + y * t) y t := by
  simpa using ((hasDerivAt_id t).const_mul y).const_add x

lemma hc_deriv (h : 1 - t / 2 ≠ 0) :
    HasDerivAt (hc p s m0 k ε B0 β e u Dd D) (hc' s m0 k ε B0 β u Dd D t) t := by
  have hV : HasDerivAt (fun t : ℝ => m0 + s * t / 2) (s / 2) t :=
    (lin_deriv m0 (s/2)).congr_of_eventuallyEq (.of_forall fun x => by simp only []; ring)
  have hg : HasDerivAt (fun t : ℝ => RB / 2 - 0.0491 * t + 0.012875 * t ^ 2)
      (-0.0491 + 0.02575 * t) t :=
    ((lin_deriv (RB/2) (-0.0491)).add ((hasDerivAt_pow 2 t).const_mul 0.012875)).congr_deriv
      (by norm_num; ring) |>.congr_of_eventuallyEq (.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have hB := lin_deriv (t := t) B0 β
  have hk : HasDerivAt (fun t : ℝ => 1 / 6 - k * t / 4) (-(k / 4)) t :=
    (lin_deriv (1/6) (-(k/4))).congr_of_eventuallyEq (.of_forall fun x => by simp only []; ring)
  have hn1 : HasDerivAt (fun t : ℝ => Dd - 0.23 * t) (-0.23) t :=
    (lin_deriv Dd (-0.23)).congr_of_eventuallyEq (.of_forall fun x => by simp only []; ring)
  have hn2 : HasDerivAt (fun t : ℝ => 0.948 + 0.08 * t - D) 0.08 t := (lin_deriv 0.948 0.08).sub_const D
  have hd := (d_deriv (t := t)).const_mul 2
  have hE := ((hn1.mul hn2).div hd (mul_ne_zero two_ne_zero h)).const_mul u
  have h1 := (hV.mul hg).const_sub (p - s * TT / 2)
  have h2 := (((hB.mul hk).const_mul ε).const_sub (s / 2 - β)).const_mul D
  have h3 := (hV.const_mul 0.04).mul (A_deriv h)
  refine ((((h1.add h2).sub h3).add_const e).sub hE).congr_deriv ?_
  unfold hc'; simp only [Pi.mul_apply]; field_simp; ring

lemma hc'_deriv (h : 1 - t / 2 ≠ 0) :
    HasDerivAt (hc' s m0 k ε B0 β u Dd D) (hc'' s m0 k ε β u Dd D t) t := by
  have hV : HasDerivAt (fun t : ℝ => m0 + s * t / 2) (s / 2) t :=
    (lin_deriv m0 (s/2)).congr_of_eventuallyEq (.of_forall fun x => by simp only []; ring)
  have hg : HasDerivAt (fun t : ℝ => RB / 2 - 0.0491 * t + 0.012875 * t ^ 2)
      (-0.0491 + 0.02575 * t) t :=
    ((lin_deriv (RB/2) (-0.0491)).add ((hasDerivAt_pow 2 t).const_mul 0.012875)).congr_deriv
      (by norm_num; ring) |>.congr_of_eventuallyEq (.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have hg1 := lin_deriv (t := t) (-0.0491) 0.02575
  have hB := lin_deriv (t := t) B0 β
  have hk : HasDerivAt (fun t : ℝ => 1 / 6 - k * t / 4) (-(k / 4)) t :=
    (lin_deriv (1/6) (-(k/4))).congr_of_eventuallyEq (.of_forall fun x => by simp only []; ring)
  have hn1 : HasDerivAt (fun t : ℝ => Dd - 0.23 * t) (-0.23) t :=
    (lin_deriv Dd (-0.23)).congr_of_eventuallyEq (.of_forall fun x => by simp only []; ring)
  have hn2 : HasDerivAt (fun t : ℝ => 0.948 + 0.08 * t - D) 0.08 t := (lin_deriv 0.948 0.08).sub_const D
  have hd := (d_deriv (t := t)).const_mul 2
  have hd2 : HasDerivAt (fun t : ℝ => 4 * (1 - t / 2) ^ 2) (4 * (2 * (1 - t / 2) * (-(1 / 2)))) t :=
    (((d_deriv (t := t)).pow 2).const_mul 4).congr_deriv (by norm_num)
  have hE1 := ((hn2.const_mul (-0.23)).add (hn1.mul_const 0.08)).div hd (mul_ne_zero two_ne_zero h)
  have hE2 := (hn1.mul hn2).div hd2 (mul_ne_zero four_ne_zero (pow_ne_zero 2 h))
  have h1 := ((hg.const_mul (s / 2)).add (hV.mul hg1)).neg
  have h2 := (((hk.const_mul β).sub (hB.mul_const (k / 4))).const_mul ε).const_mul D
  have h3 := (((A_deriv h).const_mul (s / 2)).add (hV.mul (A_deriv2 h))).const_mul 0.04
  refine (((h1.sub h2).sub h3).sub ((hE1.add hE2).const_mul u)).congr_deriv ?_
  unfold hc''; simp only [Pi.mul_apply, Pi.add_apply]; field_simp; ring
end

/-- the second derivative is negative -/
lemma hc''_nonpos {s m0 k ε β u Dd D t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 0.46) (hm : 2 ≤ m0)
    (hk : k = 0.093 ∨ k = 1/9) (hε : ε = 0 ∨ (ε = 1 ∧ |D| ≤ 0.64 ∧ |β| ≤ 0.333))
    (hu : u = 0 ∨ (u = 1 ∧ 0 ≤ (0.46 - Dd) * (1.108 - D) ∧ (0.46 - Dd) * (1.108 - D) ≤ 0.6))
    (h0 : 0 ≤ t) (h1 : t ≤ 0.26) : hc'' s m0 k ε β u Dd D t ≤ 0 := by
  have hst := mul_nonneg hs h0
  have hd : 0 < 1 - t / 2 := by linarith
  have hd1 : 1 - t / 2 ≤ 1 := by linarith
  -- polynomial part
  have p1 : -0.02575 * m0 + 0.0491 * s - 0.038625 * s * t + D * ε * β * k / 2 ≤ 0 := by
    have : D * ε * β * k / 2 ≤ 0.64 * 0.333 / 18 := by
      rcases hε with rfl | ⟨rfl, hD, hβ⟩
      · norm_num
      · have a1 : D * β ≤ 0.64 * 0.333 := by
          have := mul_le_mul hD hβ (abs_nonneg _) (by norm_num)
          rw [← abs_mul] at this; exact (le_abs_self _).trans this
        rcases hk with rfl | rfl <;> linarith
    linarith
  -- the other two terms: `-.08 M₀/d⁴ + .15/d³`
  have e1 : 0 ≤ s * ((1 + t / 2) / (1 - t / 2) ^ 3) := by positivity
  have e2 : 0.15 / (1 - t / 2) ^ 3 ≤ 0.04 * ((m0 + s * t / 2) * ((2 + t / 2) / (1 - t / 2) ^ 4)) := by
    have : 0.15 / (1 - t / 2) ^ 3 = 0.15 * (1 - t / 2) / (1 - t / 2) ^ 4 := by field_simp
    rw [this, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul (by linarith : (2:ℝ) ≤ m0 + s * t / 2) (by linarith : (2:ℝ) ≤ 2 + t / 2)
      (by norm_num) (by linarith)
    linarith
  have e3 : u * ((0.46 - Dd) * (1.108 - D) / (4 * (1 - t / 2) ^ 3)) ≤ 0.15 / (1 - t / 2) ^ 3 := by
    rcases hu with rfl | ⟨rfl, _, h⟩
    · rw [zero_mul]; positivity
    · rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < (1 - t / 2) ^ 3 := by positivity
      nlinarith
  unfold hc''; linarith

/-- **Endpoint lifts**: a concave cost is at least the lesser of its two boundary values. -/
theorem hc_ends {p s m0 k ε B0 β e u Dd D t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 0.46) (hm : 2 ≤ m0)
    (hk : k = 0.093 ∨ k = 1/9) (hε : ε = 0 ∨ (ε = 1 ∧ |D| ≤ 0.64 ∧ |β| ≤ 0.333))
    (hu : u = 0 ∨ (u = 1 ∧ 0 ≤ (0.46 - Dd) * (1.108 - D) ∧ (0.46 - Dd) * (1.108 - D) ≤ 0.6))
    (h0 : 0 ≤ t) (h1 : t ≤ D0) :
    min (hc p s m0 k ε B0 β e u Dd D 0) (hc p s m0 k ε B0 β e u Dd D D0) ≤
      hc p s m0 k ε B0 β e u Dd D t := by
  have nz : ∀ x : ℝ, x ≤ D0 → 1 - x / 2 ≠ 0 := by
    intro x hx; have : 0 < 1 - x / 2 := by unfold D0 at hx; linarith
    exact this.ne'
  have hconc : ConcaveOn ℝ (Set.Icc 0 D0) (hc p s m0 k ε B0 β e u Dd D) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 D0)
      (f' := hc' s m0 k ε B0 β u Dd D) (f'' := hc'' s m0 k ε β u Dd D) ?_ ?_ ?_ ?_
    · exact fun x hx => (hc_deriv (nz x hx.2)).continuousAt.continuousWithinAt
    · intro x hx; exact (hc_deriv (nz x (interior_subset hx).2)).hasDerivWithinAt
    · intro x hx; exact (hc'_deriv (nz x (interior_subset hx).2)).hasDerivWithinAt
    · intro x hx
      have := interior_subset hx
      exact hc''_nonpos hs hs1 hm hk hε hu this.1 (by simpa [D0] using this.2)
  exact hconc.min_le_of_mem_Icc ⟨le_rfl, h0.trans h1⟩ ⟨h0.trans h1, le_rfl⟩ ⟨h0, h1⟩

end KeplerHand.Ch2C
