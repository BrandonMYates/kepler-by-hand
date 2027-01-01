module

public import KeplerHand.Contracts.VolGap

/-! Chapter 23, Section 2: at a fixed base circle the contribution of a side is concave in the
planar angle `α`, on each side of `x = 1.26`. -/

@[expose] public section

namespace KeplerHand.Vol
open Real

/-- the enclosures of the constants -/
structure KB : Prop where
  k1l : 1.28862138 < k₁
  k1u : k₁ < 1.28862139
  k2l : 0.06471751 < k₂
  k2u : k₂ < 0.06471752

theorem arctan_le_aux {z : ℝ} (hz : 0 ≤ z) :
    arctan z ≤ 2 * z / 3 + z / (3 * (1 + z ^ 2)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun z => 2 * z / 3 + z / (3 * (1 + z ^ 2)) - arctan z)
      (2 * x ^ 4 / (3 * (1 + x ^ 2) ^ 2)) x := by
    intro x
    have hp : (0:ℝ) < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt (fun z : ℝ => 3 * (1 + z ^ 2)) (3 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1).const_mul 3
    have := ((((hasDerivAt_id x).const_mul 2).div_const 3).add
      ((hasDerivAt_id x).div h1 (by positivity))).sub (hasDerivAt_arctan x)
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hm : MonotoneOn (fun z => 2 * z / 3 + z / (3 * (1 + z ^ 2)) - arctan z) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x _ => ?_)
    rw [(hd x).deriv]; positivity
  have := hm (Set.mem_Ici.2 le_rfl) hz hz
  simp at this
  linarith

/-- The side function at angle `α`; `m = 1` for `x ≤ 1.26`, `m = 0` beyond. -/
noncomputable def sideA (m r H α : ℝ) : ℝ :=
  r ^ 2 * (sin α * cos α) / 3
    - k₁ * (2 * arctan (r * cos α * H / ((r + r * sin α) * (√2 + r)))) / H
    + k₂ * (m * ((1.26 - r * sin α) / 0.26)) * arctan (H / (r * cos α)) / H

noncomputable def sideA' (m r H α : ℝ) : ℝ :=
  r ^ 2 * (cos α * cos α - sin α * sin α) / 3 + k₁ / (√2 + r * sin α)
    + k₂ * m * (-(r * cos α / 0.26) * (arctan (H / (r * cos α)) / H)
      + (1.26 - r * sin α) / 0.26 * (r * sin α / (2 - (r * sin α) ^ 2)))

noncomputable def sideA'' (m r H α : ℝ) : ℝ :=
  -(4 * r ^ 2 * (sin α * cos α) / 3) - k₁ * (r * cos α) / (√2 + r * sin α) ^ 2
    + k₂ * m * (r * sin α / 0.26 * (arctan (H / (r * cos α)) / H)
      - 2 * (r * cos α / 0.26) * (r * sin α / (2 - (r * sin α) ^ 2))
      + (1.26 - r * sin α) / 0.26 *
        (r * cos α * (2 + (r * sin α) ^ 2) / (2 - (r * sin α) ^ 2) ^ 2))

variable {m r H α : ℝ}

theorem omega_deriv (hr : 0 < r) (hH : 0 < H) (hH2 : H ^ 2 = 2 - r ^ 2) (hs : 0 < sin α) :
    HasDerivAt (fun α => 2 * arctan (r * cos α * H / ((r + r * sin α) * (√2 + r))))
      (-(H / (√2 + r * sin α))) α := by
  have hw : (0:ℝ) < √2 := by positivity
  have hw2 : √2 ^ 2 = 2 := by norm_num
  have hc2 : cos α ^ 2 = 1 - sin α ^ 2 := by rw [cos_sq']
  have h1 : HasDerivAt (fun α => r * cos α * H) (r * -sin α * H) α :=
    ((hasDerivAt_cos α).const_mul r).mul_const H
  have h2 : HasDerivAt (fun α => (r + r * sin α) * (√2 + r)) (r * cos α * (√2 + r)) α :=
    (((hasDerivAt_sin α).const_mul r).const_add r).mul_const _
  have hd : 0 < (r + r * sin α) * (√2 + r) := by positivity
  refine (((h1.div h2 hd.ne').arctan).const_mul 2).congr_deriv ?_
  have e1 : 1 + (r * cos α * H / ((r + r * sin α) * (√2 + r))) ^ 2
      = 2 * (√2 + r * sin α) / ((1 + sin α) * (√2 + r)) := by
    have : (r * cos α * H / ((r + r * sin α) * (√2 + r))) ^ 2
        = (1 - sin α ^ 2) * ((√2 - r) * (√2 + r)) / ((1 + sin α) * (√2 + r)) ^ 2 := by
      rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
      have : (r * cos α * H) ^ 2 = r ^ 2 * (1 - sin α ^ 2) * ((√2 - r) * (√2 + r)) := by
        rw [mul_pow, mul_pow, hc2, hH2]; linear_combination (-(r^2 * (1 - sin α ^2))) * hw2
      rw [this]; ring
    rw [this]
    field_simp
    ring
  have e2 : (r * -sin α * H * ((r + r * sin α) * (√2 + r)) -
      r * cos α * H * (r * cos α * (√2 + r))) / ((r + r * sin α) * (√2 + r)) ^ 2
      = -(H / ((1 + sin α) * (√2 + r))) := by
    rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(r ^ 2 * H * (√2 + r) ^ 2 * (1 + sin α))) * hc2
  simp only [Pi.div_apply]
  rw [e1, e2]
  field_simp

theorem theta_deriv (hr : 0 < r) (hH : 0 < H) (hH2 : H ^ 2 = 2 - r ^ 2) (hc : 0 < cos α) :
    HasDerivAt (fun α => arctan (H / (r * cos α)) / H)
      (r * sin α / (2 - (r * sin α) ^ 2)) α := by
  have hc2 : sin α ^ 2 = 1 - cos α ^ 2 := by rw [sin_sq]
  have h1 : HasDerivAt (fun α => r * cos α) (r * -sin α) α := (hasDerivAt_cos α).const_mul r
  have hq : 2 - (r * sin α) ^ 2 = (r * cos α) ^ 2 + H ^ 2 := by rw [mul_pow, hc2, hH2]; ring
  refine ((((hasDerivAt_const α H).div h1 (by positivity)).arctan).div_const H).congr_deriv ?_
  simp only [Pi.div_apply]
  rw [hq]
  field_simp
  ring

theorem sideA_deriv (hr : 0 < r) (hH : 0 < H) (hH2 : H ^ 2 = 2 - r ^ 2) (hs : 0 < sin α)
    (hc : 0 < cos α) : HasDerivAt (sideA m r H) (sideA' m r H α) α := by
  have h1 : HasDerivAt (fun α => r ^ 2 * (sin α * cos α) / 3)
      (r ^ 2 * (cos α * cos α - sin α * sin α) / 3) α :=
    ((((hasDerivAt_sin α).mul (hasDerivAt_cos α)).const_mul (r ^ 2)).div_const 3).congr_deriv
      (by ring)
  have h2 := ((omega_deriv hr hH hH2 hs).const_mul k₁).div_const H
  have h3 : HasDerivAt (fun α => k₂ * (m * ((1.26 - r * sin α) / 0.26)))
      (k₂ * (m * (-(r * cos α) / 0.26))) α :=
    ((((((hasDerivAt_sin α).const_mul r).const_sub 1.26).div_const 0.26).const_mul m).const_mul k₂)
  have h4 := h3.mul (theta_deriv hr hH hH2 hc)
  have h := (h1.sub h2).add h4
  have e : sideA m r H = ((fun α => r ^ 2 * (sin α * cos α) / 3) -
      (fun α => k₁ * (2 * arctan (r * cos α * H / ((r + r * sin α) * (√2 + r)))) / H)) +
      (fun α => k₂ * (m * ((1.26 - r * sin α) / 0.26))) * (fun α => arctan (H / (r * cos α)) / H) := by
    funext a; simp only [sideA, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  rw [e]
  refine h.congr_deriv ?_
  have hx : 0 < √2 + r * sin α := by positivity
  have : k₁ * -(H / (√2 + r * sin α)) / H = -(k₁ / (√2 + r * sin α)) := by field_simp
  rw [this]
  simp only [sideA']; ring

theorem sideA'_deriv (hr : 0 < r) (hH : 0 < H) (hH2 : H ^ 2 = 2 - r ^ 2) (hs : 0 < sin α)
    (hc : 0 < cos α) : HasDerivAt (sideA' m r H) (sideA'' m r H α) α := by
  have hq : 0 < 2 - (r * sin α) ^ 2 := by
    have : 2 - (r * sin α) ^ 2 = (r * cos α) ^ 2 + H ^ 2 := by rw [mul_pow, sin_sq, hH2]; ring
    rw [this]; positivity
  have hx : HasDerivAt (fun α => r * sin α) (r * cos α) α := (hasDerivAt_sin α).const_mul r
  have hy : HasDerivAt (fun α => r * cos α) (r * -sin α) α := (hasDerivAt_cos α).const_mul r
  have hW : 0 < √2 + r * sin α := by positivity
  have h1 : HasDerivAt (fun α => r ^ 2 * (cos α * cos α - sin α * sin α) / 3)
      (-(4 * r ^ 2 * (sin α * cos α) / 3)) α :=
    (((((hasDerivAt_cos α).mul (hasDerivAt_cos α)).sub
      ((hasDerivAt_sin α).mul (hasDerivAt_sin α))).const_mul (r ^ 2)).div_const 3).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun α => k₁ / (√2 + r * sin α))
      (-(k₁ * (r * cos α) / (√2 + r * sin α) ^ 2)) α :=
    ((hasDerivAt_const α k₁).div (hx.const_add _) hW.ne').congr_deriv (by ring)
  have h3 := ((hy.div_const 0.26).neg).mul (theta_deriv hr hH hH2 hc)
  have h4 : HasDerivAt (fun α => r * sin α / (2 - (r * sin α) ^ 2))
      (r * cos α * (2 + (r * sin α) ^ 2) / (2 - (r * sin α) ^ 2) ^ 2) α := by
    refine (hx.div ((hx.pow 2).const_sub 2) hq.ne').congr_deriv ?_
    simp only [Pi.pow_apply]; congr 1; push_cast; ring
  have h5 := ((hx.const_sub 1.26).div_const 0.26).mul h4
  have h := (h1.add h2).add ((h3.add h5).const_mul (k₂ * m))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_)).congr_deriv ?_
  · simp only [sideA', Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
  · simp only [sideA'', Pi.neg_apply]; ring

theorem sideA''_nonpos (hk : KB) (hr : 0 < r) (hH : 0 < H) (hH2 : H ^ 2 = 2 - r ^ 2)
    (hx1 : 1 ≤ r * sin α) (hc : 0 < cos α) (hrx : 4 ≤ r ^ 2 * (4 - (r * sin α) ^ 2))
    (hm : m = 0 ∨ m = 1 ∧ r * sin α ≤ 1.26) : sideA'' m r H α ≤ 0 := by
  have hs : 0 < sin α := by by_contra h; nlinarith
  set x := r * sin α with hx
  set y := r * cos α with hy
  have hy0 : 0 < y := by positivity
  have hqe : 2 - x ^ 2 = y ^ 2 + H ^ 2 := by rw [hx, hy, mul_pow, mul_pow, sin_sq, hH2]; ring
  set q := 2 - x ^ 2 with hq
  have hq0 : 0 < q := by rw [hqe]; positivity
  have hk1 : 0 < k₁ := by linarith [hk.k1l]
  have hk2 : 0 < k₂ := by linarith [hk.k2l]
  have e : sideA'' m r H α = y * (-(4 * x / 3) - k₁ / (√2 + x) ^ 2) + k₂ * m *
      (x / 0.26 * (arctan (H / y) / H) - 2 * (y / 0.26) * (x / q)
        + (1.26 - x) / 0.26 * (y * (2 + x ^ 2) / q ^ 2)) := by
    simp only [sideA'', ← hx, ← hy, ← hq]
    have : r ^ 2 * (sin α * cos α) = x * y := by rw [hx, hy]; ring
    rw [mul_assoc 4, this]; ring
  rw [e]
  rcases hm with rfl | ⟨rfl, hx2⟩
  · have : 0 ≤ k₁ / (√2 + x) ^ 2 := by positivity
    have : y * (-(4 * x / 3) - k₁ / (√2 + x) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hy0.le (by linarith)
    simpa using this
  · -- the arctangent
    have hT : arctan (H / y) / H ≤ y * (2 / (3 * y ^ 2) + 1 / (3 * q)) := by
      rw [div_le_iff₀ hH]
      refine (arctan_le_aux (by positivity)).trans (le_of_eq ?_)
      rw [hqe]; field_simp
    have hy2 : q ^ 2 ≤ y ^ 2 * (2 + q) := by
      have : y ^ 2 = r ^ 2 - x ^ 2 := by rw [hx, hy, mul_pow, mul_pow, sin_sq]; ring
      rw [this, hq]; nlinarith
    have hyi : 2 / (3 * y ^ 2) ≤ 2 * (2 + q) / (3 * q ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hpoly : x * (4 / 3 - q) + (1.26 - x) * (2 + x ^ 2) ≤ 5.8 * x * q ^ 2 := by
      have hq4 : (0.412 : ℝ) ≤ q := by rw [hq]; nlinarith
      rw [hq]
      nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx2),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx2)) (sub_nonneg.2 hx1),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx2)) (sub_nonneg.2 hx2),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx2)) (mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx2))]
    have hbr : x / 0.26 * (arctan (H / y) / H) - 2 * (y / 0.26) * (x / q)
        + (1.26 - x) / 0.26 * (y * (2 + x ^ 2) / q ^ 2) ≤ y * (5.8 * x / 0.26) := by
      have h1 : x / 0.26 * (arctan (H / y) / H) ≤
          x / 0.26 * (y * (2 * (2 + q) / (3 * q ^ 2) + 1 / (3 * q))) := by
        gcongr; refine hT.trans ?_; gcongr
      have h2 : x / 0.26 * (y * (2 * (2 + q) / (3 * q ^ 2) + 1 / (3 * q)))
          - 2 * (y / 0.26) * (x / q) + (1.26 - x) / 0.26 * (y * (2 + x ^ 2) / q ^ 2)
          = y / 0.26 * ((x * (4 / 3 - q) + (1.26 - x) * (2 + x ^ 2)) / q ^ 2) := by
        field_simp; ring
      have h3 : (x * (4 / 3 - q) + (1.26 - x) * (2 + x ^ 2)) / q ^ 2 ≤ 5.8 * x := by
        rw [div_le_iff₀ (by positivity)]; exact hpoly
      calc _ ≤ y / 0.26 * ((x * (4 / 3 - q) + (1.26 - x) * (2 + x ^ 2)) / q ^ 2) := by linarith
        _ ≤ y / 0.26 * (5.8 * x) := by gcongr
        _ = _ := by ring
    have hw : √2 < 1.4143 := by rw [sqrt_lt' (by norm_num)]; norm_num
    have hK : 0.178 ≤ k₁ / (√2 + x) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : (√2 + x) ^ 2 ≤ (2.6743 : ℝ) ^ 2 := by gcongr; linarith
      nlinarith [hk.k1l]
    have h5 : k₂ * 1 * (x / 0.26 * (arctan (H / y) / H) - 2 * (y / 0.26) * (x / q)
        + (1.26 - x) / 0.26 * (y * (2 + x ^ 2) / q ^ 2)) ≤ 0.0648 * (y * (5.8 * x / 0.26)) := by
      rw [mul_one]
      calc _ ≤ k₂ * (y * (5.8 * x / 0.26)) := by gcongr
        _ ≤ _ := by gcongr; linarith [hk.k2u]
    have h6 : y * (-(4 * x / 3) - k₁ / (√2 + x) ^ 2) + 0.0648 * (y * (5.8 * x / 0.26)) =
        y * (0.0648 * (5.8 * x / 0.26) - 4 * x / 3 - k₁ / (√2 + x) ^ 2) := by ring
    have h7 : 0.0648 * (5.8 * x / 0.26) - 4 * x / 3 - k₁ / (√2 + x) ^ 2 ≤ 0 := by
      have e1 : (0.0648:ℝ) * (5.8 * x / 0.26) = (0.0648 * 5.8 / 0.26) * x := by ring
      have e2 : (0.0648 * 5.8 / 0.26 : ℝ) * x ≤ 1.4456 * x := by gcongr; norm_num
      rw [e1]; linarith
    have := mul_nonpos_of_nonneg_of_nonpos hy0.le h7
    linarith

/-- Concavity on an interval of angles. -/
theorem sideA_concave (hk : KB) (hr : 0 < r) (hH : 0 < H) (hH2 : H ^ 2 = 2 - r ^ 2) {D : Set ℝ}
    (hD : Convex ℝ D) (h : ∀ α ∈ D, 1 ≤ r * sin α ∧ 0 < cos α ∧ 4 ≤ r ^ 2 * (4 - (r * sin α) ^ 2) ∧
      (m = 0 ∨ m = 1 ∧ r * sin α ≤ 1.26)) : ConcaveOn ℝ D (sideA m r H) := by
  have hs : ∀ α ∈ D, 0 < sin α := fun α hα => by
    have := (h α hα).1; by_contra hh; nlinarith
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := sideA' m r H) (f'' := sideA'' m r H) hD ?_ ?_ ?_ ?_
  · exact fun α hα => (sideA_deriv hr hH hH2 (hs α hα) (h α hα).2.1).continuousAt.continuousWithinAt
  · exact fun α hα => (sideA_deriv hr hH hH2 (hs α (interior_subset hα))
      (h α (interior_subset hα)).2.1).hasDerivWithinAt
  · exact fun α hα => (sideA'_deriv hr hH hH2 (hs α (interior_subset hα))
      (h α (interior_subset hα)).2.1).hasDerivWithinAt
  · intro α hα
    obtain ⟨h1, h2, h3, h4⟩ := h α (interior_subset hα)
    exact sideA''_nonpos hk hr hH hH2 h1 h2 h3 h4

end KeplerHand.Vol
