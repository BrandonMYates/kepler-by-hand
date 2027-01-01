module

public import KeplerHand.VolSector.LemmaPts

/-! Chapter 23, Section 3, Lemma (concave) and "No critical edge", as printed.

* `w_formula`, `dw_formula`: the displayed formulas for `w = h ∂G₀/∂z` and `(1/(xz)) ∂w/∂z`;
  `d2_angle`: `∂²G₀/∂t² = (h/4) ∂w/∂z`; `D_neg`: the right side is negative for `x, z` up to `√8`;
  `D_small`: it is below `-0.12` on `[2,u₊]²`; `w_bound`: the displayed bound on `w/x`.
* `lemma_concave`: the Lemma. **The corner.** At `x = z = √8` the height `h` is `0` and the
  tetrahedron is flat; Lean's `tt` and `G₀` take the value of `z/0 = 0` there, not the limit. So the
  first claim is stated for `Gc` and `tc`, which equal `G₀` and `tt` wherever `x² + z² < 16`
  (`Gc_eq`, `tc_eq`), that is everywhere on `[2,√8]²` except at that one point, where they are the
  limits `0` (`limit_corner`) and `π`. With this the first claim holds on the closed square.
* `no_critical_edge`: the printed values at pairs of endpoints. -/

@[expose] public section

namespace KeplerHand.Vol
open Filter Topology

/-! ### The formulas -/

/-- `w`, as displayed -/
noncomputable def wP (x z : ℝ) : ℝ :=
  x * (16 - x ^ 2 - 2 * z ^ 2) / 12 + x * cc 2 - 2 * cc x
    + x * z * (z * cc 2 - 2 * cc z) / (16 - z ^ 2) - (if z < 2.52 then mm * hh x z * tt z x else 0)
/-- `(1/(xz)) ∂w/∂z`, as displayed -/
noncomputable def DP (x z : ℝ) : ℝ :=
  -1 / 3 + if z < 2.52 then
    2 * al * (16 - 16 / z - z) / (16 - z ^ 2) ^ 2 + mm * tt z x / (x * hh x z) - 2 * mm / (16 - z ^ 2)
  else 2 * (16 * cc 2 - k₁ * (16 / z + z)) / (16 - z ^ 2) ^ 2

theorem wP_left {x z : ℝ} (h16 : 0 < 16 - z ^ 2) (h : z < 2.52) :
    wP x z = ww al mm (cc x) (cc 2) x z := by
  unfold wP ww; rw [if_pos h, cc_left h.le]; field_simp; ring
theorem wP_right {x z : ℝ} (h16 : 0 < 16 - z ^ 2) (h : 2.52 ≤ z) :
    wP x z = ww k₁ 0 (cc x) (cc 2) x z := by
  unfold wP ww; rw [if_neg (not_lt.2 h), cc_right h]; field_simp; ring
theorem DP_left {x z : ℝ} (hz : 0 < z) (h16 : 0 < 16 - z ^ 2) (h : z < 2.52) :
    DP x z = EE al mm (cc 2) x z := by
  rw [EE_left hz h16, DP, if_pos h]
  generalize mm * tt z x / (x * hh x z) = Q
  field_simp; ring
theorem DP_right {x z : ℝ} (hz : 0 < z) (h16 : 0 < 16 - z ^ 2) (h : 2.52 ≤ z) :
    DP x z = EE k₁ 0 (cc 2) x z := by
  rw [EE_right hz h16, DP, if_neg (not_lt.2 h)]
  field_simp; ring

theorem pos16 {x z : ℝ} (hx : 0 < x) (h : x ^ 2 + z ^ 2 < 16) : 0 < 16 - z ^ 2 := by
  nlinarith [sq_pos_of_pos hx]

/-- `h ∂G₀/∂z = w` -/
theorem w_formula {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : x ^ 2 + z ^ 2 < 16) (hP : z ≠ 2.52) :
    HasDerivAt (G₀ x) (wP x z / hh x z) z := by
  rcases lt_or_gt_of_ne hP with hl | hl
  · rw [wP_left (pos16 hx h) hl]
    exact (hasDeriv_GG _ _ _ _ h hx hz).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hl) fun y hy => G₀_left x (le_of_lt hy))
  · rw [wP_right (pos16 hx h) hl.le]
    exact (hasDeriv_GG _ _ _ _ h hx hz).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hl) fun y hy => G₀_right x (le_of_lt hy))

/-- `∂w/∂z = x z (...)` -/
theorem dw_formula {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : x ^ 2 + z ^ 2 < 16) (hP : z ≠ 2.52) :
    HasDerivAt (wP x) (x * z * DP x z) z := by
  have ho : ∀ᶠ y in 𝓝 z, x ^ 2 + y ^ 2 < 16 :=
    (by fun_prop : Continuous fun y : ℝ => x ^ 2 + y ^ 2).continuousAt.eventually_lt_const h
  rcases lt_or_gt_of_ne hP with hl | hl
  · rw [DP_left hz (pos16 hx h) hl]
    refine (hasDeriv_ww _ _ (cc x) _ h hx hz).congr_of_eventuallyEq ?_
    filter_upwards [ho, Iio_mem_nhds hl] with y h1 h2 using wP_left (pos16 hx h1) h2
  · rw [DP_right hz (pos16 hx h) hl.le]
    refine (hasDeriv_ww _ _ (cc x) _ h hx hz).congr_of_eventuallyEq ?_
    filter_upwards [ho, Ioi_mem_nhds hl] with y h1 h2 using wP_right (pos16 hx h1) (le_of_lt h2)

/-- "The right side is then negative on both squares" -/
theorem D_neg {x z : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ Real.sqrt 8) (hz : 2 ≤ z) (hz2 : z ≤ Real.sqrt 8) :
    DP x z < 0 := by
  have x8 : x ^ 2 ≤ 8 := by nlinarith [r8, Real.sqrt_nonneg 8]
  have z8 : z ^ 2 ≤ 8 := by nlinarith [r8, Real.sqrt_nonneg 8]
  have h16 : 0 < 16 - z ^ 2 := by linarith
  rcases lt_or_ge z 2.52 with h | h
  · rw [DP_left (by linarith) h16 h, EE_left (by linarith) h16]
    have := gl hz h.le; have := el hz h.le
    have h : (1.284 : ℝ) ≤ hh x z := Real.le_sqrt_of_sq_le (by nlinarith)
    have := vl hx (by norm_num) h (tt_lt_pi z x).le Real.pi_pos.le
    have := Real.pi_lt_d4
    have : 0.1244568 * Real.pi / (2 * 1.284) ≤ 0.1523 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  · have z0 : 0 < z := by linarith
    rw [DP_right z0 h16 h, EE_right z0 h16]
    suffices h : (32 * cc 2 * z - 2 * k₁ * (16 + z ^ 2)) / (z * (16 - z ^ 2) ^ 2) < 1 / 3 by linarith
    rw [div_lt_iff₀ (by positivity)]
    have := k₁_bd; have := cc2_bd
    have a1 : 32 * cc 2 * z ≤ 39.17 * z := by nlinarith
    have a2 : 2.577 * (16 + z ^ 2) ≤ 2 * k₁ * (16 + z ^ 2) := by nlinarith
    have hz3 : z ≤ 2.83 := by nlinarith
    have : 64 ≤ (16 - z ^ 2) ^ 2 := by nlinarith
    nlinarith

/-- "and below `-0.12` on the smaller one" -/
theorem D_small {x z : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 2.651) (hz : 2 ≤ z) (hz2 : z ≤ 2.651) :
    DP x z < -0.12 := by
  have h16 : 8.97 ≤ 16 - z ^ 2 := by nlinarith
  rcases lt_or_ge z 2.52 with h | h
  · rw [DP_left (by linarith) (by linarith) h, EE_left (by linarith) (by linarith)]
    have := gl hz h.le; have := el hz h.le
    have h' : (1.614 : ℝ) ≤ hh x z := Real.le_sqrt_of_sq_le (by nlinarith)
    have ht : tt z x ≤ 2.174 :=
      (tt_mono (by linarith) h.le (by linarith) hx2 (by norm_num)).trans tR.le
    have := vl hx (by norm_num) h' ht (by norm_num)
    norm_num at this ⊢; linarith
  · have z0 : 0 < z := by linarith
    rw [DP_right z0 (by linarith) h, EE_right z0 (by linarith)]
    suffices h : (32 * cc 2 * z - 2 * k₁ * (16 + z ^ 2)) / (z * (16 - z ^ 2) ^ 2) < 0.213 by
      norm_num at h ⊢; linarith
    have h17 : 0 < 16 - z ^ 2 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have := k₁_bd; have := cc2_bd
    have a1 : 32 * cc 2 * z ≤ 39.17 * z := by nlinarith
    have a2 : 2.577 * (16 + z ^ 2) ≤ 2 * k₁ * (16 + z ^ 2) := by nlinarith
    have : 80.4 ≤ (16 - z ^ 2) ^ 2 := by nlinarith
    nlinarith

/-- `w/x ≤ (h²-z²)/12 + 0.252 + 0.362 (z-2) < h²/12` -/
theorem w_bound {x z : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 2.651) (hz : 2 ≤ z) (hz2 : z ≤ 2.651) :
    wP x z / x ≤ (hh x z ^ 2 - z ^ 2) / 12 + 0.252 + 0.362 * (z - 2) ∧
    (hh x z ^ 2 - z ^ 2) / 12 + 0.252 + 0.362 * (z - 2) < hh x z ^ 2 / 12 := by
  have x0 : 0 < x := by linarith
  have h16 : 0 < 16 - z ^ 2 := by nlinarith
  have hs := hh_sq (x := x) (z := z) (by nlinarith)
  refine ⟨?_, by nlinarith [sq_nonneg (z - 2.172)]⟩
  have c := cc2_bd; have k := k₁_bd
  have t0 : 0 ≤ (if z < 2.52 then mm * hh x z * tt z x else 0) := by
    split_ifs
    · exact mul_nonneg (mul_nonneg (by linarith [mm_bd]) (Real.sqrt_nonneg _))
        (tt_nonneg (by linarith))
    · exact le_rfl
  have cz : cc 2 ≤ cc z := by
    rcases le_total z 2.52 with h | h
    · rw [cc2, cc_left h]; nlinarith [mm_bd]
    · rw [cc_right h]; linarith
  have a1 : z * (z * cc 2 - 2 * cc z) / (16 - z ^ 2) ≤ 0.362 * (z - 2) := by
    rw [div_le_iff₀ h16]
    have h1 : cc 2 * z ≤ 0.362 * (16 - z ^ 2) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ z - 2)
    nlinarith
  have a3 : (0.48607 : ℝ) ≤ k₁ / 2.651 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have a4 : 0.48607 * x ≤ cc x :=
    (mul_le_mul_of_nonneg_right a3 x0.le).trans (cc_ratio hx hx2)
  have e : x * z * (z * cc 2 - 2 * cc z) / (16 - z ^ 2)
      = x * (z * (z * cc 2 - 2 * cc z) / (16 - z ^ 2)) := by ring
  have a5 := mul_le_mul_of_nonneg_left a1 x0.le
  rw [div_le_iff₀ x0, wP, e, hs]
  nlinarith

/-! ### The corner -/

/-- The formula for `G₀` when both lengths are at least `P`, without a division by `h`. -/
theorem G₀_far {x b : ℝ} (hx : 2.52 ≤ x) (hb : 2.52 ≤ b) (h : x ^ 2 + b ^ 2 < 16) :
    G₀ x b = x * b * hh x b / 12
      + 2 * k₁ * (Real.arctan (hh x b / b) + Real.arctan (hh x b / x))
      - 4 * cc 2 * Real.arctan (4 * hh x b / (x * b)) := by
  have hp := hh_pos h
  have i1 := Real.arctan_inv_of_pos (div_pos hp (by linarith : 0 < b))
  have i2 := Real.arctan_inv_of_pos (div_pos hp (by linarith : 0 < x))
  rw [inv_div] at i1 i2
  have c1 : cc x = k₁ := by rw [cc_right hx]; ring
  have c2 : cc b = k₁ := by rw [cc_right hb]; ring
  unfold G₀ tt
  rw [hh_comm b x, i1, i2, c1, c2]; ring

/-- "zero ... in the limit `(√8,√8)`" -/
theorem limit_corner : Tendsto (fun p : ℝ × ℝ => G₀ p.1 p.2)
    (𝓝 (Real.sqrt 8, Real.sqrt 8) ⊓ 𝓟 {p | p.1 ^ 2 + p.2 ^ 2 < 16}) (𝓝 0) := by
  have slo := r8_lo
  have s0 : Real.sqrt 8 ≠ 0 := by linarith
  let R : ℝ × ℝ → ℝ := fun p => p.1 * p.2 * hh p.1 p.2 / 12
      + 2 * k₁ * (Real.arctan (hh p.1 p.2 / p.2) + Real.arctan (hh p.1 p.2 / p.1))
      - 4 * cc 2 * Real.arctan (4 * hh p.1 p.2 / (p.1 * p.2))
  have hc : Continuous fun p : ℝ × ℝ => hh p.1 p.2 := by unfold hh; fun_prop
  have h0 : hh (Real.sqrt 8) (Real.sqrt 8) = 0 := by unfold hh; rw [r8]; norm_num
  have hcR : ContinuousAt R (Real.sqrt 8, Real.sqrt 8) := by
    have a1 : ContinuousAt (fun p : ℝ × ℝ => hh p.1 p.2 / p.2) (Real.sqrt 8, Real.sqrt 8) :=
      hc.continuousAt.div continuousAt_snd s0
    have a2 : ContinuousAt (fun p : ℝ × ℝ => hh p.1 p.2 / p.1) (Real.sqrt 8, Real.sqrt 8) :=
      hc.continuousAt.div continuousAt_fst s0
    have a3 : ContinuousAt (fun p : ℝ × ℝ => 4 * hh p.1 p.2 / (p.1 * p.2))
        (Real.sqrt 8, Real.sqrt 8) :=
      (hc.continuousAt.const_mul 4).div (continuousAt_fst.mul continuousAt_snd) (mul_ne_zero s0 s0)
    exact ((((continuousAt_fst.mul continuousAt_snd).mul hc.continuousAt).div_const 12).add
      (((Real.continuous_arctan.continuousAt.comp a1).add
        (Real.continuous_arctan.continuousAt.comp a2)).const_mul (2 * k₁))).sub
      ((Real.continuous_arctan.continuousAt.comp a3).const_mul (4 * cc 2))
  have R0 : R (Real.sqrt 8, Real.sqrt 8) = 0 := by simp only [R, h0]; simp
  have ht : Tendsto R (𝓝 (Real.sqrt 8, Real.sqrt 8)) (𝓝 0) := R0 ▸ hcR.tendsto
  refine (ht.mono_left inf_le_left).congr' ?_
  have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (Real.sqrt 8, Real.sqrt 8), 2.52 < p.1 :=
    continuousAt_fst.eventually_const_lt (by linarith)
  have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (Real.sqrt 8, Real.sqrt 8), 2.52 < p.2 :=
    continuousAt_snd.eventually_const_lt (by linarith)
  filter_upwards [inf_le_left (α := Filter (ℝ × ℝ)) e1, inf_le_left (α := Filter (ℝ × ℝ)) e2,
    mem_inf_of_right (mem_principal_self _)] with p h1 h2 h3
  exact (G₀_far h1.le h2.le h3).symm

/-- `G₀`, with its limit `0` at the corner `(√8,√8)` -/
noncomputable def Gc (x z : ℝ) : ℝ := if x ^ 2 + z ^ 2 < 16 then G₀ x z else 0
/-- `t(x,z)`, with its limit `π` at the corner -/
noncomputable def tc (x z : ℝ) : ℝ := if x ^ 2 + z ^ 2 < 16 then tt x z else Real.pi
theorem Gc_eq {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) : Gc x z = G₀ x z := if_pos h
theorem tc_eq {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) : tc x z = tt x z := if_pos h
theorem Gc_comm (x z : ℝ) : Gc x z = Gc z x := by
  unfold Gc; rw [add_comm (x ^ 2), G₀_comm]

theorem Gc_limit : Tendsto (fun p : ℝ × ℝ => Gc p.1 p.2) (𝓝 (Real.sqrt 8, Real.sqrt 8)) (𝓝 0) :=
  Tendsto.if limit_corner tendsto_const_nhds

/-! ### The angle as the variable -/

/-- `z` as a function of the angle `t = t(x,z)`: `z = √(16-x²) sin (t/2)` -/
noncomputable def zz (x t : ℝ) : ℝ := Real.sqrt (16 - x ^ 2) * Real.sin (t / 2)

theorem hh_zz {x t : ℝ} (hx : x ^ 2 ≤ 16) (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    hh x (zz x t) = Real.sqrt (16 - x ^ 2) * Real.cos (t / 2) := by
  have c : 0 ≤ Real.cos (t / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have r := Real.sq_sqrt (by linarith : 0 ≤ 16 - x ^ 2)
  unfold hh zz
  rw [show 16 - x ^ 2 - (Real.sqrt (16 - x ^ 2) * Real.sin (t / 2)) ^ 2
      = (Real.sqrt (16 - x ^ 2) * Real.cos (t / 2)) ^ 2 by
    rw [mul_pow, mul_pow, r, Real.sin_sq]; ring]
  exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) c)

theorem hasDeriv_zz {x t : ℝ} (hx : x ^ 2 ≤ 16) (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    HasDerivAt (zz x) (hh x (zz x t) / 2) t := by
  rw [hh_zz hx h0 h1]
  refine ((((hasDerivAt_id t).div_const 2).sin).const_mul (Real.sqrt (16 - x ^ 2))).congr_deriv ?_
  simp only [id]; ring

theorem zz_tt {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) : zz x (tt x z) = z := by
  have hp := hh_pos h
  have hs := hh_sq h.le
  have e : Real.sqrt (1 + (z / hh x z) ^ 2) = Real.sqrt (16 - x ^ 2) / hh x z := by
    rw [show 1 + (z / hh x z) ^ 2 = (16 - x ^ 2) / hh x z ^ 2 by
      field_simp; linarith, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le]
  have q : 0 < Real.sqrt (16 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg z])
  unfold zz tt
  rw [mul_div_cancel_left₀ _ (by norm_num), Real.sin_arctan, e]
  field_simp

/-- `zz x` inverts `tc x`: the variable `t` really is the angle `t(x,z)`. -/
theorem zz_tc {x z : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ Real.sqrt 8) (hz : 2 ≤ z) (hz2 : z ≤ Real.sqrt 8) :
    zz x (tc x z) = z := by
  have x8 : x ^ 2 ≤ 8 := by nlinarith [r8, Real.sqrt_nonneg 8]
  by_cases h : x ^ 2 + z ^ 2 < 16
  · rw [tc_eq h, zz_tt h]
  · have ez : z = Real.sqrt 8 := le_antisymm hz2 (Real.sqrt_le_iff.2 ⟨by linarith, by linarith⟩)
    have ex : x ^ 2 = 8 := by
      have : z ^ 2 = 8 := by rw [ez, r8]
      linarith
    rw [tc, if_neg h, zz, Real.sin_pi_div_two, ex, ez]; norm_num

theorem tc_mem {x z : ℝ} (hz : 0 ≤ z) : 0 ≤ tc x z ∧ tc x z ≤ Real.pi := by
  unfold tc; split_ifs
  · exact ⟨tt_nonneg hz, (tt_lt_pi _ _).le⟩
  · exact ⟨Real.pi_pos.le, le_rfl⟩

theorem zz_lt {x s t : ℝ} (hx : x ^ 2 < 16) (h0 : 0 ≤ s) (h : s < t) (h1 : t ≤ Real.pi) :
    zz x s < zz x t := by
  unfold zz
  refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.2 (by linarith))
  exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
theorem zz_le {x s t : ℝ} (hx : x ^ 2 < 16) (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ Real.pi) :
    zz x s ≤ zz x t := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (zz_lt hx h0 h h1).le

/-- `∂²G₀/∂t² = (h/4) ∂w/∂z` : first `∂G₀/∂t = w/2`, then `∂(w/2)/∂t`. -/
theorem d2_angle {x t : ℝ} (hx : 2 ≤ x) (hx2 : x ^ 2 ≤ 8) (h0 : 0 ≤ t) (h1 : t ≤ Real.pi)
    (hz : 0 < zz x t) (h : x ^ 2 + zz x t ^ 2 < 16) (hP : zz x t ≠ 2.52) :
    HasDerivAt (fun t => G₀ x (zz x t)) (wP x (zz x t) / 2) t ∧
    HasDerivAt (fun t => wP x (zz x t) / 2)
      (hh x (zz x t) / 4 * (x * zz x t * DP x (zz x t))) t := by
  have x0 : 0 < x := by linarith
  have hp := (hh_pos h).ne'
  have dz := hasDeriv_zz (x := x) (by linarith) h0 h1
  constructor
  · refine ((w_formula x0 hz h hP).comp t dz).congr_deriv ?_
    field_simp
  · refine (((dw_formula x0 hz h hP).comp t dz).div_const 2).congr_deriv ?_
    ring

/-- One side of `P`, first claim. -/
theorem concave_angle {A B x a b : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ Real.sqrt 8) (ha : 2 ≤ a)
    (hab : a < b) (hb : b ≤ Real.sqrt 8) (hP : ∀ z ∈ Set.Ioo a b, z ≠ 2.52)
    (hG : ∀ z ∈ Set.Icc a b, G₀ x z = GG A B (cc x) (cc 2) x z) :
    ConcaveOn ℝ (Set.Icc (tc x a) (tc x b)) (fun t => Gc x (zz x t)) := by
  have x0 : 0 < x := by linarith
  have x8 : x ^ 2 ≤ 8 := by nlinarith [r8, Real.sqrt_nonneg 8]
  have ma := zz_tc hx hx2 ha (hab.le.trans hb)
  have mb := zz_tc hx hx2 (ha.trans hab.le) hb
  have a0 := (tc_mem (x := x) (by linarith : 0 ≤ a)).1
  have b1 := (tc_mem (x := x) (by linarith : 0 ≤ b)).2
  have hI : ∀ t ∈ Set.Icc (tc x a) (tc x b), zz x t ∈ Set.Icc a b := fun t ht => by
    have h1 := zz_le (x := x) (by linarith) a0 ht.1 (ht.2.trans b1)
    have h2 := zz_le (x := x) (by linarith) (a0.trans ht.1) ht.2 b1
    rw [ma] at h1; rw [mb] at h2; exact ⟨h1, h2⟩
  have hO : ∀ t ∈ Set.Ioo (tc x a) (tc x b), zz x t ∈ Set.Ioo a b := fun t ht => by
    have h1 := zz_lt (x := x) (by linarith) a0 ht.1 (ht.2.le.trans b1)
    have h2 := zz_lt (x := x) (by linarith) (a0.trans ht.1.le) ht.2 b1
    rw [ma] at h1; rw [mb] at h2; exact ⟨h1, h2⟩
  have dom : ∀ z ∈ Set.Ioo a b, x ^ 2 + z ^ 2 < 16 := fun z hz => by
    have := sq8 (by linarith [hz.1]) (hz.2.trans_le hb); linarith
  have czz : Continuous (zz x) := by unfold zz; fun_prop
  -- continuity up to the ends, the corner included
  have hcG : ContinuousOn (Gc x) (Set.Icc a b) := by
    intro z hz
    by_cases h : x ^ 2 + z ^ 2 < 16
    · have ho : ∀ᶠ y in 𝓝[Set.Icc a b] z, x ^ 2 + y ^ 2 < 16 := nhdsWithin_le_nhds
        ((by fun_prop : Continuous fun y : ℝ => x ^ 2 + y ^ 2).continuousAt.eventually_lt_const h)
      refine ((hasDeriv_GG A B (cc x) (cc 2) h x0
        (by linarith [hz.1])).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
        (by rw [Gc_eq h, hG z hz])
      filter_upwards [ho, self_mem_nhdsWithin] with y h1 h2
      rw [Gc_eq h1, hG y h2]
    · have ez : z = Real.sqrt 8 := le_antisymm (hz.2.trans hb)
        (Real.sqrt_le_iff.2 ⟨by linarith [hz.1], by linarith⟩)
      have ex : x = Real.sqrt 8 := le_antisymm hx2
        (Real.sqrt_le_iff.2 ⟨by linarith, by rw [ez, r8] at h; linarith⟩)
      subst ez
      have v : Gc x (Real.sqrt 8) = 0 := if_neg h
      have t := Gc_limit.comp (((Continuous.prodMk continuous_const continuous_id).tendsto
        (Real.sqrt 8) : Tendsto (fun y : ℝ => (Real.sqrt 8, y)) _ _))
      rw [ContinuousWithinAt, v]
      rw [ex]
      exact t.mono_left nhdsWithin_le_nhds
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun t => wP x (zz x t) / 2)
    (f'' := fun t => hh x (zz x t) / 4 * (x * zz x t * DP x (zz x t)))
    (hcG.comp czz.continuousOn hI) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) <;>
    rw [interior_Icc] at ht
  · have hz := hO t ht
    refine HasDerivAt.hasDerivWithinAt ?_
    refine (d2_angle hx x8 (a0.trans ht.1.le) (ht.2.le.trans b1) (by linarith [hz.1])
      (dom _ hz) (hP _ hz)).1.congr_of_eventuallyEq ?_
    filter_upwards [czz.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hz.1 hz.2)] with s hs
    exact Gc_eq (dom _ hs)
  · have hz := hO t ht
    exact (d2_angle hx x8 (a0.trans ht.1.le) (ht.2.le.trans b1) (by linarith [hz.1])
      (dom _ hz) (hP _ hz)).2.hasDerivWithinAt
  · have hz := hO t ht
    have := D_neg hx hx2 (ha.trans hz.1.le) (hz.2.le.trans hb)
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg x0.le (by linarith [hz.1])) this.le)

/-- **Lemma (concave).** First claim, on the closed square `[2,√8]²`: at fixed `x`, `G₀` is concave
as a function of the angle `t = t(x,z)` on each side of `z = P`, and the same with `x` and `z`
exchanged. Second claim: concavity in the length on `[2,u₊]²`. -/
theorem lemma_concave :
    (∀ x ∈ Set.Icc 2 (Real.sqrt 8),
      ConcaveOn ℝ (Set.Icc (tc x 2) (tc x 2.52)) (fun t => Gc x (zz x t)) ∧
      ConcaveOn ℝ (Set.Icc (tc x 2.52) (tc x (Real.sqrt 8))) (fun t => Gc x (zz x t)) ∧
      ConcaveOn ℝ (Set.Icc (tc x 2) (tc x 2.52)) (fun t => Gc (zz x t) x) ∧
      ConcaveOn ℝ (Set.Icc (tc x 2.52) (tc x (Real.sqrt 8))) (fun t => Gc (zz x t) x) ∧
      ∀ z ∈ Set.Icc 2 (Real.sqrt 8), zz x (tc x z) = z) ∧
    G₀Concave := by
  refine ⟨fun x hx => ?_, g₀Concave⟩
  have slo := r8_lo
  have l := concave_angle hx.1 hx.2 le_rfl (by norm_num : (2:ℝ) < 2.52) (by linarith)
    (fun z hz => hz.2.ne) (fun z hz => G₀_left x hz.2)
  have r := concave_angle hx.1 hx.2 (by norm_num) (by linarith : (2.52:ℝ) < Real.sqrt 8) le_rfl
    (fun z hz => hz.1.ne') (fun z hz => G₀_right x hz.1)
  refine ⟨l, r, ?_, ?_, fun z hz => zz_tc hx.1 hx.2 hz.1 hz.2⟩
  · simpa only [Gc_comm x] using l
  · simpa only [Gc_comm x] using r

/-! ### No critical edge -/

/-- The printed values at the pairs of endpoints of `[2,ℓ₊] ∪ [u₋,√8]`, `ℓ₊ = 2.464`,
`u₋ = 2.6508`. The other order of a pair follows from `G₀_comm`. -/
theorem no_critical_edge :
    G₀ 2 2 = 0 ∧ G₀ 2 (Real.sqrt 8) = 0 ∧
    Tendsto (fun p : ℝ × ℝ => G₀ p.1 p.2)
      (𝓝 (Real.sqrt 8, Real.sqrt 8) ⊓ 𝓟 {p | p.1 ^ 2 + p.2 ^ 2 < 16}) (𝓝 0) ∧
    5 * 10 ^ (-5 : ℤ) < G₀ 2 2.464 ∧ 2 * 10 ^ (-6 : ℤ) < G₀ 2 2.6508 ∧
    0.018 < G₀ 2.464 2.464 ∧ 0.018 < G₀ 2.464 2.6508 ∧ 0.018 < G₀ 2.464 (Real.sqrt 8) ∧
    0.018 < G₀ 2.6508 2.6508 ∧ 0.018 < G₀ 2.6508 (Real.sqrt 8) := by
  refine ⟨G22, by rw [G₀_comm]; exact Gr2, limit_corner, ?_, ?_, Printed.g_LL, Printed.g_Lv,
    Printed.g_Lr, Printed.g_vv, Printed.g_vr⟩
  · have := Printed.g_2L; norm_num at this ⊢; linarith
  · have := Printed.g_2v; norm_num at this ⊢; linarith

end KeplerHand.Vol
