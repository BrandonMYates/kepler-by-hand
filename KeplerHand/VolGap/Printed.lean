module

public import KeplerHand.VolGap

/-! Chapter 23, Section 2: printed values that `VolGap.lean` uses only in a weaker or combined form:
`p_ℓ(r) ≥ p_ℓ(r_ℓ) > .02079 > .02063 > p_1(r) ≥ p_1(r_ℓ) > .0003`, and the three values of `G_* - ρψ`. -/

@[expose] public section

namespace KeplerHand.Vol
open Real

theorem sideP_l_rl : 0.02079 < sideP (Lfun 1.2315) rl 1.2315 := by
  unfold sideP gapOmega gapAng rl Lfun; num_bound
theorem sideP_one_rl : 0.0003 < sideP (Lfun 1) rl 1 := by
  unfold sideP gapOmega gapAng rl Lfun; num_bound

/-- `p_1(r) < .02063` for every `r < √2`: the value grows to its limit at `√2`. -/
theorem sideP_one_lt {r : ℝ} (h1 : 1.269 ≤ r) (h2 : r ^ 2 < 2) : sideP (Lfun 1) r 1 < 0.02063 := by
  -- an upper bound, continuous up to `√2`
  let g : ℝ → ℝ := fun s => √(s ^ 2 - 1) / 3
    - k₁ * (2 * (√(s ^ 2 - 1) / ((s + 1) * (√2 + s)) /
        (1 + (√(s ^ 2 - 1) * √(2 - s ^ 2) / ((s + 1) * (√2 + s))) ^ 2)))
    + k₂ * (1 / √(s ^ 2 - 1))
  have hw := lt_sqrt_of_sq_lt h2
  have hle : ∀ s ∈ Set.Ico r √2, sideP (Lfun 1) r 1 ≤ g s := by
    intro s hs
    have hs2 : s ^ 2 < 2 := by
      have := hs.2; have h0 : 0 ≤ s := by linarith [hs.1]
      rw [← sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]; gcongr
    refine (sideP_mono le_rfl ⟨h1, by linarith, hw⟩ ⟨h1.trans hs.1, by linarith [hs.1], hs.2⟩ hs.1).trans ?_
    have s1 : 1 < s := by linarith [hs.1]
    have H0 : 0 < √(2 - s ^ 2) := sqrt_pos.2 (by linarith)
    have y0 : 0 < √(s ^ 2 - 1) := sqrt_pos.2 (by nlinarith)
    have L1 : Lfun 1 = 1 := by unfold Lfun; norm_num
    have hk1 : 0 < k₁ := by linarith [kb.k1l]
    have hk2 : 0 < k₂ := by linarith [kb.k2l]
    have a1 := le_arctan_aux (z := √(s ^ 2 - 1) * √(2 - s ^ 2) / ((s + 1) * (√2 + s)))
      (by positivity)
    have a2 := (arctan_lt_self (x := √(2 - s ^ 2) / √(s ^ 2 - 1)) (by positivity)).le
    have b1 : 2 * (√(s ^ 2 - 1) / ((s + 1) * (√2 + s)) /
        (1 + (√(s ^ 2 - 1) * √(2 - s ^ 2) / ((s + 1) * (√2 + s))) ^ 2)) ≤
        gapOmega s 1 / √(2 - s ^ 2) := by
      rw [le_div_iff₀ H0]
      unfold gapOmega
      rw [one_pow]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a1 two_pos.le)
      ring
    have b2 : gapAng s 1 / √(2 - s ^ 2) ≤ 1 / √(s ^ 2 - 1) := by
      rw [div_le_iff₀ H0]
      unfold gapAng
      rw [one_pow]
      refine a2.trans (le_of_eq ?_)
      ring
    unfold sideP
    simp only [g, L1, one_pow, one_mul, mul_one]
    have := mul_le_mul_of_nonneg_left b1 hk1.le
    have := mul_le_mul_of_nonneg_left b2 hk2.le
    linarith
  have hc : ContinuousAt g √2 := by
    have hw2 : √2 ^ 2 = 2 := by norm_num
    have hw0 : (0:ℝ) < √2 := by positivity
    have n1 : (√2 + 1) * (√2 + √2) ≠ 0 := by positivity
    have n2 : √(√2 ^ 2 - 1) ≠ 0 := by rw [hw2]; norm_num
    have n3 : 1 + (√(√2 ^ 2 - 1) * √(2 - √2 ^ 2) / ((√2 + 1) * (√2 + √2))) ^ 2 ≠ 0 := by positivity
    have c1 : ContinuousAt (fun s : ℝ => √(s ^ 2 - 1)) √2 := by fun_prop
    have c2 : ContinuousAt (fun s : ℝ => √(2 - s ^ 2)) √2 := by fun_prop
    have c3 : ContinuousAt (fun s : ℝ => (s + 1) * (√2 + s)) √2 := by fun_prop
    exact ((c1.div_const 3).sub (((((c1.div c3 n1).div
      (((c1.mul c2).div c3 n1).pow 2 |>.const_add 1) n3)).const_mul 2).const_mul k₁)).add
      ((continuousAt_const.div c1 n2).const_mul k₂)
  have hlim : Filter.Tendsto g (nhdsWithin √2 (Set.Iio √2)) (nhds (g √2)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have h5 : sideP (Lfun 1) r 1 ≤ g √2 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ico_mem_nhdsLT hw] with s hs using hle s hs
  have h6 : g √2 < 0.02063 := by
    have hw2 : √2 ^ 2 = 2 := by norm_num
    have hwl : 1.41421356 < √2 := by num_bound
    simp only [g, hw2]
    norm_num
    num_bound
  exact h5.trans_lt h6

/-- The displayed chain. -/
theorem printed_chain {r : ℝ} (h1 : rl ≤ r) (h2 : r ^ 2 < 2) :
    sideP (Lfun 1.2315) rl 1.2315 ≤ sideP (Lfun 1.2315) r 1.2315 ∧
    0.02079 < sideP (Lfun 1.2315) rl 1.2315 ∧ sideP (Lfun 1) r 1 < 0.02063 ∧
    sideP (Lfun 1) rl 1 ≤ sideP (Lfun 1) r 1 ∧ 0.0003 < sideP (Lfun 1) rl 1 := by
  have hr := rl_num.1
  have hw := lt_sqrt_of_sq_lt h2
  exact ⟨sideP_mono (by norm_num) ⟨by simp only [Set.mem_Ici]; linarith, by linarith, by linarith⟩
      ⟨by simp only [Set.mem_Ici]; linarith, by linarith, hw⟩ h1, sideP_l_rl,
    sideP_one_lt (by linarith) h2,
    sideP_mono le_rfl ⟨by simp only [Set.mem_Ici]; linarith, by linarith, by linarith⟩
      ⟨by simp only [Set.mem_Ici]; linarith, by linarith, hw⟩ h1, sideP_one_rl⟩

/-! ### Two contacts: the printed derivative bounds and end values -/

/-! The printed derivative bounds -3.06, -2.4, 1.14, 1.15, 1.31 are in `Star.lean`, where they are used. -/

/-- `G_* - ρψ` at `ℓ`, `1.26` and `u` -/
theorem star_ends : 0.0042 < star (Lfun 1.2315) 1.2315 - 0.00815 * psi 1.2315 ∧
    0.00003 < star (Lfun 1.26) 1.26 - 0.00815 * psi 1.26 ∧
    0.0037 < star (Lfun 1.3254) 1.3254 - 0.00815 * psi 1.3254 := by
  unfold star omS omL thS psi Lfun
  refine ⟨?_, ?_, ?_⟩ <;> num_bound

end KeplerHand.Vol
