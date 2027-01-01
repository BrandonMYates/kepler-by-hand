module

public import KeplerHand.VolSector.Flat

/-! Chapter 23, sections 3 and 4: the printed values, at the paper's rounded lengths
`ℓ₋ = 2.463, ℓ₊ = 2.464, P = 2.52, u₋ = 2.6508, u₊ = 2.651`. Letters in names: `l = ℓ₋`, `L = ℓ₊`,
`P`, `v = u₋`, `u = u₊`, `r = √8`, `m = 2.18`.
* `g_*`: "No critical edge", and the six points of "Sectors S" (`> 0.0172`);
* `c_*`: "At `x = ℓ₋,P,u₊` and `z = 2.18, ℓ₊` ... exceeds this bound by more than `0.017`";
* `h_*`: the nine points of "Sectors H", both bounds at once;
* `t_*`, `l_*`, `s_*`: the angles, the comparison at `u₊` for `j = -1/30`, the slopes of `G₁`. -/

@[expose] public section

namespace KeplerHand.Vol.Printed
open Ex

theorem g_2L : (0.00005:ℝ) < G₀ 2 2.464 := by
  have := Ex.pos (e := .sub (GE (.rat 2 1) (.rat 2464 1000)) (.rat (1) 20000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_2v : (0.000002:ℝ) < G₀ 2 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 2 1) (.rat 26508 10000)) (.rat (1) 500000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_LL : (0.018:ℝ) < G₀ 2.464 2.464 := by
  have := Ex.pos (e := .sub (GE (.rat 2464 1000) (.rat 2464 1000)) (.rat (9) 500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_Lv : (0.018:ℝ) < G₀ 2.464 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 2464 1000) (.rat 26508 10000)) (.rat (9) 500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_Lr : (0.018:ℝ) < G₀ 2.464 (Real.sqrt 8) := by
  have := Ex.pos (e := .sub (GE (.rat 2464 1000) (.sqrt (.rat 8 1))) (.rat (9) 500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_vv : (0.018:ℝ) < G₀ 2.6508 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 26508 10000) (.rat 26508 10000)) (.rat (9) 500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_vr : (0.018:ℝ) < G₀ 2.6508 (Real.sqrt 8) := by
  have := Ex.pos (e := .sub (GE (.rat 26508 10000) (.sqrt (.rat 8 1))) (.rat (9) 500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_lv : (0.0172:ℝ) < G₀ 2.463 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 2463 1000) (.rat 26508 10000)) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_lr : (0.0172:ℝ) < G₀ 2.463 (Real.sqrt 8) := by
  have := Ex.pos (e := .sub (GE (.rat 2463 1000) (.sqrt (.rat 8 1))) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_Pv : (0.0172:ℝ) < G₀ 2.52 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.rat 26508 10000)) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_Pr : (0.0172:ℝ) < G₀ 2.52 (Real.sqrt 8) := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.sqrt (.rat 8 1))) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_uv : (0.0172:ℝ) < G₀ 2.651 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 2651 1000) (.rat 26508 10000)) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_ur : (0.0172:ℝ) < G₀ 2.651 (Real.sqrt 8) := by
  have := Ex.pos (e := .sub (GE (.rat 2651 1000) (.sqrt (.rat 8 1))) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_lm : (149/6250) < G₀ 2.463 2.18 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 2463 1000) (.rat 218 100)) (GE (.rat 2 1) (.rat 252 100))) (.rat (149) 6250)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_lL : (149/6250) < G₀ 2.463 2.464 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 2463 1000) (.rat 2464 1000)) (GE (.rat 2 1) (.rat 252 100))) (.rat (149) 6250)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_Pm : (17/1000) < G₀ 2.52 2.18 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 252 100) (.rat 218 100)) (GE (.rat 2 1) (.rat 252 100))) (.rat (17) 1000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_PL : (17/1000) < G₀ 2.52 2.464 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 252 100) (.rat 2464 1000)) (GE (.rat 2 1) (.rat 252 100))) (.rat (17) 1000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_um : (2617/100000) < G₀ 2.651 2.18 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 2651 1000) (.rat 218 100)) (GE (.rat 2 1) (.rat 252 100))) (.rat (2617) 100000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_uL : (2617/100000) < G₀ 2.651 2.464 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 2651 1000) (.rat 2464 1000)) (GE (.rat 2 1) (.rat 252 100))) (.rat (2617) 100000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_ll : (784100881/59405000000 : ℝ) < G₀ 2.463 2.463 := by
  have := Ex.pos (e := .sub (GE (.rat 2463 1000) (.rat 2463 1000)) (.rat (784100881) 59405000000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_lP : (614796631/59405000000 : ℝ) < G₀ 2.463 2.52 := by
  have := Ex.pos (e := .sub (GE (.rat 2463 1000) (.rat 252 100)) (.rat (614796631) 59405000000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_lu : (520342681/59405000000 : ℝ) < G₀ 2.463 2.651 := by
  have := Ex.pos (e := .sub (GE (.rat 2463 1000) (.rat 2651 1000)) (.rat (520342681) 59405000000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_Pl : (47951/5000000 : ℝ) < G₀ 2.52 2.463 := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.rat 2463 1000)) (.rat (47951) 5000000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_PP : (34301/5000000 : ℝ) < G₀ 2.52 2.52 := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.rat 252 100)) (.rat (34301) 5000000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_Pu : (34301/5000000 : ℝ) < G₀ 2.52 2.651 := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.rat 2651 1000)) (.rat (34301) 5000000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_ul : (9030584129/534645000000 : ℝ) < G₀ 2.651 2.463 := by
  have := Ex.pos (e := .sub (GE (.rat 2651 1000) (.rat 2463 1000)) (.rat (9030584129) 534645000000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_uP : (9030584129/534645000000 : ℝ) < G₀ 2.651 2.52 := by
  have := Ex.pos (e := .sub (GE (.rat 2651 1000) (.rat 252 100)) (.rat (9030584129) 534645000000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_uu : (9030584129/534645000000 : ℝ) < G₀ 2.651 2.651 := by
  have := Ex.pos (e := .sub (GE (.rat 2651 1000) (.rat 2651 1000)) (.rat (9030584129) 534645000000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_ll : 1.79 < tt 2.463 2.463 := by
  have := Ex.pos (e := .sub (ttE (.rat 2463 1000) (.rat 2463 1000)) (.rat (179) 100)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_uu : tt 2.651 2.651 < 2.174 := by
  have := Ex.pos (e := .sub (.rat (1087) 500) (ttE (.rat 2651 1000) (.rat 2651 1000))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_ul : tt 2.651 2.464 - tt 2.651 2 < 0.47 := by
  have := Ex.pos (e := .sub (.rat (47) 100) (.sub (ttE (.rat 2651 1000) (.rat 2464 1000)) (ttE (.rat 2651 1000) (.rat 2 1)))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_um : tt 2.651 2.18 - tt 2.651 2 < 0.169 := by
  have := Ex.pos (e := .sub (.rat (169) 1000) (.sub (ttE (.rat 2651 1000) (.rat 218 100)) (ttE (.rat 2651 1000) (.rat 2 1)))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_Pl : 1.399 < tt 2.52 2 := by
  have := Ex.pos (e := .sub (ttE (.rat 252 100) (.rat 2 1)) (.rat (1399) 1000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_Pu : tt 2.52 2 < 1.39901 := by
  have := Ex.pos (e := .sub (.rat (139901) 100000) (ttE (.rat 252 100) (.rat 2 1))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_2P : (-0.00556:ℝ) < G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (GE (.rat 2 1) (.rat 252 100)) (.rat (-139) 25000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem l_0 : G₀ 2 2.52 < G₀ 2 2.651 := by
  have := Ex.pos (e := .sub (GE (.rat 2 1) (.rat 2651 1000)) (GE (.rat 2 1) (.rat 252 100))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem l_1 : (tt 2.651 2 - tt 2.52 2) / 30 < G₀ 2 2.651 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 2 1) (.rat 2651 1000)) (GE (.rat 2 1) (.rat 252 100))) (.div (.sub (ttE (.rat 2651 1000) (.rat 2 1)) (ttE (.rat 252 100) (.rat 2 1))) (.rat 30 1))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem s_l : ww al mm (cc 2) (cc 2) 2 2.463 / hh 2 2.463 < -0.08 := by
  have := Ex.pos (e := .sub (.rat (-2) 25) (wE aE mE (.rat 2 1) (.rat 2463 1000) 1)) (by decide +kernel)
  simp only [Ex.den, wE_den, aE_den, mE_den, k1_den] at this
  norm_num at this ⊢; linarith
theorem s_Pl : (-0.12:ℝ) < ww al mm (cc 2) (cc 2) 2 2.52 / hh 2 2.52 := by
  have := Ex.pos (e := .sub (wE aE mE (.rat 2 1) (.rat 252 100) 1) (.rat (-3) 25)) (by decide +kernel)
  simp only [Ex.den, wE_den, aE_den, mE_den, k1_den] at this
  norm_num at this ⊢; linarith
theorem s_Pr : ww k₁ 0 (cc 2) (cc 2) 2 2.52 / hh 2 2.52 < 0.07 := by
  have := Ex.pos (e := .sub (.rat (7) 100) (wE Ex.k1 (.rat 0 1) (.rat 2 1) (.rat 252 100) 1)) (by decide +kernel)
  simp only [Ex.den, wE_den, aE_den, mE_den, k1_den] at this
  norm_num at this ⊢; linarith
theorem s_u : (0:ℝ) < ww k₁ 0 (cc 2) (cc 2) 2 2.651 / hh 2 2.651 := by
  have := Ex.pos (e := .sub (wE Ex.k1 (.rat 0 1) (.rat 2 1) (.rat 2651 1000) 1) (.rat (0) 1)) (by decide +kernel)
  simp only [Ex.den, wE_den, aE_den, mE_den, k1_den] at this
  norm_num at this ⊢; linarith

end KeplerHand.Vol.Printed
