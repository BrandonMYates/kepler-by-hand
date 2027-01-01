module

public import KeplerHand.VolSector.FlatSign

@[expose] public section

/- Paper (Ch 23): the corner values of Sections 3 and 4 at the exact critical limits `2h₋ = 2.4635`, `2h₊ = 2.6508`.
At the paper's rounded lengths: `LemmaPts.lean`. -/

/-! `SignFlat`, `QFlat`, `HFlat`, `SFlat`: the values at the corners, and the conclusions. -/
namespace KeplerHand.Vol
open Ex

theorem g_2l : (0:ℝ) < G₀ 2 2.4635 := by
  have := Ex.pos (e := .sub (GE (.rat 2 1) (.rat 4927 2000)) (.rat (0) 1)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_ll : (0:ℝ) < G₀ 2.4635 2.4635 := by
  have := Ex.pos (e := .sub (GE (.rat 4927 2000) (.rat 4927 2000)) (.rat (0) 1)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_u2 : (0:ℝ) < G₀ 2.6508 2 := by
  have := Ex.pos (e := .sub (GE (.rat 26508 10000) (.rat 2 1)) (.rat (0) 1)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_ul : (0.0172:ℝ) < G₀ 2.6508 2.4635 := by
  have := Ex.pos (e := .sub (GE (.rat 26508 10000) (.rat 4927 2000)) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_rl : (0:ℝ) < G₀ (Real.sqrt 8) 2.4635 := by
  have := Ex.pos (e := .sub (GE (.sqrt (.rat 8 1)) (.rat 4927 2000)) (.rat (0) 1)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_uu : (0.0172:ℝ) < G₀ 2.6508 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 26508 10000) (.rat 26508 10000)) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_ru : (0.0172:ℝ) < G₀ (Real.sqrt 8) 2.6508 := by
  have := Ex.pos (e := .sub (GE (.sqrt (.rat 8 1)) (.rat 26508 10000)) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_lu : (0.0172:ℝ) < G₀ 2.4635 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 4927 2000) (.rat 26508 10000)) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_lr : (0.0172:ℝ) < G₀ 2.4635 (Real.sqrt 8) := by
  have := Ex.pos (e := .sub (GE (.rat 4927 2000) (.sqrt (.rat 8 1))) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_Pu : (0.0172:ℝ) < G₀ 2.52 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.rat 26508 10000)) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_Pr : (0.0172:ℝ) < G₀ 2.52 (Real.sqrt 8) := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.sqrt (.rat 8 1))) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem g_ur : (0.0172:ℝ) < G₀ 2.6508 (Real.sqrt 8) := by
  have := Ex.pos (e := .sub (GE (.rat 26508 10000) (.sqrt (.rat 8 1))) (.rat (43) 2500)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_lm : (1189/50000) < G₀ 2.4635 2.18 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 4927 2000) (.rat 218 100)) (GE (.rat 2 1) (.rat 252 100))) (.rat (1189) 50000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_ll : (1189/50000) < G₀ 2.4635 2.4635 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 4927 2000) (.rat 4927 2000)) (GE (.rat 2 1) (.rat 252 100))) (.rat (1189) 50000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_Pm : (17/1000) < G₀ 2.52 2.18 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 252 100) (.rat 218 100)) (GE (.rat 2 1) (.rat 252 100))) (.rat (17) 1000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_Pl : (17/1000) < G₀ 2.52 2.4635 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 252 100) (.rat 4927 2000)) (GE (.rat 2 1) (.rat 252 100))) (.rat (17) 1000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_um : (6539/250000) < G₀ 2.6508 2.18 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 26508 10000) (.rat 218 100)) (GE (.rat 2 1) (.rat 252 100))) (.rat (6539) 250000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem c_ul : (6539/250000) < G₀ 2.6508 2.4635 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 26508 10000) (.rat 4927 2000)) (GE (.rat 2 1) (.rat 252 100))) (.rat (6539) 250000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_ll : (56312533/4277160000 : ℝ) < G₀ 2.4635 2.4635 := by
  have := Ex.pos (e := .sub (GE (.rat 4927 2000) (.rat 4927 2000)) (.rat (56312533) 4277160000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_lP : (11057389/1069290000 : ℝ) < G₀ 2.4635 2.52 := by
  have := Ex.pos (e := .sub (GE (.rat 4927 2000) (.rat 252 100)) (.rat (11057389) 1069290000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_lu : (186609713/21385800000 : ℝ) < G₀ 2.4635 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 4927 2000) (.rat 26508 10000)) (.rat (186609713) 21385800000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_Pl : (1921/200000 : ℝ) < G₀ 2.52 2.4635 := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.rat 4927 2000)) (.rat (1921) 200000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_PP : (343/50000 : ℝ) < G₀ 2.52 2.52 := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.rat 252 100)) (.rat (343) 50000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_Pu : (343/50000 : ℝ) < G₀ 2.52 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 252 100) (.rat 26508 10000)) (.rat (343) 50000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_ul : (843/50000 : ℝ) < G₀ 2.6508 2.4635 := by
  have := Ex.pos (e := .sub (GE (.rat 26508 10000) (.rat 4927 2000)) (.rat (843) 50000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_uP : (843/50000 : ℝ) < G₀ 2.6508 2.52 := by
  have := Ex.pos (e := .sub (GE (.rat 26508 10000) (.rat 252 100)) (.rat (843) 50000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem h_uu : (843/50000 : ℝ) < G₀ 2.6508 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 26508 10000) (.rat 26508 10000)) (.rat (843) 50000)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_ll : 1.79 < tt 2.4635 2.4635 := by
  have := Ex.pos (e := .sub (ttE (.rat 4927 2000) (.rat 4927 2000)) (.rat (179) 100)) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_uu : tt 2.6508 2.6508 < 2.174 := by
  have := Ex.pos (e := .sub (.rat (1087) 500) (ttE (.rat 26508 10000) (.rat 26508 10000))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_ul : tt 2.6508 2.4635 - tt 2.6508 2 < 0.47 := by
  have := Ex.pos (e := .sub (.rat (47) 100) (.sub (ttE (.rat 26508 10000) (.rat 4927 2000)) (ttE (.rat 26508 10000) (.rat 2 1)))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem t_um : tt 2.6508 2.18 - tt 2.6508 2 < 0.169 := by
  have := Ex.pos (e := .sub (.rat (169) 1000) (.sub (ttE (.rat 26508 10000) (.rat 218 100)) (ttE (.rat 26508 10000) (.rat 2 1)))) (by decide +kernel)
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
theorem l_0 : G₀ 2 2.52 < G₀ 2 2.6508 := by
  have := Ex.pos (e := .sub (GE (.rat 2 1) (.rat 26508 10000)) (GE (.rat 2 1) (.rat 252 100))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith
theorem l_1 : (tt 2.6508 2 - tt 2.52 2) / 30 < G₀ 2 2.6508 - G₀ 2 2.52 := by
  have := Ex.pos (e := .sub (.sub (GE (.rat 2 1) (.rat 26508 10000)) (GE (.rat 2 1) (.rat 252 100))) (.div (.sub (ttE (.rat 26508 10000) (.rat 2 1)) (ttE (.rat 252 100) (.rat 2 1))) (.rat 30 1))) (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  norm_num at this ⊢; linarith

/-- `w/h` as an expression -/
def wE (A B x z : Ex) (n : ℤ) : Ex :=
  .div (.sub (.sub (.sub (.add (.div (.mul x (.sub (.sub (.rat 16 1) (.mul x x)) (.mul (.rat 2 1) (.mul z z)))) (.rat 12 1))
    (.div (.mul (.mul (.rat 16 1) x) (ccE (.rat 2 1))) (.sub (.rat 16 1) (.mul z z))))
    (.mul (.rat 2 1) (ccE x)))
    (.div (.mul (.mul (.mul (.rat 2 1) x) z) (.add A (.mul B z))) (.sub (.rat 16 1) (.mul z z))))
    (.mul (.rat n 1) (.mul (.mul B (hhE x z)) (ttE z x)))) (hhE x z)
theorem wE_den (A B x z : Ex) : (wE A B x z 1).den =
    ww A.den B.den (cc x.den) (cc 2) x.den z.den / hh x.den z.den := by
  simp only [wE, Ex.den, ccE_den, hhE_den, ttE_den, ww, div_eq_mul_inv, pow_two]
  norm_num
def mE : Ex := .div Ex.k2 (.rat 13 25)
def aE : Ex := .sub Ex.k1 (.mul mE (.rat 63 25))
theorem mE_den : mE.den = mm := by
  simp only [mE, Ex.den, k2_den, mm]; norm_num [div_eq_mul_inv]
theorem aE_den : aE.den = al := by
  simp only [aE, Ex.den, mE_den, k1_den, al]; norm_num
theorem s_l : ww al mm (cc 2) (cc 2) 2 2.4635 / hh 2 2.4635 < -0.08 := by
  have := Ex.pos (e := .sub (.rat (-2) 25) (wE aE mE (.rat 2 1) (.rat 4927 2000) 1)) (by decide +kernel)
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
theorem s_u : (0:ℝ) < ww k₁ 0 (cc 2) (cc 2) 2 2.6508 / hh 2 2.6508 := by
  have := Ex.pos (e := .sub (wE Ex.k1 (.rat 0 1) (.rat 2 1) (.rat 26508 10000) 1) (.rat (0) 1)) (by decide +kernel)
  simp only [Ex.den, wE_den, aE_den, mE_den, k1_den] at this
  norm_num at this ⊢; linarith

end KeplerHand.Vol
