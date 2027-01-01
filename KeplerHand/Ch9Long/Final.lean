module

public import KeplerHand.Ch9Long.Chord
public import KeplerHand.Ch9Long.Cast

/-! Chapter 9, section 9: "Taking the least of the three choices", the bound (S) for a signed transfer,
and the conclusion that all terms of (8) are nonnegative. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck

/-- (S): one bound for a signed transfer. -/
theorem transfer_S {c : Fin 4 → ℝ} {E f : ℝ} (hL : 0 ≤ c 0) (hd : 0 < dS c)
    (hP : Phi c ≤ 3 / 5 * E + c 3) (h0 : 0 ≤ f) (h1 : f ≤ 1) : 0 ≤ bern c f + 3 / 5 * E * f := by
  have ha : 0 ≤ aS c := le_max_right _ _
  have ha' : c 3 - 3 * c 2 / 2 ≤ aS c := le_max_left _ _
  have hdL : 0 < dS c + c 0 := by linarith
  have hh0 : 0 ≤ hS c := div_nonneg ha hdL.le
  unfold Phi at hP
  obtain ⟨a, ea⟩ : ∃ a, a = aS c := ⟨_, rfl⟩
  obtain ⟨d, ed⟩ : ∃ d, d = dS c := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ h, h = KeplerHand.Ch9.LongCheck.hS c := ⟨_, rfl⟩
  have hah : a = h * (d + c 0) := by rw [ea, ed, eh]; unfold KeplerHand.Ch9.LongCheck.hS; field_simp
  rw [← ea, ← ed, ← eh] at hP
  rw [← ea] at ha ha'
  rw [← ed] at hd
  rw [← eh] at hh0
  have hy : 0 ≤ 1 - f := by linarith
  -- multiply by the positive leading coefficient of the remaining quadratic
  have hQ0 : 0 < a + d + c 0 * h * (2 + h) := by positivity
  rw [div_le_iff₀ hQ0] at hP
  have key : 0 ≤ (3 / 5 * E + c 3) - 2 * (a + c 0 * h ^ 2 / 2) * (1 - f)
      + (a + d + c 0 * h * (2 + h)) * (1 - f) ^ 2 := by
    have t : 0 ≤ (a + d + c 0 * h * (2 + h)) * ((3 / 5 * E + c 3) - 2 * (a + c 0 * h ^ 2 / 2) * (1 - f)
      + (a + d + c 0 * h * (2 + h)) * (1 - f) ^ 2) := by
      have := sq_nonneg ((a + d + c 0 * h * (2 + h)) * (1 - f) - (a + c 0 * h ^ 2 / 2))
      linarith only [this, hP]
    exact nonneg_of_mul_nonneg_right t hQ0
  have e1 : 3 * c 1 = d + 3 * c 2 / 2 := by rw [ed]; unfold dS; ring
  -- `y³/(1-y) = 2hy² - h²y(1-y) + y/(1-y) (y - h(1-y))²`, multiplied by `1-y = f`
  have e : bern c f + 3 / 5 * E * f = f * ((3 / 5 * E + c 3) - 2 * (a + c 0 * h ^ 2 / 2) * (1 - f)
      + (a + d + c 0 * h * (2 + h)) * (1 - f) ^ 2) + c 0 * (1 - f) * ((1 - f) - h * f) ^ 2
      + f * ((1 - f) * (2 - (1 - f))) * (a - (c 3 - 3 * c 2 / 2)) := by
    unfold bern; rw [e1]; ring
  rw [e]
  have k1 := mul_nonneg h0 key
  have k2 := mul_nonneg (mul_nonneg hL hy) (sq_nonneg ((1 - f) - h * f))
  have k3 := mul_nonneg (mul_nonneg h0 (mul_nonneg hy (by linarith : 0 ≤ 2 - (1 - f)))) (sub_nonneg.2 ha')
  linarith

theorem bern_mono {c d : Fin 4 → ℝ} (h : ∀ j, c j ≤ d j) {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    bern c f ≤ bern d f := by
  have h2 : 0 ≤ 1 - f := by linarith
  have a0 := mul_le_mul_of_nonneg_right (h 0) (pow_nonneg h2 3)
  have a1 := mul_le_mul_of_nonneg_right (h 1) (mul_nonneg h0 (pow_nonneg h2 2))
  have a2 := mul_le_mul_of_nonneg_right (h 2) (mul_nonneg (pow_nonneg h0 2) h2)
  have a3 := mul_le_mul_of_nonneg_right (h 3) (pow_nonneg h0 3)
  unfold bern
  linarith

/-- the entries for one lift choice, before the least is taken; `E₁` is omitted -/
def pre (F : Dat ℚ) (θ : Fin 5 → Fin 4 → Fin 4 → ℚ) (j : Fin 4) (ea : ℚ) (mm : Fin 3 → ℚ) (n : Fin 3) :
    Fin 6 → ℚ :=
  let A1 := TT F θ j 1 + CC F j 1 1 + ZZ F θ j 1 0
  let A3 := TT F θ j 1 + CC F j 1 1 + ZZ F θ j 1 2
  let B1 := TT F θ j 2 + CC F j 2 2 + ZZ F θ j 2 0
  let B23 := TT F θ j 2 + CC F j 2 2 + ZZ F θ j 2 1 + ZZ F θ j 2 2
  let er : ℚ := 13 / 50 * (13 / 100)
  ![TT F θ j 0 + CC F j 0 0, ![A3, A1, A3] n, ![B23, B1, B1] n,
    (![A3 + B23 - mm 0 + er * (F.N32 + lam j * F.L), A1 + B1 - mm 1,
      A3 + B1 - mm 2 + er * (F.N31 - lam j * F.L) + 129 / 50 * (13 / 50) ^ 2 * Pstar F j] n
      - lam2 j * F.H * (13 / 100) ^ 2) / 2,
    TT F θ j 3 + CC F j 0 1 + (![ZZ F θ j 0 2, ZZ F θ j 0 0, ZZ F θ j 0 2] n - ea) / 2,
    TT F θ j 4 + CC F j 0 2 + ![ZZ F θ j 0 1 + ZZ F θ j 0 2, ZZ F θ j 0 0, ZZ F θ j 0 0] n / 2]

/-- "Taking the least of the three choices" -/
theorem least_le_pre (F : Dat ℚ) (θ) (j : Fin 4) (ea : ℚ) (mm : Fin 3 → ℚ) (n : Fin 3) (k : Fin 6) :
    least F θ j ea mm k ≤ pre F θ j ea mm n k := by
  have m1 : ∀ a b : ℚ, min a b ≤ a := min_le_left
  have m2 : ∀ a b : ℚ, min a b ≤ b := min_le_right
  have h2 : ∀ a b c : ℚ, a ≤ b → (a - c) / 2 ≤ (b - c) / 2 := fun a b c h => by linarith
  have h3 : ∀ a b c : ℚ, a ≤ b → c + a / 2 ≤ c + b / 2 := fun a b c h => by linarith
  have h4 : ∀ a b c d : ℚ, a ≤ b → c + (a - d) / 2 ≤ c + (b - d) / 2 := fun a b c d h => by linarith
  fin_cases k
  · exact le_rfl
  · fin_cases n
    · exact m2 _ _
    · exact m1 _ _
    · exact m2 _ _
  · fin_cases n
    · exact m2 _ _
    · exact m1 _ _
    · exact m1 _ _
  · fin_cases n
    · exact h2 _ _ _ (m1 _ _)
    · exact h2 _ _ _ ((m2 _ _).trans (m1 _ _))
    · exact h2 _ _ _ ((m2 _ _).trans (m2 _ _))
  · fin_cases n
    · exact h4 _ _ _ _ (m2 _ _)
    · exact h4 _ _ _ _ (m1 _ _)
    · exact h4 _ _ _ _ (m2 _ _)
  · fin_cases n
    · exact h3 _ _ _ (m2 _ _)
    · exact h3 _ _ _ (m1 _ _)
    · exact h3 _ _ _ (m1 _ _)

/-- the factors of `E₁` at the six entries -/
def slope6 : Fin 6 → ℚ := ![1, 87 / 100, 74 / 100, 805 / 1000, 935 / 1000, 87 / 100]

theorem l1_lam (j : Fin 4) : (l1 j : ℚ) = 5 / 3 * lam j := by fin_cases j <;> norm_num [l1, lam]
theorem l2_lam (j : Fin 4) : (l2 j : ℚ) = 25 / 9 * lam2 j := by fin_cases j <;> norm_num [l2, lam2]

theorem extra_eq_Pstar {F : Dat ℚ} (e1 : F.e1 = min (-(13 / 100) * F.N23) 0)
    (e2 : F.e2 = min (111 / 250 * F.L) (3 / 5 * F.L)) (j : Fin 4) : extra F (l1 j) = Pstar F j := by
  have a : F.e1 = -(13 / 100 * max F.N23 0) := by
    rw [e1]; rcases le_total F.N23 0 with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]; ring
  have b : F.e2 = 3 / 5 * min (37 / 50 * F.L) F.L := by
    rw [e2, mul_min_of_nonneg _ _ (by norm_num)]; congr 1; ring
  unfold extra Pstar
  rw [a, b, l1_lam]; ring

/-- The columns are lower bounds of the entries: the ordinary penalty. The capped gap enters through
`Γ_I ≤ max(G⁺, Γ_I)` only. -/
theorem pre_le {F : Dat ℚ} {θ : Fin 5 → Fin 4 → Fin 4 → ℚ} {j : Fin 4} {ea : ℚ} {mm : Fin 3 → ℚ}
    (hea : F.EA ≤ ea) (hmm : ∀ n, F.M n ≤ mm n) (e1 : F.e1 = min (-(13 / 100) * F.N23) 0)
    (e2 : F.e2 = min (111 / 250 * F.L) (3 / 5 * F.L)) (m0 : 0 ≤ F.m)
    (gm : 13 / 50 * F.m ≤ F.g) (hO : Gam F θ j 0 ≤ F.Gu) (n : Fin 3) (k : Fin 6) :
    pre F θ j ea mm n k + F.E * lam j * slope6 k ≤ ent6 F θ n j k := by
  have g0 : 0 ≤ F.g := by linarith
  have k1 : ∀ I, 0 ≤ F.g * (max F.Gu (Gam F θ j I) - F.Gu) := fun I =>
    mul_nonneg g0 (sub_nonneg.2 (le_max_left _ _))
  have k2 : ∀ I, 0 ≤ (F.g - 13 / 50 * F.m) * (max F.Gu (Gam F θ j I) - F.Gu) := fun I =>
    mul_nonneg (by linarith) (sub_nonneg.2 (le_max_left _ _))
  have k3 : ∀ I, 0 ≤ F.m * (max F.Gu (Gam F θ j I) - Gam F θ j I) := fun I =>
    mul_nonneg m0 (sub_nonneg.2 (le_max_right _ _))
  have k4 : 0 ≤ F.m * (F.Gu - Gam F θ j 0) := mul_nonneg m0 (sub_nonneg.2 hO)
  have hm := hmm n
  have hx := extra_eq_Pstar e1 e2 j
  have a0 := k1 0; have a1 := k1 1; have a2 := k1 2; have a3 := k1 3; have a4 := k1 4
  have b0 := k2 0; have b1 := k2 1; have b2 := k2 2; have b3 := k2 3; have b4 := k2 4
  have c0 := k3 0; have c1 := k3 1; have c2 := k3 2; have c3 := k3 3; have c4 := k3 4
  fin_cases n <;> fin_cases k <;>
  simp only [pre, slope6, ent6, hx, angc, rst, rlin, rbil, lft, lift, base, TT, CC, dd, bb, tt, ZZ, qN, xN,
    yN, l1_lam, l2_lam, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastLE,
    Fin.castLE_zero, ite_true, Fin.reduceEq, ite_false] at * <;>
  linarith only [hea, hm, hx, k4, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, c0, c1, c2, c3, c4]

/-- The same columns in column zero bound the entries at `t = K`, for the penalty `-(g₁ - m₁u₁) δ₁`: weight
`w₁ - g₁`, lift coefficient `s₁ + m₁`, no capped term. -/
theorem pre_leK {F K : Dat ℚ} {θ : Fin 5 → Fin 4 → Fin 4 → ℚ} {ea : ℚ} {mm : Fin 3 → ℚ}
    (hK : K = { F with
      w := ![F.w 0 - F.g, F.w 1, F.w 2]
      s := ![F.s 0 + F.m, F.s 1, F.s 2]
      g := 0
      m := 0
      EA := K.EA
      EB := K.EB
      M := K.M })
    (hea : K.EA ≤ ea) (hmm : ∀ n, K.M n ≤ mm n) (e1 : F.e1 = min (-(13 / 100) * F.N23) 0)
    (e2 : F.e2 = min (111 / 250 * F.L) (3 / 5 * F.L)) (g0 : 0 ≤ F.g) (n : Fin 3) (k : Fin 6) :
    pre F θ 0 ea mm n k ≤ ent6 K θ n 0 k := by
  have k1 : ∀ I, 0 ≤ F.g * (max F.Gu (Gam F θ 0 I) - θ I 0 0) := fun I =>
    mul_nonneg g0 (sub_nonneg.2 (le_max_right _ _))
  have hG : ∀ I, Gam F θ 0 I = θ I 0 0 := fun I => rfl
  have hl : lam 0 = 0 := rfl
  have hl2 : lam2 0 = 0 := rfl
  have hm := hmm n
  have hx : extra K (l1 0) = Pstar F 0 := by
    rw [← extra_eq_Pstar e1 e2 0, hK]; rfl
  obtain ⟨EA', hEA⟩ : ∃ x, x = K.EA := ⟨_, rfl⟩
  obtain ⟨EB', hEB⟩ : ∃ x, x = K.EB := ⟨_, rfl⟩
  obtain ⟨M', hM⟩ : ∃ x, x = K.M := ⟨_, rfl⟩
  rw [← hEA] at hea; rw [← hM] at hm
  rw [← hEA, ← hEB, ← hM] at hK
  clear hEA hEB hM hmm
  subst hK
  have a0 := k1 0; have a1 := k1 1; have a2 := k1 2; have a3 := k1 3; have a4 := k1 4
  simp only [hG] at a0 a1 a2 a3 a4
  clear k1 e1 e2
  fin_cases n <;> fin_cases k <;>
  simp only [pre, ent6, hx, hG, hl, hl2, angc, rst, rlin, rbil, lft, lift, base, TT, CC, dd, bb, tt, ZZ, qN, xN,
    yN, l1_lam, l2_lam, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastLE,
    Fin.castLE_zero, ite_true, Fin.reduceEq, ite_false] at * <;>
  linarith only [hea, hm, hx, a0, a1, a2, a3, a4]

end KeplerHand.Ch9.LongCheck
