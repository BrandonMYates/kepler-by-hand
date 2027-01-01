module

public import KeplerHand.Numerics.Tactic
public import KeplerHand.Contracts.LongDefs

/-! Chapter 9, sections 8 and 9: signs of the angle deviations on the long interval, as in the text: the signs at
`t = K`, and monotonicity in `t` from there, both by the cosine rule. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck
open KeplerHand.Long Real Set

/-- the cosine rule: cosine of the angle opposite `a`, between the sides with dots `b, c` -/
noncomputable def cs (a b c : ℝ) : ℝ := (a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2))

theorem cs_comm (a b c : ℝ) : cs a b c = cs a c b := by
  unfold cs; rw [mul_comm b c, mul_comm (√(1 - b ^ 2))]

/-- the derivative of `(a - b c)/√(1-b²)` in `b` has the sign of `a b - c` -/
theorem cs_hasDeriv (a c : ℝ) {b : ℝ} (hb : b ^ 2 < 1) :
    HasDerivAt (fun b => (a - b * c) / √(1 - b ^ 2)) ((a * b - c) / ((1 - b ^ 2) * √(1 - b ^ 2))) b := by
  have h0 : 0 < 1 - b ^ 2 := by linarith
  have hs := Real.sqrt_pos.2 h0
  have h1 : HasDerivAt (fun b : ℝ => 1 - b ^ 2) (-(2 * b)) b := by
    simpa using (hasDerivAt_pow 2 b).const_sub 1
  have h2 := h1.sqrt h0.ne'
  have h3 : HasDerivAt (fun b : ℝ => a - b * c) (-c) b := by
    simpa using ((hasDerivAt_id b).mul_const c).const_sub a
  refine (h3.div h2 hs.ne').congr_deriv ?_
  have e : √(1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h0.le
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 - b ^ 2) := ⟨_, rfl⟩
  rw [← hq] at e hs ⊢
  rw [← e]
  have hq0 := hs.ne'
  field_simp
  linear_combination (-c) * e

/-- the cosine decreases in an adjoining dot `b` as long as `a b ≤ c` -/
theorem cs_anti {a c b₁ b₂ : ℝ} (h1 : -1 < b₁) (h : b₁ ≤ b₂) (h2 : b₂ < 1)
    (hs : ∀ b ∈ Icc b₁ b₂, a * b ≤ c) : cs a b₂ c ≤ cs a b₁ c := by
  have hb : ∀ b ∈ Icc b₁ b₂, b ^ 2 < 1 := fun b hb => by nlinarith [hb.1, hb.2]
  have m : AntitoneOn (fun b => (a - b * c) / √(1 - b ^ 2)) (Icc b₁ b₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun b q => (cs_hasDeriv a c (hb b q)).continuousAt.continuousWithinAt)
      (fun b q => (cs_hasDeriv a c (hb b (interior_subset q))).differentiableAt.differentiableWithinAt)
      (fun b q => ?_)
    have q' := interior_subset q
    rw [(cs_hasDeriv a c (hb b q')).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs b q'])
      (mul_nonneg (by linarith [hb b q']) (Real.sqrt_nonneg _))
  have := m (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  unfold cs
  rw [← div_div, ← div_div]
  exact div_le_div_of_nonneg_right this (Real.sqrt_nonneg _)

/-- the cosine increases in the opposite dot -/
theorem cs_mono {a₁ a₂ : ℝ} (b c : ℝ) (h : a₁ ≤ a₂) : cs a₁ b c ≤ cs a₂ b c :=
  div_le_div_of_nonneg_right (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem cs_diag (a : ℝ) {b : ℝ} (hb : b ^ 2 < 1) : cs a b b = (a - b ^ 2) / (1 - b ^ 2) := by
  unfold cs; rw [Real.mul_self_sqrt (by linarith), pow_two]

theorem ang_le_Astar {a b c : ℝ} (h : 1 / 3 ≤ cs a b c) : ang a b c - Astar ≤ 0 :=
  sub_nonpos.2 (Real.arccos_le_arccos h)

/-- `δ₁` increases as `t` decreases -/
theorem ang_first {t K X Y : ℝ} (h : t ≤ K) : ang K X Y ≤ ang t X Y :=
  Real.arccos_le_arccos (cs_mono X Y h)
/-- `δ₂, δ₃` decrease as `t` decreases, by `X t - Y < 0`, `Y t - X < 0` -/
theorem ang_other {t K X Y : ℝ} (ht : -1 < t) (h : t ≤ K) (hK : K < 1) (hX : 0 ≤ X) (hs : X * K ≤ Y) :
    ang X t Y ≤ ang X K Y :=
  Real.arccos_le_arccos (cs_anti ht h hK fun b hb => (mul_le_mul_of_nonneg_left hb.2 hX).trans hs)
theorem ang_comm (a b c : ℝ) : ang a b c = ang a c b := congrArg Real.arccos (cs_comm a b c)

/-- at `K`: `δ₁ ≥ G`, from `(K - .25)/.75 = 17/81 = cos (A_* + G)` and monotonicity in `X, Y` -/
theorem Ggap_le_K {X Y : ℝ} (hY : 1 / 2 ≤ Y) (hXY : Y ≤ X) (hX : X ≤ 0.63) :
    Ggap ≤ ang (11 / 27) X Y - Astar := by
  have hA : 0 ≤ 2 * π - 4 * Astar ∧ 2 * π - 4 * Astar ≤ π := by constructor <;> num_bound
  have hc0 : Real.cos Astar = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
  have hcos : Real.cos (2 * π - 4 * Astar) = 17 / 81 := by
    rw [Real.cos_two_pi_sub, show 4 * Astar = 2 * (2 * Astar) by ring, Real.cos_two_mul,
      Real.cos_two_mul, hc0]; norm_num
  have k1 : cs (11 / 27) X Y ≤ cs (11 / 27) (1 / 2) Y :=
    cs_anti (by norm_num) (hY.trans hXY) (by linarith) fun b hb => by linarith [hb.2]
  have k2 : cs (11 / 27) Y (1 / 2) ≤ cs (11 / 27) (1 / 2) (1 / 2) :=
    cs_anti (by norm_num) hY (by linarith) fun b hb => by linarith [hb.2]
  rw [cs_comm] at k2
  rw [cs_diag _ (by norm_num)] at k2
  have : 2 * π - 4 * Astar ≤ ang (11 / 27) X Y := by
    rw [← Real.arccos_cos hA.1 hA.2, hcos]
    exact Real.arccos_le_arccos ((k1.trans k2).trans (by norm_num))
  unfold Ggap; linarith

/-- at `K` (and whenever `K ≤ Y`): `δ₂ ≤ 0`. Raise `t` to `Y`, then the two equal dots to `X`: `X/(1+X) ≥ 1/3` -/
theorem second_K {X Y : ℝ} (hY : 1 / 2 ≤ Y) (hXY : Y ≤ X) (hX : X ≤ 0.63) :
    ang X (11 / 27) Y - Astar ≤ 0 := by
  have hY2 : Y ^ 2 < 1 := by nlinarith
  have hX2 : X ^ 2 < 1 := by nlinarith
  have k1 : cs X Y Y ≤ cs X (11 / 27) Y :=
    cs_anti (by norm_num) (by linarith) (by linarith) fun b hb => by nlinarith [hb.1, hb.2]
  have k2 : (X - X ^ 2) / (1 - X ^ 2) ≤ (X - Y ^ 2) / (1 - Y ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : Y ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) hXY 2
    nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : 0 ≤ 1 - X)]
  have k3 : (X - X ^ 2) / (1 - X ^ 2) = X / (1 + X) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have k4 : 1 / 3 ≤ X / (1 + X) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  rw [cs_diag _ hY2] at k1
  exact ang_le_Astar (by linarith)

theorem third_num : 1 / 3 ≤ cs (1 / 2) 0.63 (11 / 27) := by unfold cs; num_bound
/-- at `K`: `δ₃ ≤ 0`. The cosine is least at `Y = .5` and then `X = .63`, since `.5 X - K < 0` -/
theorem third_K {X Y : ℝ} (hY : 1 / 2 ≤ Y) (hXY : Y ≤ X) (hX : X ≤ 0.63) :
    ang Y (11 / 27) X - Astar ≤ 0 := by
  have k2 : cs (1 / 2) 0.63 (11 / 27) ≤ cs (1 / 2) X (11 / 27) :=
    cs_anti (by linarith) hX (by norm_num) fun b hb => by linarith [hb.2]
  rw [cs_comm _ X] at k2
  exact ang_le_Astar (third_num.trans (k2.trans (cs_mono _ _ hY)))

/-- the signs on the long interval -/
theorem dev_signs {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    Ggap ≤ dev 0 a b f ∧ dev 1 a b f ≤ 0 ∧ dev 2 a b f ≤ 0 := by
  obtain ⟨X, hX⟩ : ∃ X, X = lX a b := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = lY b := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = lt a b f := ⟨_, rfl⟩
  have x1 : X ≤ 0.63 := by rw [hX]; unfold lX; linarith
  have x2 : Y ≤ X := by rw [hX, hY]; unfold lX lY; linarith
  have x3 : 1 / 2 ≤ Y := by rw [hY]; unfold lY; linarith
  have x4 : t ≤ 11 / 27 := by
    rw [ht]; unfold lt
    have : 0 ≤ f * (1 - 0.13 * (a + 2 * b)) := mul_nonneg h0 (by linarith)
    linarith
  have x5 : -1 < t := by
    rw [ht]; unfold lt
    have : f * (1 - 0.13 * (a + 2 * b)) ≤ 1 := mul_le_one₀ h1 (by linarith) (by linarith)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · show Ggap ≤ ang (lt a b f) (lX a b) (lY b) - Astar
    rw [← hX, ← hY, ← ht]
    linarith [Ggap_le_K x3 x2 x1, ang_first (X := X) (Y := Y) x4]
  · show ang (lX a b) (lY b) (lt a b f) - Astar ≤ 0
    rw [← hX, ← hY, ← ht, ang_comm]
    linarith [second_K x3 x2 x1, ang_other (X := X) (Y := Y) x5 x4 (by norm_num) (by linarith) (by linarith)]
  · show ang (lY b) (lt a b f) (lX a b) - Astar ≤ 0
    rw [← hX, ← hY, ← ht]
    linarith [third_K x3 x2 x1, ang_other (X := Y) (Y := X) x5 x4 (by norm_num) (by linarith) (by linarith)]

end KeplerHand.Ch9.LongCheck
