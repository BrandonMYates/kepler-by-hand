module

public import KeplerHand.ThreeRows.Printed
public import KeplerHand.ThreeRows

/-! Chapter 10, the last lemma in the printed form: `U_{i,l}`, `V_{i,l}`, `E_{i,l}` from the table, condition
(10.2), and `R` nonincreasing along `ṗᵢ = -pᵢ`. Nothing depends on this file. Row `l = 0` is the first. -/

@[expose] public section

open Real Set
set_option linter.all false
namespace KeplerHand.ThreeRows.Printed

/-- the printed table of common coefficients, columns `v, b, t, u, r, H`, rows `0` to `6` -/
def Tb : Fin 7 → Fin 6 → ℤ :=
  ![![0, 83, 0, 286, 0, 0], ![93, 86, 0, 322, 0, 0], ![227, 85, -101, 369, -377, 160],
    ![358, 68, -128, 394, -638, 406], ![483, 29, -41, 388, -652, 725],
    ![601, -42, 84, 339, -511, 1096], ![707, -158, 193, 228, -316, 1483]]
/-- an entry divided by 1000 -/
noncomputable def tb (l : Fin 7) (c : Fin 6) : ℝ := (Tb l c : ℝ) / 1000
noncomputable def El (e : ℝ) (l : Fin 7) : ℝ := if l = 0 then 0 else if l = 1 then min 0 e else e
noncomputable def Ul (K a lam Lam : ℝ) (l : Fin 7) : ℝ :=
  min (K * tb l 1 + a * tb l 2) (K * tb l 3 + a * tb l 4 - (1.214 - tb l 0) * lam) + tb l 0 * Lam
noncomputable def Vl (d e f : ℝ) (l : Fin 7) : ℝ := (0.5 + tb l 0) * (d + El e l) + f * tb l 5
/-- `min_l (U_{i,l} + B V_{i,l})` -/
noncomputable def least (K a lam Lam d e f B : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun l => Ul K a lam Lam l + B * Vl d e f l

theorem least_rows {K a lam Lam d e f B : ℝ} (hB : 0 ≤ B) :
    Rows K a lam Lam d e f B (least K a lam Lam d e f B) := by
  have h : ∀ l, least K a lam Lam d e f B ≤ Ul K a lam Lam l + B * Vl d e f l :=
    fun l => Finset.inf'_le _ (Finset.mem_univ l)
  generalize least K a lam Lam d e f B = m at *
  have key : ∀ l e', El e l ≤ e' → Row K a lam Lam d e' f B m (tb l 0) (tb l 1) (tb l 2) (tb l 3) (tb l 4) (tb l 5) := by
    intro l e' he
    have h0 : (0:ℝ) ≤ 0.5 + tb l 0 := by fin_cases l <;> norm_num [tb, Tb]
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right he d) h0) hB
    have a1 := h l
    unfold Ul Vl at a1
    have a2 := min_le_left (K * tb l 1 + a * tb l 2) (K * tb l 3 + a * tb l 4 - (1.214 - tb l 0) * lam)
    have a3 := min_le_right (K * tb l 1 + a * tb l 2) (K * tb l 3 + a * tb l 4 - (1.214 - tb l 0) * lam)
    constructor <;> linarith
  have t0 := key 0 0 (by simp [El])
  have t1 := key 1 0 (by simp [El])
  have t1' := key 1 e (by simp [El])
  have t2 := key 2 e (by simp [El])
  have t3 := key 3 e (by simp [El])
  have t4 := key 4 e (by simp [El])
  have t5 := key 5 e (by simp [El])
  have t6 := key 6 e (by simp [El])
  norm_num [tb, Tb] at t0 t1 t1' t2 t3 t4 t5 t6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> assumption

/-- Hypotheses of the lemma: `wᵢ ≥ gᵢ ≥ 0`, `aᵢ ≥ 0`, the size bound 6, and (10.2). -/
structure Cond (w g a d e f lam : Fin 3 → ℝ) : Prop where
  g_nonneg : ∀ i, 0 ≤ g i
  g_le : ∀ i, g i ≤ w i
  a_nonneg : ∀ i, 0 ≤ a i
  size : ∀ i, (w (i+1) + w (i+2) - g (i+1) - g (i+2)) + a i + |lam i| + |lam (i+1) + lam (i+2)|
    + |d i| + |e i| + |f i| ≤ 6
  test : ∀ B, B = 0.59 ∨ B = 1 → 0.009 ≤ ∑ i, least (w (i+1) + w (i+2) - g (i+1) - g (i+2)) (a i)
    (lam i) (lam (i+1) + lam (i+2)) (d i) (e i) (f i) B

theorem Cond.toTest {w g a d e f lam : Fin 3 → ℝ} (h : Cond w g a d e f lam) : Test w g a d e f lam :=
  ⟨h.g_nonneg, h.g_le, h.a_nonneg, h.size, fun B hB =>
    ⟨_, h.test B hB, fun i => least_rows (by rcases hB with r | r <;> rw [r] <;> norm_num)⟩⟩

/-- one step of the motion, by any factor `x` that keeps the dots at most `1/2` -/
theorem step (R₀ : ℝ) (w g A D E H l P : Fin 3 → ℝ) (hT : Test w g A D E H l) (hP2 : ∀ i, P i ≤ 2)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hP : ∀ i, 1/2 ≤ x * P i)
    (hh' : HeightGe 0.63 (1 - P 0) (1 - P 1) (1 - P 2)) :
    zeroScore R₀ w g A D E H (fun i => 1 - x * P i) ≤ zeroScore R₀ w g A D E H (fun i => 1 - P i) := by
  have htP : (fun i => 1 - P i) = fun i => 1 - 1 * P i := by funext i; ring
  have q : ∀ i, 0 < P i := fun i => (mul_pos_iff_of_pos_left hx0).1 (by linarith [hP i])
  have hge : ∀ y, x ≤ y → ∀ i, 1/2 ≤ y * P i := fun y hy i =>
    (hP i).trans (mul_le_mul_of_nonneg_right hy (q i).le)
  have hpos : ∀ y ∈ Icc x 1, Pos y (P 0) (P 1) (P 2) := fun y hy =>
    pos_of_height height63 gramThreeRows (hx0.trans_le hy.1) hy.2 (hge y hy.1 0) (hge y hy.1 1) (hge y hy.1 2)
      (hP2 0) (hP2 1) (hP2 2) hh'
  have hS := sgnArctan
  have pp := hpos x ⟨le_rfl, hx1⟩
  have p1 := hpos 1 ⟨hx1, le_rfl⟩
  have m0 := ang_mono hS hx1 hpos
  have m1 := ang_mono hS hx1 fun y hy => (hpos y hy).rot
  have m2 := ang_mono hS hx1 fun y hy => (hpos y hy).rot.rot
  have gl := hT.g_le
  have s0 := hT.size 0
  have s1 := hT.size 1
  have s2 := hT.size 2
  have i1 : (0 + 1 : Fin 3) = 1 := rfl
  have i2 : (0 + 2 : Fin 3) = 2 := rfl
  have i3 : (1 + 1 : Fin 3) = 2 := rfl
  have i4 : (1 + 2 : Fin 3) = 0 := rfl
  have i5 : (2 + 1 : Fin 3) = 0 := rfl
  have i6 : (2 + 2 : Fin 3) = 1 := rfl
  simp only [i1, i2, i3, i4, i5, i6] at s0 s1 s2
  have key := sum_mono hx1 hpos (l₁ := l 0) (l₂ := l 1) (l₃ := l 2)
    (by linarith [gl 1, gl 2]) (by linarith [gl 2, gl 0]) (by linarith [gl 0, gl 1])
    (hT.A_nonneg 0) (hT.A_nonneg 1) (hT.A_nonneg 2) s0 s1 s2 (by
      intro B hB
      obtain ⟨m, hm, hr⟩ := hT.rows B hB
      rw [Fin.sum_univ_three] at hm
      exact ⟨m 0, m 1, m 2, hm, hr 0, hr 1, hr 2⟩)
  rw [Psi_eq hS pp, Psi_eq hS pp.rot, Psi_eq hS pp.rot.rot, Psi_eq hS p1, Psi_eq hS p1.rot,
    Psi_eq hS p1.rot.rot] at key
  have n0 := mul_le_mul_of_nonneg_left (gamma_le m0) (hT.g_nonneg 0)
  have n1 := mul_le_mul_of_nonneg_left (gamma_le m1) (hT.g_nonneg 1)
  have n2 := mul_le_mul_of_nonneg_left (gamma_le m2) (hT.g_nonneg 2)
  rw [htP]
  unfold zeroScore corner
  simp only [Fin.sum_univ_three, i1, i2, i3, i4, i5, i6]
  simp only [ang_eq_sgn] at n0 n1 n2 ⊢
  linarith

/-- the motion `pᵢ(s) = pᵢ e^{-s}`, in the dots -/
noncomputable def path (t : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) : ℝ := 1 - exp (-s) * (1 - t i)
theorem path_deriv (t : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun s => path t s i) (1 - path t s i) s := by
  refine ((((hasDerivAt_id s).neg.exp).mul_const (1 - t i)).const_sub 1).congr_deriv ?_
  simp [path]
/-- Lemma 10.3: `R` is nonincreasing during the motion. -/
theorem motion_antitone (R₀ : ℝ) (w g a d e f lam t : Fin 3 → ℝ) (h : Cond w g a d e f lam)
    (h1 : ∀ i, |t i| ≤ 1) (hh : HeightGe 0.63 (t 0) (t 1) (t 2)) :
    AntitoneOn (fun s => zeroScore R₀ w g a d e f (path t s)) {s | 0 ≤ s ∧ ∀ i, path t s i ≤ 1/2} := by
  intro u hu v hv huv
  have p2 : ∀ i, 1 - t i ≤ 2 := fun i => by linarith [(abs_le.1 (h1 i)).1]
  have p0 : ∀ i, 0 < 1 - t i := fun i => by
    have := hu.2 i; unfold path at this
    exact (mul_pos_iff_of_pos_left (exp_pos (-u))).1 (by linarith)
  have eu : exp (-u) ≤ 1 := exp_le_one_iff.2 (by linarith [hu.1])
  have e1 : path t v = fun i => 1 - exp (-(v - u)) * (exp (-u) * (1 - t i)) := by
    funext i; unfold path; rw [← mul_assoc, ← exp_add]; congr 3; ring
  have e2 : path t u = fun i => 1 - (exp (-u) * (1 - t i)) := rfl
  show zeroScore R₀ w g a d e f (path t v) ≤ zeroScore R₀ w g a d e f (path t u)
  rw [e1, e2]
  refine step R₀ w g a d e f lam (fun i => exp (-u) * (1 - t i)) h.toTest ?_ (exp_pos _)
    (exp_le_one_iff.2 (by linarith)) ?_ ?_
  · intro i; have := mul_le_mul_of_nonneg_right eu (p0 i).le; have := p2 i; linarith
  · intro i; have := hv.2 i; rw [e1] at this; simp only at this; linarith
  · exact height_scale (exp_pos _) eu (mul_pos (mul_pos (p0 0) (p0 1)) (p0 2)) (by simpa using hh)

end KeplerHand.ThreeRows.Printed
