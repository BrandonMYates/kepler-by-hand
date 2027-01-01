module

public import KeplerHand.Contracts.LongDefs

/-! Chapter 19: the quadratic correction for the edge term. -/

@[expose] public section

namespace KeplerHand.Ch18
open KeplerHand.Long Set

/-! ### Quadratic interpolation along a ray -/

theorem anti_of_deriv {F F' : ℝ → ℝ} {u v : ℝ}
    (h : ∀ x ∈ Icc u v, HasDerivAt F (F' x) x) (hn : ∀ x ∈ Icc u v, F' x ≤ 0) :
    AntitoneOn F (Icc u v) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hn x (interior_subset hx))

/-- A function with nonpositive third derivative is above the quadratic with the same value
and slope at `0` and the same value at `1`. -/
theorem ray {F F1 F2 F3 : ℝ → ℝ} (h0 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt F (F1 x) x)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt F1 (F2 x) x)
    (h2 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt F2 (F3 x) x) (h3 : ∀ x ∈ Icc (0:ℝ) 1, F3 x ≤ 0)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    F 0 + F1 0 * x + (F 1 - F 0 - F1 0) * x ^ 2 ≤ F x := by
  obtain ⟨A, hA⟩ : ∃ A, A = F 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = F1 0 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = F 1 - F 0 - F1 0 := ⟨_, rfl⟩
  rw [← hC, ← hA, ← hB]
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have dE : ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun y => F y - (A + B * y + C * y ^ 2)) (F1 y - (B + 2 * C * y)) y := by
    intro y hy
    have := (h0 y hy).sub ((((hasDerivAt_id y).const_mul B).const_add A).add
      ((hasDerivAt_pow 2 y).const_mul C))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    · simp; ring
    · simp
  have dE1 : ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun y => F1 y - (B + 2 * C * y)) (F2 y - 2 * C) y := by
    intro y hy
    have := (h1 y hy).sub (((hasDerivAt_id y).const_mul (2 * C)).const_add B)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    · simp
    · simp
  have p1 : ∀ y ∈ Icc (0:ℝ) 1, y * (F2 y - 2 * C) - (F1 y - (B + 2 * C * y)) ≤ 0 := by
    intro y hy
    have := anti_of_deriv (F := fun y => y * (F2 y - 2 * C) - (F1 y - (B + 2 * C * y)))
      (F' := fun y => y * F3 y) (u := 0) (v := 1)
      (fun y hy => (((hasDerivAt_id y).mul ((h2 y hy).sub_const (2 * C))).sub
        (dE1 y hy)).congr_deriv (by simp))
      (fun y hy => mul_nonpos_of_nonneg_of_nonpos hy.1 (h3 y hy)) z0 hy hy.1
    simpa [hB] using this
  have p2 : ∀ y ∈ Icc (0:ℝ) 1,
      y * (F1 y - (B + 2 * C * y)) - 2 * (F y - (A + B * y + C * y ^ 2)) ≤ 0 := by
    intro y hy
    have := anti_of_deriv
      (F := fun y => y * (F1 y - (B + 2 * C * y)) - 2 * (F y - (A + B * y + C * y ^ 2)))
      (F' := fun y => y * (F2 y - 2 * C) - (F1 y - (B + 2 * C * y))) (u := 0) (v := 1)
      (fun y hy => (((hasDerivAt_id y).mul (dE1 y hy)).sub
        ((dE y hy).const_mul 2)).congr_deriv (by simp; ring)) p1 z0 hy hy.1
    simpa [hA] using this
  rcases hx0.eq_or_lt with rfl | hx
  · simp [hA]
  have hs : ∀ y ∈ Icc x 1, y ∈ Icc (0:ℝ) 1 := fun y hy => ⟨hx.le.trans hy.1, hy.2⟩
  have p3 := anti_of_deriv (F := fun y => (F y - (A + B * y + C * y ^ 2)) / y ^ 2)
    (F' := fun y => (y * (F1 y - (B + 2 * C * y)) - 2 * (F y - (A + B * y + C * y ^ 2))) / y ^ 3)
    (u := x) (v := 1)
    (fun y hy => by
      have hy0 : y ≠ 0 := (hx.trans_le hy.1).ne'
      refine ((dE y (hs y hy)).div (hasDerivAt_pow 2 y) (pow_ne_zero 2 hy0)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp)
    (fun y hy => div_nonpos_of_nonpos_of_nonneg (p2 y (hs y hy))
      (pow_nonneg (hx.le.trans hy.1) 3))
    (⟨le_rfl, hx1⟩ : x ∈ Icc x 1) (⟨hx1, le_rfl⟩ : (1:ℝ) ∈ Icc x 1) hx1
  have e : F 1 - (A + B * 1 + C * 1 ^ 2) = 0 := by rw [hA, hB, hC]; ring
  simp only [e, zero_div] at p3
  have : 0 < x ^ 2 := by positivity
  have := (div_nonneg_iff.1 p3).resolve_right (by rintro ⟨-, h⟩; linarith)
  linarith [this.1]

/-! ### The function `H` -/

/-- `w = √p`, `p = 16/27 + lam g` -/
noncomputable def wS (l g : ℝ) : ℝ := Real.sqrt (16 / 27 + l * g)
noncomputable def eH (l g : ℝ) : ℝ := g * wS l g - g ^ 2 / wS l g
noncomputable def eH1 (l g : ℝ) : ℝ :=
  wS l g + l * g / (2 * wS l g) - 2 * g / wS l g + l * g ^ 2 / (2 * wS l g ^ 3)
noncomputable def eH2 (l g : ℝ) : ℝ :=
  (l * (1 - l * g / wS l g ^ 2 / 4) - 2 + 2 * (l * g / wS l g ^ 2)
    - 3 * (l * g / wS l g ^ 2) ^ 2 / 4) / wS l g
noncomputable def eH3 (l g : ℝ) : ℝ :=
  l * (3 - 9 * (l * g / wS l g ^ 2) / 2 + 15 * (l * g / wS l g ^ 2) ^ 2 / 8 - 3 * l / 4
    + 3 * l * (l * g / wS l g ^ 2) / 8) / wS l g ^ 3

section
variable {l g : ℝ}

theorem wS_pos (hl : 0 ≤ l) (hg : 0 ≤ g) : 0 < wS l g :=
  Real.sqrt_pos.2 (by positivity)

theorem wS_sq (hl : 0 ≤ l) (hg : 0 ≤ g) : wS l g ^ 2 = 16 / 27 + l * g :=
  Real.sq_sqrt (by positivity)

theorem dwS (hl : 0 ≤ l) (hg : 0 ≤ g) : HasDerivAt (wS l) (l / (2 * wS l g)) g := by
  have h : HasDerivAt (fun g => 16 / 27 + l * g) l g := by
    simpa using ((hasDerivAt_id g).const_mul l).const_add (16 / 27)
  exact h.sqrt (by positivity)

theorem deH (hl : 0 ≤ l) (hg : 0 ≤ g) : HasDerivAt (eH l) (eH1 l g) g := by
  have hw := (wS_pos hl hg).ne'
  refine (((hasDerivAt_id g).mul (dwS hl hg)).sub
    ((hasDerivAt_pow 2 g).div (dwS hl hg) hw)).congr_deriv ?_
  simp only [eH1, id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

theorem deH1 (hl : 0 ≤ l) (hg : 0 ≤ g) : HasDerivAt (eH1 l) (eH2 l g) g := by
  have hw := (wS_pos hl hg).ne'
  have d := dwS hl hg
  have i := hasDerivAt_id g
  refine (((d.add ((i.const_mul l).div (d.const_mul 2) (by simpa using hw))).sub
    ((i.const_mul 2).div d hw)).add
    (((hasDerivAt_pow 2 g).const_mul l).div ((d.pow 3).const_mul 2)
      (by simpa using hw))).congr_deriv ?_
  simp only [eH2, id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  field_simp
  ring

theorem deH2 (hl : 0 ≤ l) (hg : 0 ≤ g) : HasDerivAt (eH2 l) (eH3 l g) g := by
  have hw := (wS_pos hl hg).ne'
  have d := dwS hl hg
  have i := hasDerivAt_id g
  have z : HasDerivAt (fun g => l * g / wS l g ^ 2)
      ((l * wS l g ^ 2 - l * g * l) / wS l g ^ 4) g := by
    refine ((i.const_mul l).div (d.pow 2) (by simpa using hw)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    field_simp
  refine (((((((z.div_const 4).const_sub 1).const_mul l).sub_const 2).add (z.const_mul 2)).sub
    (((z.pow 2).const_mul 3).div_const 4)).div d hw).congr_deriv ?_
  simp only [eH3, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply, Pi.add_apply,
    Pi.sub_apply]
  field_simp
  ring

theorem z_bd (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    0 ≤ l * g / wS l g ^ 2 ∧ l * g / wS l g ^ 2 ≤ 0.51 := by
  have hp : 0 < wS l g ^ 2 := pow_pos (wS_pos hl hg) 2
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hp, wS_sq hl hg]
  nlinarith

theorem eH3_nonneg (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hg : 0 ≤ g) (hg1 : g ≤ 1) : 0 ≤ eH3 l g := by
  obtain ⟨z0, z1⟩ := z_bd hl hl1 hg hg1
  unfold eH3
  apply div_nonneg _ (pow_nonneg (wS_pos hl hg).le 3)
  apply mul_nonneg hl
  nlinarith [sq_nonneg (l * g / wS l g ^ 2), mul_nonneg hl z0]

theorem eH2_le (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    eH2 l g + (l - 11 / 27) / wS l 1 ≤ 0 := by
  obtain ⟨z0, z1⟩ := z_bd hl hl1 hg hg1
  have hw := wS_pos hl hg
  have hw1 := wS_pos hl zero_le_one
  have hle : wS l g ≤ wS l 1 := Real.sqrt_le_sqrt (by nlinarith)
  have h1 : (l - 11 / 27) / wS l 1 ≤ 0.2 / wS l g :=
    calc _ ≤ 0.2 / wS l 1 := div_le_div_of_nonneg_right (by linarith) hw1.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hw hle
  have h2 : eH2 l g ≤ -0.38 / wS l g := by
    unfold eH2
    apply div_le_div_of_nonneg_right _ hw.le
    nlinarith [mul_nonneg hl z0, sq_nonneg (l * g / wS l g ^ 2)]
  have h3 : -0.38 / wS l g + 0.2 / wS l g ≤ 0 := by
    rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hw.le
  linarith

end

/-! ### The corrected term -/

/-- the coefficient of `d²` -/
noncomputable def kap (l : ℝ) : ℝ := (l - 11 / 27) / (2 * wS l 1)
/-- `Û / (√2 lam²)` in the lift parameters -/
noncomputable def eF (l a b : ℝ) : ℝ :=
  eH l (1 - 0.13 * (a + 2 * b)) + kap l * (0.13 * a) ^ 2

theorem dcomp {G u : ℝ → ℝ} {G' u' y : ℝ} (h : HasDerivAt G G' (u y))
    (hu : HasDerivAt u u' y) : HasDerivAt (fun y => G (u y)) (G' * u') y :=
  HasDerivAt.comp y h hu

theorem eF_ray {l ε k : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (he0 : 0 ≤ ε) (he1 : ε ≤ 0.26)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ 2 * eH l 1 + 2 * (1 - x) * x * (eH l 1 - ε / 2 * eH1 l 1)
        + x ^ 2 * (eH l (1 - ε) + k) ≤ eH l (1 - ε * x) + k * x ^ 2 := by
  have hb : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ 1 - ε * y ∧ 1 - ε * y ≤ 1 := by
    intro y hy
    have := mul_nonneg he0 hy.1
    have : ε * y ≤ 0.26 * 1 := mul_le_mul he1 hy.2 hy.1 (by norm_num)
    constructor <;> linarith
  have hi : ∀ y : ℝ, HasDerivAt (fun y => 1 - ε * y) (-ε) y := by
    intro y
    simpa using ((hasDerivAt_id y).const_mul ε).const_sub 1
  have h := ray (F := fun y => eH l (1 - ε * y)) (F1 := fun y => eH1 l (1 - ε * y) * (-ε))
    (F2 := fun y => eH2 l (1 - ε * y) * (-ε) * (-ε))
    (F3 := fun y => eH3 l (1 - ε * y) * (-ε) * (-ε) * (-ε))
    (fun y hy => dcomp (u := fun y => 1 - ε * y) (deH hl (hb y hy).1) (hi y))
    (fun y hy => (dcomp (u := fun y => 1 - ε * y) (deH1 hl (hb y hy).1) (hi y)).mul_const _)
    (fun y hy => ((dcomp (u := fun y => 1 - ε * y) (deH2 hl (hb y hy).1) (hi y)).mul_const _).mul_const _)
    (fun y hy => by
      have := mul_nonneg (eH3_nonneg hl hl1 (hb y hy).1 (hb y hy).2) (pow_nonneg he0 3)
      nlinarith) hx0 hx1
  simp only [mul_zero, sub_zero, mul_one] at h
  nlinarith [h]

theorem eF_line {l a b : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a + b) (hab : a + b ≤ 1) :
    a * eF l (a + b) 0 + b * eF l 0 (a + b) ≤ (a + b) * eF l a b := by
  obtain ⟨s, hsd⟩ : ∃ s, s = a + b := ⟨_, rfl⟩
  rw [← hsd] at hs hab ⊢
  have hg : ∀ y ∈ Icc (0:ℝ) (0.13 * s), 0 ≤ 1 - 0.26 * s + y ∧ 1 - 0.26 * s + y ≤ 1 := by
    intro y hy
    constructor <;> linarith [hy.1, hy.2]
  have hi : ∀ y : ℝ, HasDerivAt (fun y => 1 - 0.26 * s + y) 1 y := fun y => by
    simpa using (hasDerivAt_id y).const_add (1 - 0.26 * s)
  have d1 : ∀ y ∈ Icc (0:ℝ) (0.13 * s), HasDerivAt
      (fun y => eH l (1 - 0.26 * s + y) + kap l * y ^ 2)
      (eH1 l (1 - 0.26 * s + y) + 2 * kap l * y) y := by
    intro y hy
    refine (((deH hl (hg y hy).1).comp y (hi y)).add
      ((hasDerivAt_pow 2 y).const_mul (kap l))).congr_deriv ?_
    simp; ring
  have d2 : ∀ y ∈ Icc (0:ℝ) (0.13 * s), HasDerivAt
      (fun y => eH1 l (1 - 0.26 * s + y) + 2 * kap l * y)
      (eH2 l (1 - 0.26 * s + y) + 2 * kap l) y := by
    intro y hy
    refine (((deH1 hl (hg y hy).1).comp y (hi y)).add
      ((hasDerivAt_id y).const_mul (2 * kap l))).congr_deriv ?_
    simp
  have hk : 2 * kap l = (l - 11 / 27) / wS l 1 := by
    unfold kap; field_simp
  have hc := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0:ℝ) (0.13 * s))
    (fun y hy => (d1 y hy).continuousAt.continuousWithinAt)
    (fun y hy => (d1 y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => (d2 y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => by
      rw [hk]
      exact eH2_le hl hl1 (hg y (interior_subset hy)).1 (hg y (interior_subset hy)).2)
  have h := hc.2 (show (0.13 * s) ∈ Icc (0:ℝ) (0.13 * s) from ⟨by positivity, le_rfl⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) (0.13 * s) from ⟨le_rfl, by positivity⟩)
    (div_nonneg ha hs.le) (div_nonneg hb hs.le) (by rw [← add_div, ← hsd, div_self hs.ne'])
  simp only [smul_eq_mul] at h
  have e : a / s * (0.13 * s) + b / s * 0 = 0.13 * a := by field_simp; ring
  rw [e] at h
  have e1 : 1 - 0.13 * (a + 2 * b) = 1 - 0.26 * s + 0.13 * a := by rw [hsd]; ring
  have e2 : 1 - 0.13 * (s + 2 * 0) = 1 - 0.26 * s + 0.13 * s := by ring
  have e3 : 1 - 0.13 * (0 + 2 * s) = 1 - 0.26 * s + 0 := by ring
  unfold eF
  rw [e1, e2, e3, mul_zero]
  have h' := mul_le_mul_of_nonneg_left h hs.le
  refine le_trans (le_of_eq ?_) h'
  field_simp

/-- Section 2: the two-draw bound for the corrected term. -/
theorem eF_draw {l a b : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) :
    (1 - a - b) ^ 2 * eF l 0 0 + a ^ 2 * eF l 1 0 + b ^ 2 * eF l 0 1
      + 2 * (1 - a - b) * a * (eF l 0 0 - 0.065 * eH1 l 1)
      + 2 * (1 - a - b) * b * (eF l 0 0 - 0.13 * eH1 l 1)
      + a * b * (eF l 1 0 + eF l 0 1) ≤ eF l a b := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hs
  · have : a = 0 := by linarith
    have : b = 0 := by linarith
    subst_vars
    simp
  have h := eF_line hl hl1 ha hb hs hab
  have hA := eF_ray (ε := 0.13) (k := kap l * 0.13 ^ 2) hl hl1 (by norm_num) (by norm_num)
    hs.le hab
  have hB := eF_ray (ε := 0.26) (k := 0) hl hl1 (by norm_num) (by norm_num) hs.le hab
  have o : eF l 0 0 = eH l 1 := by unfold eF; norm_num
  have oA : eF l 1 0 = eH l (1 - 0.13) + kap l * 0.13 ^ 2 := by unfold eF; norm_num
  have oB : eF l 0 1 = eH l (1 - 0.26) + 0 := by unfold eF; norm_num
  have sA : eF l (a + b) 0 = eH l (1 - 0.13 * (a + b)) + kap l * 0.13 ^ 2 * (a + b) ^ 2 := by
    unfold eF
    rw [show (1:ℝ) - 0.13 * (a + b + 2 * 0) = 1 - 0.13 * (a + b) by ring]; ring
  have sB : eF l 0 (a + b) = eH l (1 - 0.26 * (a + b)) + 0 * (a + b) ^ 2 := by
    unfold eF
    rw [show (1:ℝ) - 0.13 * (0 + 2 * (a + b)) = 1 - 0.26 * (a + b) by ring]; ring
  rw [← sA, ← oA, ← o] at hA
  rw [← sB, ← oB, ← o] at hB
  refine le_of_mul_le_mul_left (le_trans ?_ h) hs
  refine le_trans (le_of_eq ?_)
    (add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb))
  ring

/-! ### The edge term itself -/

theorem eH_eq {l g : ℝ} (hl : 0 ≤ l) (hg : 0 ≤ g) :
    eH l g = g * (16 / 27 + l * g - g) / wS l g := by
  have hw := (wS_pos hl hg).ne'
  unfold eH
  rw [← wS_sq hl hg]
  field_simp

theorem edgeU_eq {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hf : 0 ≤ f) :
    edgeU a b f = Real.sqrt 2 * (0.6 * f) ^ 2 * (eH (0.6 * f) (1 - 0.13 * (a + 2 * b)) /
      Real.sqrt (1 - (0.13 * a / (1 - 0.13 * (a + 2 * b))) ^ 2)) := by
  obtain ⟨l, hl⟩ : ∃ l, l = 0.6 * f := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - 0.13 * (a + 2 * b) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hg0 : 0.74 ≤ g := by rw [hg]; linarith
  have hgp : 0 < g := by linarith
  have hw := wS_pos hl0 hgp.le
  have hw2 := wS_sq hl0 hgp.le
  have hz : 0 < 1 - (0.13 * a / g) ^ 2 := by
    have h1 : 0.13 * a / g < 1 := by rw [div_lt_one hgp]; linarith
    have h0 : 0 ≤ 0.13 * a / g := by positivity
    nlinarith
  have hr := Real.sqrt_pos.2 hz
  have hr2 := Real.sq_sqrt hz.le
  have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : Real.sqrt (2 * (1 - lt a b f) * (1 - lX a b) * (1 - lY b)) =
      wS l g * g * Real.sqrt (1 - (0.13 * a / g) ^ 2) / Real.sqrt 2 := by
    rw [← Real.sqrt_sq (show 0 ≤ wS l g * g * Real.sqrt (1 - (0.13 * a / g) ^ 2) / Real.sqrt 2
      by positivity)]
    congr 1
    rw [div_pow, mul_pow, mul_pow, hr2, h22, hw2]
    have e : g ^ 2 * (1 - (0.13 * a / g) ^ 2) = g ^ 2 - (0.13 * a) ^ 2 := by field_simp
    rw [mul_assoc (16 / 27 + l * g), e, hg, hl]
    unfold lt lX lY
    ring
  rw [← hl, ← hg, eH_eq hl0 hgp.le]
  unfold edgeU
  rw [hden]
  have n1 : 11 / 27 - lt a b f = l * g := by unfold lt; rw [hl, hg]; ring
  have n2 : lX a b + lY b - 1 - lt a b f = 16 / 27 + l * g - g := by
    unfold lt lX lY; rw [hl, hg]; ring
  rw [n1, n2]
  field_simp

/-- Section 1: `U ≥ Û`. -/
theorem edgeU_ge {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hf : 0 ≤ f)
    (hf1 : f ≤ 1) :
    Real.sqrt 2 * (0.6 * f) ^ 2 * eF (0.6 * f) a b ≤ edgeU a b f := by
  rw [edgeU_eq ha hb hab hf]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold eF kap
  obtain ⟨l, hl⟩ : ∃ l, l = 0.6 * f := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - 0.13 * (a + 2 * b) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 0.13 * a := ⟨_, rfl⟩
  rw [← hl, ← hg, ← hd]
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hl1 : l ≤ 0.6 := by rw [hl]; linarith
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hdv : d ≤ 1 - g := by rw [hg, hd]; linarith
  have hg0 : 0.74 ≤ g := by rw [hg]; linarith
  have hg1 : g ≤ 1 := by rw [hg]; linarith
  have hgp : 0 < g := by linarith
  have hw := wS_pos hl0 hgp.le
  have hw2 := wS_sq hl0 hgp.le
  have hw1 := wS_pos hl0 zero_le_one
  have hw12 := wS_sq hl0 zero_le_one
  have hle : wS l g ≤ wS l 1 := Real.sqrt_le_sqrt (by nlinarith)
  rw [eH_eq hl0 hgp.le]
  obtain ⟨z, hz⟩ : ∃ z, z = (d / g) ^ 2 := ⟨_, rfl⟩
  have hdz : d ^ 2 = z * g ^ 2 := by rw [hz]; field_simp
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hz1 : z < 1 := by
    have h1 : d / g < 1 := by rw [div_lt_one hgp]; linarith
    have h0 : 0 ≤ d / g := by positivity
    rw [hz]; nlinarith
  rw [← hz, hdz]
  obtain ⟨r, hrd⟩ : ∃ r, r = Real.sqrt (1 - z) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrd]; exact Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = 1 - z := by rw [hrd]; exact Real.sq_sqrt (by linarith)
  have hr1 : r ≤ 1 := by nlinarith
  rw [← hrd]
  -- `1/r - 1` lies between `z/2` and `z/(2 r²)`
  have b1 : z / 2 ≤ 1 / r - 1 := by
    rw [show 1 / r - 1 = (1 - r) / r by field_simp, le_div_iff₀ hr]
    nlinarith
  have b2 : 1 / r - 1 ≤ z / (2 * r ^ 2) := by
    rw [show 1 / r - 1 = (1 - r) / r by field_simp, div_le_div_iff₀ hr (by positivity)]
    have : 0 ≤ r * (1 - r) ^ 2 := by positivity
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = 16 / 27 + l * g - g := ⟨_, rfl⟩
  rw [← hq]
  suffices h : (l - 11 / 27) / (2 * wS l 1) * (z * g ^ 2) ≤ g * q / wS l g * (1 / r - 1) by
    have e : g * q / wS l g / r = g * q / wS l g + g * q / wS l g * (1 / r - 1) := by
      field_simp; ring
    rw [e]; linarith
  have hqe : q = g * (l - 11 / 27) + 16 / 27 * (1 - g) := by rw [hq]; ring
  rcases le_or_gt 0 q with hq0 | hq0
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left b1 (by positivity))
    rcases le_or_gt l (11 / 27) with hlK | hlK
    · refine le_trans (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)) ?_
      positivity
    · have h1 : (l - 11 / 27) / wS l 1 ≤ (l - 11 / 27) / wS l g :=
        div_le_div_of_nonneg_left (by linarith) hw hle
      have h2 : g * (l - 11 / 27) / wS l g ≤ q / wS l g :=
        div_le_div_of_nonneg_right (by rw [hqe]; linarith) hw.le
      calc _ = (l - 11 / 27) / wS l 1 * (z * g ^ 2 / 2) := by field_simp
        _ ≤ (l - 11 / 27) / wS l g * (z * g ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = g * (l - 11 / 27) / wS l g * (g * z / 2) := by field_simp
        _ ≤ q / wS l g * (g * z / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by field_simp
  · obtain ⟨β, hβ⟩ : ∃ β, β = 11 / 27 - l := ⟨_, rfl⟩
    have hβ0 : 0 < β := by
      rw [hβ]
      nlinarith
    -- `g w(1) ≤ w(g)`
    have h1 : g * wS l 1 ≤ wS l g := by
      apply le_of_sq_le_sq _ hw.le
      rw [mul_pow, hw2, hw12]
      nlinarith [mul_nonneg hl0 hgp.le]
    have h2 : -q ≤ β * g * r ^ 2 * g := by
      have e : -q = g * β - 16 / 27 * (1 - g) := by rw [hqe, hβ]; ring
      rw [hr2, e]
      have e2 : β * g * (1 - z) * g = β * (g ^ 2 - d ^ 2) := by rw [hdz]; ring
      rw [e2]
      have h3 : g * (1 - g) + d ^ 2 ≤ 1 - g := by nlinarith
      have h4 : β * (g * (1 - g) + d ^ 2) ≤ β * (1 - g) := mul_le_mul_of_nonneg_left h3 hβ0.le
      have h5 : β * (1 - g) ≤ 16 / 27 * (1 - g) :=
        mul_le_mul_of_nonneg_right (by rw [hβ]; linarith) (by linarith)
      nlinarith
    have h6 : g * (-q) / wS l g * (1 / r - 1) ≤ β / (2 * wS l 1) * (z * g ^ 2) := by
      calc _ ≤ g * (-q) / wS l g * (z / (2 * r ^ 2)) :=
            mul_le_mul_of_nonneg_left b2 (div_nonneg (by nlinarith) hw.le)
        _ ≤ g * (β * g * r ^ 2 * g) / wS l g * (z / (2 * r ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hgp.le) hw.le
        _ = β * (z * g ^ 2) / 2 * (g / wS l g) := by field_simp
        _ ≤ β * (z * g ^ 2) / 2 * (1 / wS l 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_div_iff₀ hw hw1]; linarith
        _ = _ := by field_simp
    have e3 : (l - 11 / 27) / (2 * wS l 1) * (z * g ^ 2) =
        -(β / (2 * wS l 1) * (z * g ^ 2)) := by rw [hβ]; ring
    have e4 : g * q / wS l g * (1 / r - 1) = -(g * (-q) / wS l g * (1 / r - 1)) := by ring
    rw [e3, e4]
    linarith

/-- The mixed entries of Chapter 20 are those of `Û`. -/
theorem edgeMix_eq {β f : ℝ} (hf : 0 ≤ f) :
    edgeMix β f = Real.sqrt 2 * (0.6 * f) ^ 2 * (eF (0.6 * f) 0 0 - β * eH1 (0.6 * f) 1) := by
  have hl : 0 ≤ 0.6 * f := by positivity
  have hw := wS_pos hl zero_le_one
  have hw2 := wS_sq hl zero_le_one
  have o : eF (0.6 * f) 0 0 = eH (0.6 * f) 1 := by unfold eF; norm_num
  rw [o]
  have hs : Real.sqrt (16 / 27 + 0.6 * f) = wS (0.6 * f) 1 := by unfold wS; rw [mul_one]
  unfold edgeMix
  simp only [hs]
  rw [mul_one] at hw2
  unfold eH eH1
  obtain ⟨w, hwd⟩ : ∃ w, w = wS (0.6 * f) 1 := ⟨_, rfl⟩
  rw [← hwd] at hw hw2 ⊢
  have e : 0.6 * f = w ^ 2 - 16 / 27 := by linarith
  rw [e, show 16 / 27 + (w ^ 2 - 16 / 27) = w ^ 2 by ring]
  field_simp
  ring

/-- The corrected entry at `A`. -/
theorem entA_eq {f : ℝ} (hf : 0 ≤ f) :
    Real.sqrt (1 - (0.13 / 0.87) ^ 2) * edgeU 1 0 f + 0.13 ^ 2 / 2 * edgeU 0 0 f =
      Real.sqrt 2 * (0.6 * f) ^ 2 * eF (0.6 * f) 1 0 := by
  have hl : 0 ≤ 0.6 * f := by positivity
  have hw := wS_pos hl zero_le_one
  rw [edgeU_eq (by norm_num) (by norm_num) (by norm_num) hf,
    edgeU_eq (by norm_num) (by norm_num) (by norm_num) hf]
  have e1 : (1:ℝ) - 0.13 * (1 + 2 * 0) = 0.87 := by norm_num
  have e0 : (1:ℝ) - 0.13 * (0 + 2 * 0) = 1 := by norm_num
  unfold eF kap
  rw [e1, e0, eH_eq hl zero_le_one]
  have hr : 0 < Real.sqrt (1 - (0.13 / 0.87) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  rw [show (0.13 * 1 / 0.87 : ℝ) = 0.13 / 0.87 by norm_num]
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, Real.sqrt_one, div_one, mul_one]
  field_simp
  ring

theorem entB_eq {b f : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hf : 0 ≤ f) :
    edgeU 0 b f = Real.sqrt 2 * (0.6 * f) ^ 2 * eF (0.6 * f) 0 b := by
  rw [edgeU_eq le_rfl hb (by linarith) hf]
  unfold eF
  simp

theorem edgeRay : EdgeRay := by
  intro a b f ha hb hab hf hf1
  refine le_trans ?_ (edgeU_ge ha hb hab hf hf1)
  have h := mul_le_mul_of_nonneg_left
    (eF_draw (l := 0.6 * f) (by positivity) (by linarith) ha hb hab)
    (show 0 ≤ Real.sqrt 2 * (0.6 * f) ^ 2 by positivity)
  refine le_trans (le_of_eq ?_) h
  have u0 : entU 0 f = Real.sqrt 2 * (0.6 * f) ^ 2 * eF (0.6 * f) 0 0 :=
    entB_eq le_rfl zero_le_one hf
  have u1 : entU 1 f = Real.sqrt 2 * (0.6 * f) ^ 2 * eF (0.6 * f) 1 0 := entA_eq hf
  have u2 : entU 2 f = Real.sqrt 2 * (0.6 * f) ^ 2 * eF (0.6 * f) 0 1 :=
    entB_eq zero_le_one le_rfl hf
  have u3 : entU 3 f = _ := edgeMix_eq (β := 0.065) hf
  have u4 : entU 4 f = _ := edgeMix_eq (β := 0.13) hf
  simp only [draw, u0, u1, u2, u3, u4]
  ring

end KeplerHand.Ch18
