module

public import Mathlib

/-! Chapter 2, Section 4, "One angle at a time": the loss rate `L₁` and the function `m`.
In `d = 2u+u²`, `e = 2v+v²` (so `x² = 1 + d`) the text's functions are
`L₁ = 2 x y F /(√B P₀)`, `F = 1+d+e`, `B = 2+d+e-d²-e²+de`, `P₀ = 3+2(d+e)-(d-e)²`, and
`m = L₁(·,0) = 2/((3-d)√(2-d))`. `ld`, `le'`, `lde` are the derivatives of `log L₁`.
`L1_le`: `L₁(u,v) ≤ m(u) + m(v) - ρ`, from the negative mixed derivative (`mixed_neg`).
`m_le_one`, `m_le_two`: the bounds `ρ + .88 u` and `ρ + .55 u + 1.24 u²`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ch2A

noncomputable section

def Bz (d e : ℝ) : ℝ := 2 + d + e - d ^ 2 - e ^ 2 + d * e
def Pz (d e : ℝ) : ℝ := 3 + 2 * (d + e) - (d - e) ^ 2
def Lz (d e : ℝ) : ℝ := 2 * √(1 + d) * √(1 + e) * (1 + d + e) / (√(Bz d e) * Pz d e)
def mz (d : ℝ) : ℝ := 2 / ((3 - d) * √(2 - d))

/-- `∂_e log L₁`; `∂_d log L₁` is `le' e d` -/
def le' (d e : ℝ) : ℝ := 1 / (1 + d + e) + 1 / (2 * (1 + e)) - (1 - 2 * e + d) / (2 * Bz d e) -
  (2 + 2 * (d - e)) / Pz d e
/-- `∂_d ∂_e log L₁` -/
def lde (d e : ℝ) : ℝ := -1 / (1 + d + e) ^ 2 - 2 / Pz d e + 4 * (1 - (d - e) ^ 2) / Pz d e ^ 2 -
  1 / (2 * Bz d e) + (1 - 2 * d + e) * (1 - 2 * e + d) / (2 * Bz d e ^ 2)

variable {d e : ℝ}

theorem Bz_comm (d e : ℝ) : Bz d e = Bz e d := by unfold Bz; ring
theorem Pz_comm (d e : ℝ) : Pz d e = Pz e d := by unfold Pz; ring
theorem Lz_comm (d e : ℝ) : Lz d e = Lz e d := by
  unfold Lz; rw [Bz_comm, Pz_comm, show 1 + d + e = 1 + e + d by ring]; ring

theorem Bz_ge (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) : 2 ≤ Bz d e := by
  unfold Bz; nlinarith [mul_nonneg d0 e0]
theorem Pz_ge (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) : 3 ≤ Pz d e := by
  unfold Pz; nlinarith [mul_nonneg d0 e0]
theorem Lz_pos (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) : 0 < Lz d e := by
  have := Bz_ge d0 d1 e0 e1
  have := Pz_ge d0 d1 e0 e1
  have := Real.sqrt_pos.2 (by linarith : 0 < Bz d e)
  unfold Lz; positivity

theorem Bz_deriv (d e : ℝ) : HasDerivAt (fun e => Bz d e) (1 - 2 * e + d) e := by
  have h := hasDerivAt_id e
  refine (((((h.const_add (2 + d)).sub_const (d ^ 2)).sub (h.pow 2)).add
    (h.const_mul d))).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  · simp
  · intro e; simp [Bz]
theorem Pz_deriv (d e : ℝ) : HasDerivAt (fun e => Pz d e) (2 + 2 * (d - e)) e := by
  have h := hasDerivAt_id e
  refine ((((h.const_add d).const_mul 2).const_add 3).sub ((h.const_sub d).pow 2)).congr_deriv ?_
  simp

/-- `∂_e L₁ = L₁ ∂_e log L₁` -/
theorem Lz_deriv (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
    HasDerivAt (fun e => Lz d e) (Lz d e * le' d e) e := by
  have B0 := Bz_ge d0 d1 e0 e1
  have P0 := Pz_ge d0 d1 e0 e1
  have s0 := Real.sqrt_pos.2 (by linarith : 0 < Bz d e)
  have s2 := Real.sq_sqrt (by linarith : 0 ≤ Bz d e)
  have t0 := Real.sqrt_pos.2 (by linarith : 0 < 1 + e)
  have t2 := Real.sq_sqrt (by linarith : 0 ≤ 1 + e)
  have h := hasDerivAt_id e
  have a := (((h.const_add 1).sqrt (by simp only [id]; linarith)).const_mul (2 * √(1 + d))).mul
    (h.const_add (1 + d))
  have b := ((Bz_deriv d e).sqrt (by linarith)).mul (Pz_deriv d e)
  have b0 : √(Bz d e) * Pz d e ≠ 0 := by positivity
  refine (a.div b b0).congr_deriv ?_
  simp only [id, Pi.mul_apply]
  unfold Lz le'
  have F0 : 0 < 1 + d + e := by linarith
  have t3 : 1 + e = √(1 + e) ^ 2 := t2.symm
  have s3 : Bz d e = √(Bz d e) ^ 2 := s2.symm
  generalize √(1 + e) = t at *
  generalize √(Bz d e) = s at *
  generalize Pz d e = P at *
  rw [s3, show 2 * (1 + e) = 2 * t ^ 2 by rw [← t3]]
  field_simp
  ring

/-- `∂_d` of `∂_e log L₁` -/
theorem le_deriv (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
    HasDerivAt (fun d => le' d e) (lde d e) d := by
  have B0 := Bz_ge d0 d1 e0 e1
  have P0 := Pz_ge d0 d1 e0 e1
  have h := hasDerivAt_id d
  have F0 : 1 + d + e ≠ 0 := by positivity
  have dB : HasDerivAt (fun d => Bz d e) (1 - 2 * d + e) d := by
    simpa only [Bz_comm] using Bz_deriv e d
  have dP : HasDerivAt (fun d => Pz d e) (2 + 2 * (e - d)) d := by
    simpa only [Pz_comm] using Pz_deriv e d
  have a := ((hasDerivAt_const d (1:ℝ)).div ((h.const_add 1).add_const e) F0)
  have b := (h.const_add (1 - 2 * e)).div (dB.const_mul 2) (by positivity)
  have c := (((h.sub_const e).const_mul 2).const_add 2).div dP (by positivity)
  refine (((a.add_const (1 / (2 * (1 + e)))).sub b).sub c).congr_deriv ?_
  simp only [id]
  unfold lde
  have : 0 < 1 + d + e := by positivity
  generalize Bz d e = B at *
  generalize Pz d e = P at *
  field_simp
  ring

/-- `l_de < -1/F²` -/
theorem lde_lt (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
    lde d e < -1 / (1 + d + e) ^ 2 := by
  have B0 := Bz_ge d0 d1 e0 e1
  have P0 := Pz_ge d0 d1 e0 e1
  have n1 : (1 - 2 * d + e) * (1 - 2 * e + d) ≤ 1 := by
    have : (1 - 2 * d + e) * (1 - 2 * e + d) ≤ (1 - (d + e) / 2) ^ 2 := by
      nlinarith [sq_nonneg (d - e)]
    nlinarith
  have h1 : 4 * (1 - (d - e) ^ 2) / Pz d e ^ 2 < 2 / Pz d e := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 4 * (1 - (d - e) ^ 2) ≤ 4 := by nlinarith [sq_nonneg (d - e)]
    nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ Pz d e)]
  have h2 : (1 - 2 * d + e) * (1 - 2 * e + d) / (2 * Bz d e ^ 2) < 1 / (2 * Bz d e) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right n1 (by linarith : 0 ≤ 2 * Bz d e)]
  unfold lde; linarith

/-- `(l_d + l_e)/2 ∈ (0, 1/F)` -/
theorem mean_bounds (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
    0 < (le' e d + le' d e) / 2 ∧ (le' e d + le' d e) / 2 < 1 / (1 + d + e) := by
  have B0 := Bz_ge d0 d1 e0 e1
  have P0 := Pz_ge d0 d1 e0 e1
  have F0 : 0 < 1 + d + e := by linarith
  have form : (le' e d + le' d e) / 2 = 1 / (1 + d + e) + 1 / (4 * (1 + d)) + 1 / (4 * (1 + e)) -
      2 / Pz d e - (2 - d - e) / (4 * Bz d e) := by
    unfold le'
    rw [Bz_comm e d, Pz_comm e d, show 1 + e + d = 1 + d + e by ring]
    generalize Bz d e = B at *
    generalize Pz d e = P at *
    field_simp
    ring
  have P2F : 2 * (1 + d + e) < Pz d e := by unfold Pz; nlinarith
  have a1 : 2 / Pz d e < 1 / (1 + d + e) := by
    rw [div_lt_div_iff₀ (by linarith) F0]; linarith
  have a2 : 0.155 ≤ 1 / (4 * (1 + d)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have a3 : 0.155 ≤ 1 / (4 * (1 + e)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have a4 : (2 - d - e) / (4 * Bz d e) ≤ 0.25 := by rw [div_le_iff₀ (by positivity)]; linarith
  have a5 : 0 < (2 - d - e) / (4 * Bz d e) := div_pos (by linarith) (by positivity)
  have a6 : 1 / (4 * (1 + d)) + 1 / (4 * (1 + e)) ≤ 2 / Pz d e := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by linarith)]
    have id : Pz d e = 4 * (1 + d) * (1 + e) - (1 + d + e) ^ 2 := by unfold Pz; ring
    have am : 4 * (1 + d) * (1 + e) ≤ (2 + d + e) ^ 2 := by nlinarith [sq_nonneg (d - e)]
    have : (2 + d + e) * Pz d e ≤ 8 * (1 + d) * (1 + e) := by
      rw [id]; nlinarith [mul_nonneg d0 e0, mul_le_mul_of_nonneg_left am (by linarith : 0 ≤ d + e)]
    nlinarith
  rw [form]
  constructor <;> linarith

/-- the mixed derivative of `L₁` is negative -/
theorem mixed_neg (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
    lde d e + le' e d * le' d e < 0 := by
  have h := lde_lt d0 d1 e0 e1
  obtain ⟨m0, m1⟩ := mean_bounds d0 d1 e0 e1
  have : le' e d * le' d e ≤ ((le' e d + le' d e) / 2) ^ 2 := by
    nlinarith [sq_nonneg (le' e d - le' d e)]
  have : ((le' e d + le' d e) / 2) ^ 2 < (1 / (1 + d + e)) ^ 2 :=
    pow_lt_pow_left₀ m1 m0.le two_ne_zero
  have : (1 / (1 + d + e)) ^ 2 = -(-1 / (1 + d + e) ^ 2) := by rw [div_pow]; ring
  linarith

/-- integrating twice -/
theorem Lz_split (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
    Lz d e ≤ Lz d 0 + Lz 0 e - Lz 0 0 := by
  have z1 : (0:ℝ) ≤ 0.5876 := by norm_num
  have A (e : ℝ) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
      AntitoneOn (fun d => Lz d e * le' d e) (Icc 0 0.5876) := by
    have D (d : ℝ) (hd : d ∈ Icc (0:ℝ) 0.5876) : HasDerivAt (fun d => Lz d e * le' d e)
        (Lz d e * (lde d e + le' e d * le' d e)) d := by
      have a : HasDerivAt (fun d => Lz d e) (Lz d e * le' e d) d := by
        have := Lz_deriv e0 e1 hd.1 hd.2
        simpa only [Lz_comm e] using this
      refine (a.mul (le_deriv hd.1 hd.2 e0 e1)).congr_deriv (by ring)
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun d hd => (D d hd).continuousAt.continuousWithinAt)
      (fun d hd => (D d (interior_subset hd)).hasDerivWithinAt)
      (fun d hd => mul_nonpos_of_nonneg_of_nonpos
        (Lz_pos (interior_subset hd).1 (interior_subset hd).2 e0 e1).le
        (mixed_neg (interior_subset hd).1 (interior_subset hd).2 e0 e1).le)
  have G : AntitoneOn (fun e => Lz d e - Lz 0 e) (Icc 0 0.5876) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun e he => ((Lz_deriv d0 d1 he.1 he.2).sub
        (Lz_deriv le_rfl z1 he.1 he.2)).continuousAt.continuousWithinAt)
      (fun e he => ((Lz_deriv d0 d1 (interior_subset he).1 (interior_subset he).2).sub
        (Lz_deriv le_rfl z1 (interior_subset he).1 (interior_subset he).2)).hasDerivWithinAt)
      (fun e he => by
        have := A e (interior_subset he).1 (interior_subset he).2 ⟨le_rfl, z1⟩ ⟨d0, d1⟩ d0
        simp only at this
        linarith)
  have := G ⟨le_rfl, z1⟩ ⟨e0, e1⟩ e0
  simp only at this
  linarith

theorem Lz_zero (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) : Lz d 0 = mz d := by
  have : Bz d 0 = (1 + d) * (2 - d) := by unfold Bz; ring
  have a := Real.sqrt_pos.2 (by linarith : 0 < 1 + d)
  have b := Real.sqrt_pos.2 (by linarith : 0 < 2 - d)
  have a2 := Real.sq_sqrt (by linarith : 0 ≤ 1 + d)
  have p : Pz d 0 = (1 + d) * (3 - d) := by unfold Pz; ring
  have c : 0 < 3 - d := by linarith
  have c' : 0 < 1 + d := by linarith
  rw [Lz, mz, this, p, Real.sqrt_mul (by linarith), add_zero, Real.sqrt_one, add_zero]
  field_simp

theorem mz_zero : mz 0 = √2 / 3 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have : 0 < √2 := by positivity
  unfold mz; rw [sub_zero, sub_zero]; field_simp; linarith

/-- `L₁(u,v) ≤ m(u) + m(v) - ρ` -/
theorem L1_le (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) (e0 : 0 ≤ e) (e1 : e ≤ 0.5876) :
    Lz d e ≤ mz d + mz e - √2 / 3 := by
  have := Lz_split d0 d1 e0 e1
  rwa [Lz_comm 0 e, Lz_zero d0 d1, Lz_zero e0 e1, Lz_zero le_rfl (by norm_num), mz_zero] at this

/-! ### The series of `m` in `d`
`m(d) = ρ + (7√2/36) d + m₂(d) d²`. All coefficients of the series are positive, so `m₂` increases
and its largest value is at the endpoint. This is read off from its closed form in `R = √(2-d)`,
where every term decreases in `R` and in `3 - d`. -/

def m2 (d : ℝ) : ℝ := 2 / 3 * (1 / (3 * (√2 * √(2 - d) * (√2 + √(2 - d)))) +
  1 / (3 * ((3 - d) * √(2 - d))) +
  (1 / (2 * √(2 - d)) + 1 / (4 * √2)) / (√2 + √(2 - d)) ^ 2)

theorem mz_series (d1 : d ≤ 0.5876) : mz d = √2 / 3 + 7 * √2 / 36 * d + m2 d * d ^ 2 := by
  have r := Real.sqrt_pos.2 (by linarith : 0 < 2 - d)
  have r2 := Real.sq_sqrt (by linarith : 0 ≤ 2 - d)
  have s0 : 0 < √2 := by positivity
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have t : 0 < 3 - d := by linarith
  unfold mz m2
  generalize √(2 - d) = R at *
  generalize √2 = s at *
  have e : d = 2 - R ^ 2 := by linarith
  subst e
  have t' : 0 < 1 + R ^ 2 := by linarith
  have q : 3 - (2 - R ^ 2) = 1 + R ^ 2 := by ring
  rw [q]
  field_simp
  have s3 : s ^ 3 = 2 * s := by rw [pow_succ, s2]
  have s4 : s ^ 4 = 4 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, s2]; norm_num
  have s5 : s ^ 5 = 4 * s := by rw [pow_succ, s4]
  ring_nf
  simp only [s2, s3, s4, s5]
  ring

theorem m2_bounds (d0 : 0 ≤ d) (d1 : d ≤ 0.5876) : 0 ≤ m2 d ∧ m2 d ≤ 0.1873 := by
  have r1 : 1.1884 ≤ √(2 - d) := Real.le_sqrt_of_sq_le (by norm_num at *; linarith)
  have s1 : 1.4142 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have t : 2.4124 ≤ 3 - d := by norm_num at *; linarith
  unfold m2
  generalize √(2 - d) = R at *
  generalize √2 = s at *
  generalize 3 - d = T at *
  have R0 : 0 < R := by linarith
  have s0 : 0 < s := by linarith
  have T0 : 0 < T := by linarith
  refine ⟨by positivity, ?_⟩
  have h1 : 1 / (3 * (s * R * (s + R))) ≤ 1 / (3 * (1.4142 * 1.1884 * (1.4142 + 1.1884))) := by
    gcongr
  have h2 : 1 / (3 * (T * R)) ≤ 1 / (3 * (2.4124 * 1.1884)) := by gcongr
  have h3 : (1 / (2 * R) + 1 / (4 * s)) / (s + R) ^ 2 ≤
      (1 / (2 * 1.1884) + 1 / (4 * 1.4142)) / (1.4142 + 1.1884) ^ 2 := by gcongr
  norm_num at h1 h2 h3 ⊢
  linarith

theorem sqrt_two_bounds : 1.41421 ≤ √2 ∧ √2 ≤ 1.41422 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 (by norm_num)⟩

/-- `m(u) ≤ ρ + .88 u`, `m(u) ≤ ρ + .55 u + 1.24 u²` -/
theorem mz_le {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 0.26) :
    mz (2 * u + u ^ 2) ≤ √2 / 3 + 0.88 * u ∧
    mz (2 * u + u ^ 2) ≤ √2 / 3 + 0.55 * u + 1.24 * u ^ 2 := by
  have d0 : 0 ≤ 2 * u + u ^ 2 := by positivity
  have d1 : 2 * u + u ^ 2 ≤ 0.5876 := by nlinarith
  obtain ⟨a0, a1⟩ := m2_bounds d0 d1
  obtain ⟨-, l2⟩ := sqrt_two_bounds
  have second : mz (2 * u + u ^ 2) ≤ √2 / 3 + 0.54998 * u + 1.2317 * u ^ 2 := by
    rw [mz_series d1]
    have h1 : 7 * √2 / 36 * (2 * u + u ^ 2) ≤ 0.27499 * (2 * u + u ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) d0
    have h2 : m2 (2 * u + u ^ 2) * (2 * u + u ^ 2) ^ 2 ≤ 0.1873 * (5.1076 * u ^ 2) := by
      refine mul_le_mul a1 ?_ (by positivity) (by norm_num)
      have : (2 + u) ^ 2 ≤ 5.1076 := by nlinarith
      calc (2 * u + u ^ 2) ^ 2 = (2 + u) ^ 2 * u ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg u)
    nlinarith [sq_nonneg u]
  have := mul_nonneg u0 (sub_nonneg.2 u1)
  constructor <;> nlinarith

/-- `x m(u) ≥ ρ + u` -/
theorem xm_ge {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 0.26) :
    √2 / 3 + u ≤ (1 + u) * mz (2 * u + u ^ 2) := by
  have d0 : 0 ≤ 2 * u + u ^ 2 := by positivity
  have d1 : 2 * u + u ^ 2 ≤ 0.5876 := by nlinarith
  obtain ⟨a0, -⟩ := m2_bounds d0 d1
  obtain ⟨l1, -⟩ := sqrt_two_bounds
  have : √2 / 3 + 0.549 * u ≤ mz (2 * u + u ^ 2) := by
    rw [mz_series d1]
    have h1 : 0.2749 * (2 * u + u ^ 2) ≤ 7 * √2 / 36 * (2 * u + u ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) d0
    have : 0 ≤ m2 (2 * u + u ^ 2) * (2 * u + u ^ 2) ^ 2 := by positivity
    nlinarith [sq_nonneg u]
  have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + u)
  nlinarith [sq_nonneg u, mul_nonneg u0 (sub_nonneg.2 l1)]

end

end KeplerHand.Ch2A
