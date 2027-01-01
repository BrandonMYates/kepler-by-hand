module

public import KeplerHand.Ch17.Table

/-! Chapter 17, Section 2 of `PureLift.tex`: the inequality (2) and the inequalities between the
coefficients of the angles on the ray `B`. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set

variable {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5)

/-- the two summands of `d` increase, so `d < 1.81` -/
theorem dd_lt (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : dd l < 181 / 100 := by
  have a : (1 - l) / q0 l ≤ (1 - 3 / 5) / q0 (3 / 5) := by
    rw [div_le_div_iff₀ (q0_pos h1) (q0_pos le_rfl)]; unfold q0 p0; nlinarith
  have b : l / p0 l ≤ (3 / 5) / p0 (3 / 5) := by
    rw [div_le_div_iff₀ (p0_pos h0) (p0_pos (by norm_num))]; unfold p0; nlinarith
  unfold dd
  refine (add_le_add a b).trans_lt ?_
  unfold q0 p0; norm_num
theorem jj_pos (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : 0 < jj l := by
  refine div_pos ?_ (Q0_pos h0 h1)
  unfold p0; nlinarith [sq_nonneg (l - 1 / 4)]
/-- clear `Q₀`; the endpoints -/
theorem jj_lt (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : jj l < 163 / 100 := by
  unfold jj; rw [div_lt_iff₀ (Q0_pos h0 h1)]
  unfold Q0 q0 p0; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
theorem kk_nonneg (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : 0 ≤ kk l :=
  div_nonneg h0 (by linarith [Q0_pos h0 h1])
theorem kk_lt (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : kk l < 83 / 100 := by
  unfold kk; rw [div_lt_iff₀ (by linarith [Q0_pos h0 h1])]
  unfold Q0 q0 p0; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

theorem hh_gt (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : 55 / 100 < hh l := by
  have := row1.pos (by norm_num) h0 h1 (Q0_pos h0 h1); linarith
theorem hh_gt' (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : l / m0 l < hh l := by
  have := row2.pos (by norm_num) h0 h1 (mul_pos (Q0_pos h0 h1) (m0_pos h1)); linarith
theorem R_gt (h0 : 0 ≤ l) : 1 < RR l := by unfold RR; linarith

/-- (2) for `n ≥ 2`, with positivity -/
theorem zz_step (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    ∀ n, 0 < zz l (n + 1) ∧ RR l * zz l (n + 1) ≤ zz l (n + 2) := by
  have hQ := Q0_pos h0 h1
  have hR := RR_pos h0
  have hj := jj_pos h0 h1
  have hk := kk_nonneg h0 h1
  have r3 := row3.pos (by norm_num) h0 h1 (pow_pos hQ 2)
  have r4 := row4.pos (by norm_num) h0 h1 (pow_pos hQ 3)
  have r5 := row5.pos (by norm_num) h0 h1 hQ
  have r6 := row6.pos (by norm_num) h0 h1 (pow_pos hQ 2)
  have z1 : 0 < zz l 1 := by rw [zz1]; linarith [hh_gt h0 h1]
  have hd : 0 < dd l := by have := hh_gt h0 h1; unfold hh at this; linarith
  have s0 : RR l * zz l 1 ≤ zz l 2 := by rw [zz1]; linarith
  have z2 : 0 < zz l 2 := (mul_pos hR z1).trans_le s0
  have s1 : RR l * zz l 2 ≤ zz l 3 := by linarith
  have z3 : 0 < zz l 3 := (mul_pos hR z2).trans_le s1
  intro n
  -- strong induction from `n = 4`
  have key : ∀ n, 0 < zz l n ∧ 0 < zz l (n + 1) ∧ 0 < zz l (n + 2) ∧ 0 < zz l (n + 3) ∧
      RR l * zz l (n + 1) ≤ zz l (n + 2) ∧ RR l * zz l (n + 2) ≤ zz l (n + 3) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [zz0]; exact one_pos, z1, z2, z3, s0, s1⟩
    | succ n ih =>
      obtain ⟨a0, a1, a2, a3, b1, b2⟩ := ih
      have goal : RR l * zz l (n + 3) ≤ zz l (n + 4) := by
        have e4 := zz_succ l (n + 1)
        have e3 := zz_succ l n
        have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [show n + 1 + 3 = n + 4 from rfl, show n + 1 + 2 = n + 3 from rfl,
          show n + 1 + 1 = n + 2 from rfl] at e4
        push_cast at e4
        -- the factors
        have α1 : 7 / 8 ≤ 1 - 1 / (2 * ((n : ℝ) + 1 + 3)) := by
          have : 1 / (2 * ((n : ℝ) + 1 + 3)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have β1 : 3 / 4 ≤ 1 - 1 / ((n : ℝ) + 1 + 3) := by
          have : 1 / ((n : ℝ) + 1 + 3) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have γ1 : 1 - 3 / (2 * ((n : ℝ) + 1 + 3)) ≤ 1 - 1 / ((n : ℝ) + 1 + 3) := by
          have : 1 / ((n : ℝ) + 1 + 3) ≤ 3 / (2 * ((n : ℝ) + 1 + 3)) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          linarith
        have α0 : 1 - 1 / (2 * ((n : ℝ) + 3)) ≤ 1 := by
          have : 0 ≤ 1 / (2 * ((n : ℝ) + 3)) := by positivity
          linarith
        have β0 : 1 - 1 / ((n : ℝ) + 3) ≤ 1 := by
          have : 0 ≤ 1 / ((n : ℝ) + 3) := by positivity
          linarith
        have γ0 : 0 ≤ 1 - 3 / (2 * ((n : ℝ) + 3)) := by
          have : 3 / (2 * ((n : ℝ) + 3)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        generalize 1 - 1 / (2 * ((n : ℝ) + 1 + 3)) = α at *
        generalize 1 - 1 / ((n : ℝ) + 1 + 3) = β at *
        generalize 1 - 3 / (2 * ((n : ℝ) + 1 + 3)) = γ at *
        generalize 1 - 1 / (2 * ((n : ℝ) + 3)) = α' at *
        generalize 1 - 1 / ((n : ℝ) + 3) = β' at *
        generalize 1 - 3 / (2 * ((n : ℝ) + 3)) = γ' at *
        generalize zz l (n + 4) = z at *
        generalize zz l (n + 3) = a at *
        generalize zz l (n + 2) = b at *
        generalize zz l (n + 1) = c at *
        generalize zz l n = e at *
        generalize RR l = R at *
        generalize dd l = d at *
        generalize jj l = j at *
        generalize kk l = k at *
        -- `z_{n-1} ≤ (d + j/R) z_{n-2}`
        have u : R * a ≤ (R * d + j) * b := by
          have u1 : a ≤ d * b + j * c := by
            have := mul_le_mul_of_nonneg_right α0 (mul_pos hd a2).le
            have := mul_le_mul_of_nonneg_right β0 (mul_pos hj a1).le
            have := mul_nonneg γ0 (mul_nonneg hk a0.le)
            rw [e3]; linarith
          have := mul_le_mul_of_nonneg_left u1 hR.le
          have := mul_le_mul_of_nonneg_left b1 hj.le
          linarith
        -- `z_n ≥ (7d/8) z_{n-1} + ¾ (j - k/R) z_{n-2}`
        have w : 7 * d / 8 * (R * a) + 3 / 4 * ((j * R - k) * b) ≤ R * z := by
          have w1 := mul_le_mul_of_nonneg_right α1 (mul_pos hd (mul_pos hR a3)).le
          have w2 := mul_le_mul_of_nonneg_right β1 (mul_pos r5 a2).le
          have w3 := mul_le_mul_of_nonneg_right γ1 (mul_nonneg hk (mul_pos hR a1).le)
          have w4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 hk)
            (by linarith : 0 ≤ β)
          have ez : R * z = α * (d * (R * a)) + β * (j * R * b) - γ * (k * (R * c)) := by
            rw [e4]; ring
          rw [ez]; linarith
        have t : 0 ≤ (7 * d / 8 - R) * (R * a) + 3 / 4 * ((j * R - k) * b) := by
          rcases le_total 0 (7 * d / 8 - R) with hs | hs
          · have := mul_pos r5 a2; have := mul_nonneg hs (mul_pos hR a3).le; linarith
          · have := mul_le_mul_of_nonpos_left u hs
            have := mul_pos r6 a2
            linarith
        have : R * (R * a) ≤ R * z := by linarith
        exact le_of_mul_le_mul_left this hR
      exact ⟨a1, a2, a3, (mul_pos hR a3).trans_le goal, b2, goal⟩
  exact ⟨(key n).2.1, (key n).2.2.2.2.1⟩

theorem zz_pos (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (n : ℕ) : 0 < zz l n := by
  rcases n with _ | n
  · rw [zz0]; exact one_pos
  · exact (zz_step h0 h1 n).1
/-- **(2)** -/
theorem zz_ratio (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 2 ≤ n) :
    RR l * zz l (n - 1) ≤ zz l n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (zz_step h0 h1 m).2

/-- convergence on `|v| < .3`, from `1.81 v + 1.63 v² + .83 v³ < 1` there -/
theorem zz_le (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : ∀ n, |zz l n| ≤ 1 * (10 / 3 : ℝ) ^ n := by
  have hd := dd_lt h0 h1; have hj := jj_lt h0 h1; have hj0 := jj_pos h0 h1
  have hk := kk_lt h0 h1; have hk0 := kk_nonneg h0 h1
  have hh := hh_gt h0 h1
  have hd0 : 0 < dd l := by unfold KeplerHand.Ch17.hh at hh; linarith
  have key : ∀ n, zz l n ≤ (10 / 3 : ℝ) ^ n ∧ zz l (n + 1) ≤ (10 / 3 : ℝ) ^ (n + 1) ∧
      zz l (n + 2) ≤ (10 / 3 : ℝ) ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [zz0]; norm_num, ?_, ?_⟩
      · rw [zz1]; unfold KeplerHand.Ch17.hh; norm_num; linarith
      · rw [zz2]; unfold KeplerHand.Ch17.hh; norm_num; nlinarith
    | succ n ih =>
      obtain ⟨a, b, c⟩ := ih
      refine ⟨b, c, ?_⟩
      have e := zz_succ l n
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have p1 := zz_pos h0 h1 (n + 1); have p2 := zz_pos h0 h1 (n + 2); have p0 := zz_pos h0 h1 n
      have α0 : 1 - 1 / (2 * ((n : ℝ) + 3)) ≤ 1 := by
        have : 0 ≤ 1 / (2 * ((n : ℝ) + 3)) := by positivity
        linarith
      have β0 : 1 - 1 / ((n : ℝ) + 3) ≤ 1 := by
        have : 0 ≤ 1 / ((n : ℝ) + 3) := by positivity
        linarith
      have γ0 : 0 ≤ 1 - 3 / (2 * ((n : ℝ) + 3)) := by
        have : 3 / (2 * ((n : ℝ) + 3)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have k1 := mul_le_mul_of_nonneg_right α0 (mul_pos hd0 p2).le
      have k2 := mul_le_mul_of_nonneg_right β0 (mul_pos hj0 p1).le
      have k3 := mul_nonneg γ0 (mul_nonneg hk0 p0.le)
      have k4 : dd l * zz l (n + 2) ≤ 181 / 100 * (10 / 3 : ℝ) ^ (n + 2) :=
        mul_le_mul hd.le c p2.le (by norm_num)
      have k5 : jj l * zz l (n + 1) ≤ 163 / 100 * (10 / 3 : ℝ) ^ (n + 1) :=
        mul_le_mul hj.le b p1.le (by norm_num)
      have q : (0 : ℝ) < (10 / 3 : ℝ) ^ n := by positivity
      rw [show n + 1 + 2 = n + 3 from rfl, e]
      simp only [pow_succ] at k4 k5 ⊢
      linarith
  intro n
  rw [one_mul, abs_of_pos (zz_pos h0 h1 n)]; exact (key n).1

end KeplerHand.Ch17
