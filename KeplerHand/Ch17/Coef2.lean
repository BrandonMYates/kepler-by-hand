module

public import KeplerHand.Ch17.Coef

/-! Chapter 17, Section 2 of `PureLift.tex`: the coefficients `f_n` of `√Q₀ α₁'` and those of
`-√Q₀ α₂'`, and the comparison of the angles from degree two and three on. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set

variable {l : ℝ}

theorem Pc_eq (l : ℝ) (n : ℕ) :
    Pc l (n + 1) = 16 / 27 - (-1) ^ (n + 1) * (16 / 27 + 4 * l) / 3 ^ (n + 2) := rfl
theorem Pc_tail (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (n : ℕ) :
    |(-1) ^ (n + 1) * (16 / 27 + 4 * l) / 3 ^ (n + 2)| ≤ 2993 / 1000 / 3 ^ (n + 2) := by
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by linarith : 0 < 16 / 27 + 4 * l), abs_of_pos (by positivity)]
  gcongr; linarith
theorem Pc_pos (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (n : ℕ) : 0 < Pc l n := by
  rcases n with _ | n
  · unfold Pc; linarith
  · have a := (abs_le.1 (Pc_tail h0 h1 n)).2
    have b : (2993 / 1000 : ℝ) / 3 ^ (n + 2) ≤ 2993 / 1000 / 3 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [Pc_eq]; norm_num at a b ⊢; linarith
/-- `P_n > .58` for `n ≥ 3` -/
theorem Pc_gt (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 3 ≤ n) : 58 / 100 < Pc l n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases m with _ | m
  · unfold Pc; norm_num; linarith
  · have a := (abs_le.1 (Pc_tail h0 h1 (m + 3))).2
    have b : (2993 / 1000 : ℝ) / 3 ^ (m + 3 + 2) ≤ 2993 / 1000 / 3 ^ 5 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [show m + 1 + 3 = m + 3 + 1 from rfl, Pc_eq]; norm_num at a b ⊢; linarith
/-- `P_{n-1} < .63` for `n ≥ 3` -/
theorem Pc_lt (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 2 ≤ n) : Pc l n < 63 / 100 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases m with _ | m
  · unfold Pc; norm_num; linarith
  · have a := (abs_le.1 (Pc_tail h0 h1 (m + 2))).1
    have b : (2993 / 1000 : ℝ) / 3 ^ (m + 2 + 2) ≤ 2993 / 1000 / 3 ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [show m + 1 + 2 = m + 2 + 1 from rfl, Pc_eq]; norm_num at a b ⊢; linarith

theorem ff_pos (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (n : ℕ) : 0 < ff l n := by
  unfold ff mco
  exact Finset.sum_pos (fun i _ => mul_pos (Pc_pos h0 h1 i) (zz_pos h0 h1 _)) ⟨0, by simp⟩

/-- `f_n - R f_{n-1} ≥ P_n - (R - h) P_{n-1} > 0` for `n ≥ 3` -/
theorem ff_ratio (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 3 ≤ n) :
    Pc l n - (RR l - hh l) * Pc l (n - 1) ≤ ff l n - RR l * ff l (n - 1) ∧
    0 < Pc l n - (RR l - hh l) * Pc l (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 3 - 1 = m + 2 from rfl]
  constructor
  · unfold ff mco
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (m + 2)]
    rw [show m + 3 - (m + 3) = 0 by omega, show m + 3 - (m + 2) = 1 by omega,
      show m + 2 - (m + 2) = 0 by omega, zz0, zz1]
    have : RR l * ∑ i ∈ Finset.range (m + 2), Pc l i * zz l (m + 2 - i) ≤
        ∑ i ∈ Finset.range (m + 2), Pc l i * zz l (m + 3 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      have k := zz_ratio h0 h1 (n := m + 3 - i) (by omega)
      rw [show m + 3 - i - 1 = m + 2 - i by omega] at k
      have := mul_le_mul_of_nonneg_left k (Pc_pos h0 h1 i).le
      linarith
    linarith
  · have a := Pc_gt h0 h1 (n := m + 3) (by omega)
    have b := Pc_lt h0 h1 (n := m + 2) (by omega)
    have b0 := Pc_pos h0 h1 (m + 2)
    have c : RR l - hh l < 86 / 100 := by have := hh_gt h0 h1; unfold RR; linarith
    have := mul_le_mul_of_nonneg_right c.le b0.le
    linarith

/-- `1.14 f_n ≥ (1 + 1/n) f_{n-1}` for `n ≥ 2` -/
theorem ff_114 (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 2 ≤ n) :
    (1 + 1 / (n : ℝ)) * ff l (n - 1) ≤ 114 / 100 * ff l n := by
  rcases hn.eq_or_lt with rfl | hn
  · have := row8.pos (by norm_num) h0 h1 (pow_pos (Q0_pos h0 h1) 2)
    norm_num at this ⊢; linarith
  · obtain ⟨a, b⟩ := ff_ratio h0 h1 (n := n) hn
    have p := ff_pos h0 h1 (n - 1)
    have hR : 4 / 3 < 114 / 100 * RR l := by unfold RR; linarith
    have hn' : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    have k1 := mul_le_mul_of_nonneg_right hn' p.le
    have k2 := mul_le_mul_of_nonneg_right hR.le p.le
    linarith

/-! ### The geometric factors -/

/-- coefficients of `√Q₀ Z/(1 + u v)` -/
noncomputable def gg (l u : ℝ) : ℕ → ℝ := mco (fun n => (-u) ^ n) (zz l)
theorem gg_zero (l u : ℝ) : gg l u 0 = 1 := by simp [gg, mco, zz0]
theorem gg_succ (l u : ℝ) (n : ℕ) : gg l u (n + 1) = zz l (n + 1) - u * gg l u n := by
  unfold gg mco
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
  have : ∀ i ∈ Finset.range (n + 1), (-u) ^ (i + 1) * zz l (n + 1 - (i + 1)) =
      -(u * ((-u) ^ i * zz l (n - i))) := fun i _ => by
    rw [Nat.add_sub_add_right, pow_succ]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]; ring
/-- pairing successive terms: the partial sums stay in `[0, z_n]` when `u < h` -/
theorem gg_mem (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {u : ℝ} (u0 : 0 ≤ u) (u1 : u < hh l) (u2 : u ≤ 1) :
    ∀ n, 0 ≤ gg l u n ∧ gg l u n ≤ zz l n := by
  intro n
  induction n with
  | zero => rw [gg_zero, zz0]; exact ⟨zero_le_one, le_rfl⟩
  | succ n ih =>
    rw [gg_succ]
    have a := mul_nonneg u0 ih.1
    have b := mul_le_mul_of_nonneg_left ih.2 u0
    refine ⟨?_, by linarith⟩
    rcases n with _ | n
    · rw [zz0] at b; rw [zz1]; linarith
    · have := zz_ratio h0 h1 (n := n + 1 + 1) (by omega)
      rw [show n + 1 + 1 - 1 = n + 1 from rfl] at this
      have p := zz_pos h0 h1 (n + 1)
      nlinarith [R_gt h0]
theorem gg_ge (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {u : ℝ} (u0 : 0 ≤ u) (u1 : u < hh l) (u2 : u ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) : zz l n * (1 - u / RR l) ≤ gg l u n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = m + 1 + 1 from rfl, gg_succ]
  have a := mul_le_mul_of_nonneg_left (gg_mem h0 h1 u0 u1 u2 (m + 1)).2 u0
  have b := zz_ratio h0 h1 (n := m + 1 + 1) (by omega)
  rw [show m + 1 + 1 - 1 = m + 1 from rfl] at b
  have R := RR_pos h0
  have c : zz l (m + 1) ≤ zz l (m + 1 + 1) / RR l := by rw [le_div_iff₀ R]; linarith
  have d := mul_le_mul_of_nonneg_left c u0
  have e : zz l (m + 1 + 1) * (1 - u / RR l) = zz l (m + 1 + 1) - u * (zz l (m + 1 + 1) / RR l) := by
    ring
  rw [e]; linarith

theorem lm_lt (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : 0 ≤ l / m0 l ∧ l / m0 l ≤ 1 := by
  have := m0_pos h1
  refine ⟨div_nonneg h0 this.le, ?_⟩
  rw [div_le_one this]; unfold m0; linarith

/-- coefficients of `√Q₀ Z L` -/
noncomputable def LL (l : ℝ) (n : ℕ) : ℝ := (16 / 27 + 4 * l) / 3 * gg l (1 / 3) n
  + (38 / 27 - 2 * l) / (2 * m0 l) * gg l (l / m0 l) n - (1 + l) / 2 * zz l n

/-- `[vⁿ] Z L ≥ 0` for `n ≥ 2`, by row 7 -/
theorem LL_nonneg (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ LL l n := by
  have m := m0_pos h1
  have r := row7.pos (by norm_num) h0 h1 (mul_pos (RR_pos h0) (pow_pos m 2))
  have a := gg_ge h0 h1 (u := 1 / 3) (by norm_num) (by linarith [hh_gt h0 h1]) (by norm_num) hn
  have b := gg_ge h0 h1 (lm_lt h0 h1).1 (hh_gt' h0 h1) (lm_lt h0 h1).2 hn
  have a' := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ (16 / 27 + 4 * l) / 3)
  have b' := mul_le_mul_of_nonneg_left b
    (div_nonneg (by linarith) (by linarith) : 0 ≤ (38 / 27 - 2 * l) / (2 * m0 l))
  have k := mul_pos (zz_pos h0 h1 n) r
  have e1 : 1 / 3 / RR l = 1 / (3 * RR l) := by rw [div_div]
  have e2 : l / m0 l / RR l = l / (m0 l * RR l) := by rw [div_div]
  rw [e1] at a'; rw [e2] at b'
  unfold LL; linarith

/-- coefficients of `-√Q₀ α₂' = √Q₀ Z (P/2 + L)` -/
noncomputable def GG (l : ℝ) (n : ℕ) : ℝ := ff l n / 2 + LL l n

/-- constant coefficient of `P/2 + L`, by concavity in `λ` -/
theorem PL0 (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : 395 / 1000 ≤ 2 * (16 / 27 + l) / 3 - l / (2 * m0 l) := by
  have m := m0_pos h1
  have : l / (2 * m0 l) ≤ 2 * (16 / 27 + l) / 3 - 395 / 1000 := by
    rw [div_le_iff₀ (by linarith)]; unfold m0; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  linarith
/-- its linear coefficient -/
theorem PL1 (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    -(9 / 100) < Pc l 1 / 2 - (16 / 27 + 4 * l) / 9 - (38 / 27 - 2 * l) / (2 * m0 l) * (l / m0 l) := by
  have m := m0_pos h1
  have a : (38 / 27 - 2 * l) / (2 * m0 l) * (l / m0 l) ≤ (3 / 5) / (2 * (38 / 27)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold m0; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg l]
  unfold Pc; norm_num at a ⊢; linarith

theorem GG0 (l : ℝ) (hm : m0 l ≠ 0) : GG l 0 = 2 * (16 / 27 + l) / 3 - l / (2 * m0 l) := by
  have f0 : ff l 0 = (2 * (16 / 27) - l) / 3 := by simp [ff, mco, zz0, Pc]
  unfold GG LL
  rw [f0, gg_zero, gg_zero, zz0]
  have e : l = 38 / 27 - m0 l := by unfold m0; ring
  generalize m0 l = m at *; subst e; field_simp; ring
theorem GG_nonneg (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (n : ℕ) : 0 < GG l n := by
  have m := m0_pos h1
  rcases n with _ | _ | n
  · rw [GG0 l m.ne']; linarith [PL0 h0 h1]
  · have a := PL0 h0 h1; have b := PL1 h0 h1; have c := hh_gt h0 h1
    have e : GG l 1 = (2 * (16 / 27 + l) / 3 - l / (2 * m0 l)) * hh l +
        (Pc l 1 / 2 - (16 / 27 + 4 * l) / 9 - (38 / 27 - 2 * l) / (2 * m0 l) * (l / m0 l)) := by
      rw [← GG0 l m.ne']
      unfold GG LL
      simp only [ff1, show (0 : ℕ) + 1 = 1 from rfl, gg_succ l _ 0, gg_zero, zz0, zz1]
      simp [ff, mco, zz0]; ring
    rw [show (0 : ℕ) + 1 = 1 from rfl, e]
    nlinarith
  · have := LL_nonneg h0 h1 (n := n + 2) (by omega)
    have := ff_pos h0 h1 (n + 2)
    unfold GG; linarith
/-- `-√Q₀ α₂'` dominates half of `√Q₀ α₁'` from degree two on -/
theorem GG_ge (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 2 ≤ n) : ff l n / 2 ≤ GG l n := by
  have := LL_nonneg h0 h1 hn; unfold GG; linarith

end KeplerHand.Ch17
