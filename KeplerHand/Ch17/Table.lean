module

public import KeplerHand.Ch17.Ser

/-! Chapter 17, Section 2 of `PureLift.tex`: the constants of the ray `B`, the recurrence for the
coefficients `z_n` and the table of eight rows. Each row theorem gives the Bernstein coefficients
of the printed expression times the printed multiplier, in `s = λ/.6`, in the printed degree, and the
printed lower bound in millionths. -/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace KeplerHand.Ch17
open Real Set

noncomputable def p0 (l : ℝ) : ℝ := 16 / 27 + l
noncomputable def q0 (l : ℝ) : ℝ := 3 / 2 - p0 l
noncomputable def m0 (l : ℝ) : ℝ := 38 / 27 - l
noncomputable def Q0 (l : ℝ) : ℝ := p0 l * q0 l
noncomputable def dd (l : ℝ) : ℝ := (1 - l) / q0 l + l / p0 l
noncomputable def jj (l : ℝ) : ℝ := (p0 l / 2 - l * (1 - l)) / Q0 l
noncomputable def kk (l : ℝ) : ℝ := l / (2 * Q0 l)
noncomputable def hh (l : ℝ) : ℝ := dd l / 2
noncomputable def RR (l : ℝ) : ℝ := 117 / 100 + 2 / 5 * l

/-- the recurrence, with zero for missing subscripts -/
noncomputable def zz (l : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => hh l
  | 2 => (1 - 1 / (2 * 2)) * dd l * zz l 1 + (1 - 1 / 2) * jj l * zz l 0
  | n + 3 => (1 - 1 / (2 * (n + 3))) * dd l * zz l (n + 2) + (1 - 1 / (n + 3)) * jj l * zz l (n + 1)
      - (1 - 3 / (2 * (n + 3))) * kk l * zz l n

/-- coefficients of `P` -/
noncomputable def Pc (l : ℝ) : ℕ → ℝ
  | 0 => (2 * (16 / 27) - l) / 3
  | n + 1 => 16 / 27 - (-1) ^ (n + 1) * (16 / 27 + 4 * l) / 3 ^ (n + 2)
/-- `f_n = ∑ P_i z_{n-i}` -/
noncomputable def ff (l : ℝ) : ℕ → ℝ := mco (Pc l) (zz l)

theorem zz2 (l : ℝ) : zz l 2 = 3 * hh l ^ 2 / 2 + jj l / 2 := by
  simp only [zz, hh]; ring
theorem zz_succ (l : ℝ) (n : ℕ) : zz l (n + 3) = (1 - 1 / (2 * (n + 3))) * dd l * zz l (n + 2)
    + (1 - 1 / (n + 3)) * jj l * zz l (n + 1) - (1 - 3 / (2 * (n + 3))) * kk l * zz l n := by rw [zz]
theorem zz0 (l : ℝ) : zz l 0 = 1 := by rw [zz]
theorem zz1 (l : ℝ) : zz l 1 = hh l := by rw [zz]
theorem zz3 (l : ℝ) : zz l 3 = 5 * hh l ^ 3 / 2 + 3 * hh l * jj l / 2 - kk l / 2 := by
  have e := zz_succ l 0
  simp only [zero_add] at e
  rw [e, zz2, zz0, zz1]
  unfold hh; push_cast; ring
theorem ff1 (l : ℝ) : ff l 1 = Pc l 0 * hh l + Pc l 1 := by
  simp [ff, mco, Finset.sum_range_succ, zz]
theorem ff2 (l : ℝ) : ff l 2 = Pc l 0 * zz l 2 + Pc l 1 * hh l + Pc l 2 := by
  simp [ff, mco, Finset.sum_range_succ, zz]

/-- the polynomial with Bernstein coefficients `b` -/
def bernS {n : ℕ} (b : Fin (n + 1) → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), b i * (n.choose i * s ^ (i : ℕ) * (1 - s) ^ (n - (i : ℕ)))

theorem bernS_ge {n : ℕ} {b : Fin (n + 1) → ℝ} {c s : ℝ} (h : ∀ i, c ≤ b i) (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : c ≤ bernS b s := by
  have one : ∑ i : Fin (n + 1), (n.choose i * s ^ (i : ℕ) * (1 - s) ^ (n - (i : ℕ)) : ℝ) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (n.choose i * s ^ i * (1 - s) ^ (n - i) : ℝ)) (n + 1)]
    have := add_pow s (1 - s) n
    rw [add_sub_cancel, one_pow] at this
    exact (Finset.sum_congr rfl fun i _ => by ring).trans this.symm
  calc c = ∑ i : Fin (n + 1), c * (n.choose i * s ^ (i : ℕ) * (1 - s) ^ (n - (i : ℕ)) : ℝ) := by
        rw [← Finset.mul_sum, one, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i)
        (by have := sub_nonneg.2 h1; positivity)

/-- `F · G` has Bernstein coefficients of degree `n` in `λ/.6`, the least at least `c` -/
def Row (F G : ℝ → ℝ) (n : ℕ) (c : ℝ) : Prop :=
  ∃ b : Fin (n + 1) → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, F (3 / 5 * s) * G (3 / 5 * s) = bernS b s) ∧
    ∀ i, c ≤ b i

theorem Row.ge {F G : ℝ → ℝ} {n : ℕ} {c l : ℝ} (h : Row F G n c) (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    c ≤ F l * G l := by
  obtain ⟨b, e, hb⟩ := h
  have := e (l / (3 / 5)) ⟨by positivity, by rw [div_le_one (by norm_num)]; exact h1⟩
  rw [mul_div_cancel₀ _ (by norm_num : (3 / 5 : ℝ) ≠ 0)] at this
  rw [this]
  exact bernS_ge hb (by positivity) (by rw [div_le_one (by norm_num)]; exact h1)
theorem Row.pos {F G : ℝ → ℝ} {n : ℕ} {c l : ℝ} (h : Row F G n c) (hc : 0 < c) (h0 : 0 ≤ l)
    (h1 : l ≤ 3 / 5) (hG : 0 < G l) : 0 < F l :=
  pos_of_mul_pos_left (hc.trans_le (h.ge h0 h1)) hG.le

section
variable {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5)
include h0 in
theorem p0_pos : 0 < p0 l := by unfold p0; linarith
include h1 in
theorem q0_pos : 0 < q0 l := by unfold q0 p0; linarith
include h1 in
theorem m0_pos : 0 < m0 l := by unfold m0; linarith
include h0 h1 in
theorem Q0_pos : 0 < Q0 l := mul_pos (p0_pos h0) (q0_pos h1)
include h0 in
theorem RR_pos : 0 < RR l := by unfold RR; linarith
include h0 h1 in
theorem dd_eq : dd l = ((1 - l) * p0 l + l * q0 l) / Q0 l := by
  have := (p0_pos h0).ne'; have := (q0_pos h1).ne'
  unfold dd Q0; field_simp
end

/-- row 1: `h-.55` -/
theorem row1 : Row (fun l => hh l - 55 / 100) (Q0) 2 (548 / 1000000) := by
  refine ⟨![2 / 3645, 42523 / 291600, 94117 / 729000], fun s hs => ?_, fun i => by fin_cases i <;> norm_num⟩
  have h0 : 0 ≤ 3 / 5 * s := by linarith [hs.1]
  have h1 : 3 / 5 * s ≤ 3 / 5 := by linarith [hs.2]
  have hQ := (Q0_pos h0 h1).ne'
  have eQ : Q0 (3 / 5 * s) = p0 (3 / 5 * s) * q0 (3 / 5 * s) := rfl
  simp only [bernS, Fin.sum_univ_succ, Fin.sum_univ_zero, zz2, zz3, hh, jj, kk, dd_eq h0 h1, Pc]
  generalize Q0 (3 / 5 * s) = Q at *
  field_simp
  rw [eQ]
  simp only [p0, q0, RR]
  simp [Nat.choose]
  ring

/-- row 2: `h-λ/m` -/
theorem row2 : Row (fun l => hh l - l / m0 l) (fun l => Q0 l * m0 l) 3 (47075 / 1000000) := by
  refine ⟨![304 / 729, 3173 / 7290, 4081 / 24300, 17159 / 364500], fun s hs => ?_, fun i => by fin_cases i <;> norm_num⟩
  have h0 : 0 ≤ 3 / 5 * s := by linarith [hs.1]
  have h1 : 3 / 5 * s ≤ 3 / 5 := by linarith [hs.2]
  have hQ := (Q0_pos h0 h1).ne'
  have hm := (m0_pos h1).ne'
  have em : m0 (3 / 5 * s) = 38 / 27 - 3 / 5 * s := rfl
  have eQ : Q0 (3 / 5 * s) = p0 (3 / 5 * s) * q0 (3 / 5 * s) := rfl
  simp only [bernS, Fin.sum_univ_succ, Fin.sum_univ_zero, zz2, zz3, hh, jj, kk, dd_eq h0 h1, Pc]
  generalize Q0 (3 / 5 * s) = Q at *
  generalize m0 (3 / 5 * s) = m at *
  field_simp
  rw [eQ, em]
  simp only [p0, q0, RR]
  simp [Nat.choose]
  ring

/-- row 3: `z₂-Rh` -/
theorem row3 : Row (fun l => zz l 2 - RR l * hh l) (fun l => Q0 l ^ 2) 5 (14152 / 1000000) := by
  refine ⟨![12272 / 492075, 348193 / 24603750, 15936433 / 984150000, 53636681 / 1968300000, 151266617 / 3075468750, 287509553 / 4920750000], fun s hs => ?_, fun i => by fin_cases i <;> norm_num⟩
  have h0 : 0 ≤ 3 / 5 * s := by linarith [hs.1]
  have h1 : 3 / 5 * s ≤ 3 / 5 := by linarith [hs.2]
  have hQ := (Q0_pos h0 h1).ne'
  have eQ : Q0 (3 / 5 * s) = p0 (3 / 5 * s) * q0 (3 / 5 * s) := rfl
  simp only [bernS, Fin.sum_univ_succ, Fin.sum_univ_zero, zz2, zz3, hh, jj, kk, dd_eq h0 h1, Pc]
  generalize Q0 (3 / 5 * s) = Q at *
  field_simp
  rw [eQ]
  simp only [p0, q0, RR]
  simp [Nat.choose]
  ring

/-- row 4: `z₃-Rz₂` -/
theorem row4 : Row (fun l => zz l 3 - RR l * zz l 2) (fun l => Q0 l ^ 3) 7 (1404 / 1000000) := by
  refine ⟨![22912 / 7971615, 13439756 / 4185097875, 605171159 / 334807830000, 55737781 / 39680928000, 230022359201 / 66961566000000, 1451733314347 / 167403915000000, 7812763359953 / 558013050000000, 7897545549709 / 478296900000000], fun s hs => ?_, fun i => by fin_cases i <;> norm_num⟩
  have h0 : 0 ≤ 3 / 5 * s := by linarith [hs.1]
  have h1 : 3 / 5 * s ≤ 3 / 5 := by linarith [hs.2]
  have hQ := (Q0_pos h0 h1).ne'
  have eQ : Q0 (3 / 5 * s) = p0 (3 / 5 * s) * q0 (3 / 5 * s) := rfl
  simp only [bernS, Fin.sum_univ_succ, Fin.sum_univ_zero, zz2, zz3, hh, jj, kk, dd_eq h0 h1, Pc]
  generalize Q0 (3 / 5 * s) = Q at *
  field_simp
  rw [eQ]
  simp only [p0, q0, RR]
  simp [Nat.choose]
  ring

/-- row 5: `jR-k` -/
theorem row5 : Row (fun l => jj l * RR l - kk l) (Q0) 3 (76474 / 1000000) := by
  refine ⟨![26 / 75, 4141 / 27000, 2581 / 33750, 9107 / 45000], fun s hs => ?_, fun i => by fin_cases i <;> norm_num⟩
  have h0 : 0 ≤ 3 / 5 * s := by linarith [hs.1]
  have h1 : 3 / 5 * s ≤ 3 / 5 := by linarith [hs.2]
  have hQ := (Q0_pos h0 h1).ne'
  have eQ : Q0 (3 / 5 * s) = p0 (3 / 5 * s) * q0 (3 / 5 * s) := rfl
  simp only [bernS, Fin.sum_univ_succ, Fin.sum_univ_zero, zz2, zz3, hh, jj, kk, dd_eq h0 h1, Pc]
  generalize Q0 (3 / 5 * s) = Q at *
  field_simp
  simp only [p0, q0, RR]
  simp [Nat.choose]
  ring

/-- row 6: `(7d/8-R)(Rd+j)+3(jR-k)/4` -/
theorem row6 : Row (fun l => (7 * dd l / 8 - RR l) * (RR l * dd l + jj l) + 3 * (jj l * RR l - kk l) / 4) (fun l => Q0 l ^ 2) 6 (30337 / 1000000) := by
  refine ⟨![41468 / 1366875, 20447567 / 492075000, 10469937031 / 196830000000, 2224874983 / 32805000000, 216486537883 / 2460375000000, 7100756873 / 61509375000, 44417902739 / 328050000000], fun s hs => ?_, fun i => by fin_cases i <;> norm_num⟩
  have h0 : 0 ≤ 3 / 5 * s := by linarith [hs.1]
  have h1 : 3 / 5 * s ≤ 3 / 5 := by linarith [hs.2]
  have hQ := (Q0_pos h0 h1).ne'
  have eQ : Q0 (3 / 5 * s) = p0 (3 / 5 * s) * q0 (3 / 5 * s) := rfl
  simp only [bernS, Fin.sum_univ_succ, Fin.sum_univ_zero, zz2, zz3, hh, jj, kk, dd_eq h0 h1, Pc]
  generalize Q0 (3 / 5 * s) = Q at *
  field_simp
  rw [eQ]
  simp only [p0, q0, RR]
  simp [Nat.choose]
  ring

/-- row 7: `row 7` -/
theorem row7 : Row (fun l => (16 / 27 + 4 * l) / 3 * (1 - 1 / (3 * RR l)) +
    (38 / 27 - 2 * l) / (2 * m0 l) * (1 - l / (m0 l * RR l)) - (1 + l) / 2) (fun l => RR l * m0 l ^ 2) 4 (20641 / 1000000) := by
  refine ⟨![1449776 / 4428675, 2970973 / 14171760, 206754371 / 1771470000, 147493843 / 3542940000, 4570633 / 221433750], fun s hs => ?_, fun i => by fin_cases i <;> norm_num⟩
  have h0 : 0 ≤ 3 / 5 * s := by linarith [hs.1]
  have h1 : 3 / 5 * s ≤ 3 / 5 := by linarith [hs.2]
  have hm := (m0_pos h1).ne'
  have hR := (RR_pos h0).ne'
  have em : m0 (3 / 5 * s) = 38 / 27 - 3 / 5 * s := rfl
  have eR : RR (3 / 5 * s) = 117 / 100 + 2 / 5 * (3 / 5 * s) := rfl
  simp only [bernS, Fin.sum_univ_succ, Fin.sum_univ_zero]
  generalize m0 (3 / 5 * s) = m at *
  generalize RR (3 / 5 * s) = R at *
  field_simp
  rw [em, eR]
  simp [Nat.choose]
  ring

/-- row 8: `1.14f₂-1.5f₁` -/
theorem row8 : Row (fun l => 114 / 100 * ff l 2 - 3 / 2 * ff l 1) (fun l => Q0 l ^ 2) 5 (22886 / 1000000) := by
  refine ⟨![73888768 / 3228504075, 2027205088 / 80712601875, 51046444229 / 1614252037500, 1759639427107 / 51656065200000, 11240202962899 / 322850407500000, 19834180758407 / 645700815000000], fun s hs => ?_, fun i => by fin_cases i <;> norm_num⟩
  have h0 : 0 ≤ 3 / 5 * s := by linarith [hs.1]
  have h1 : 3 / 5 * s ≤ 3 / 5 := by linarith [hs.2]
  have hQ := (Q0_pos h0 h1).ne'
  have eQ : Q0 (3 / 5 * s) = p0 (3 / 5 * s) * q0 (3 / 5 * s) := rfl
  simp only [ff1, ff2]
  simp only [bernS, Fin.sum_univ_succ, Fin.sum_univ_zero, zz2, zz3, hh, jj, kk, dd_eq h0 h1, Pc]
  generalize Q0 (3 / 5 * s) = Q at *
  field_simp
  rw [eQ]
  simp only [p0, q0, RR]
  simp [Nat.choose]
  ring

end KeplerHand.Ch17
