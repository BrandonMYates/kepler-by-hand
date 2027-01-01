module

public import KeplerHand.Ch2C.Mixed
public import KeplerHand.Ch2C.SepA3

/-! Chapter 2, section 7, end: the signs of the mixed derivatives, and formula (18). -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

lemma q_rel {b c : ℝ} (h : 0 < 2 - b - c) :
    qb b c = (1 + qr b c) / (2 - b - c) ∧ qc b c = -((1 - qr b c) / (2 - b - c)) := by
  unfold qb qc qr; constructor <;> field_simp <;> ring

/-- The mixed derivative of `-M f(y)` is at least `(.232M - R(s_j+s_k))/4`. -/
lemma mix_f {m0 M sj sk y : ℝ} (hM : m0 ≤ M) (hm : 0 ≤ m0) (hs : 0 ≤ sj + sk) (h0 : 0 ≤ y)
    (h1 : y ≤ 0.26) : (0.232 * m0 - RB * (sj + sk)) / 4 ≤ -((sj + sk) * f1 y / 4 + M * f2 y / 4) := by
  have a1 : f1 y ≤ RB := by unfold f1; nlinarith
  have a2 : 0.232 ≤ -f2 y := by unfold f2; linarith
  have := mul_le_mul_of_nonneg_left a1 hs
  have := mul_le_mul hM a2 (by norm_num) (hm.trans hM)
  linarith

/-- The mixed derivative of `-.16 M q²`, written as in the text. -/
lemma mix_q {M sj sk b c : ℝ} (h : 0 < 2 - b - c) :
    -(sj / 2 * (0.32 * (qr b c * qc b c)) + sk / 2 * (0.32 * (qr b c * qb b c))
      + M * (0.32 * (qc b c * qb b c + qr b c * qbc b c))) =
    0.32 / (2 - b - c) ^ 2 * (M * (1 - 3 * qr b c ^ 2)
      + (2 - b - c) / 2 * qr b c * (sj * (1 - qr b c) - sk * (1 + qr b c))) := by
  obtain ⟨e1, e2⟩ := q_rel h
  rw [e1, e2]; unfold qbc; field_simp; ring

lemma mix_q_lb {M sj sk b c : ℝ} (hM : 2 ≤ M) (hj : 0 ≤ sj) (hj1 : sj ≤ 0.46) (hk : 0 ≤ sk)
    (hk1 : sk ≤ 0.46) (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26) :
    0.14 < 0.32 / (2 - b - c) ^ 2 * (M * (1 - 3 * qr b c ^ 2)
      + (2 - b - c) / 2 * qr b c * (sj * (1 - qr b c) - sk * (1 + qr b c))) := by
  have hq := (qr_bounds hb hb1 hc hc1).1
  generalize qr b c = q at *
  obtain ⟨q0, q1⟩ := abs_le.1 hq
  have hd : 0 < 2 - b - c := by linarith
  have hd1 : 2 - b - c ≤ 2 := by linarith
  generalize 2 - b - c = d at *
  have hq2 : q ^ 2 ≤ 0.0225 := by nlinarith
  have t1 : 2 * 0.9325 ≤ M * (1 - 3 * q ^ 2) := mul_le_mul hM (by linarith) (by norm_num) (by linarith)
  have t2 : |sj * (1 - q) - sk * (1 + q)| ≤ 0.46 * 1.15 := by
    rw [abs_le]; constructor <;>
      nlinarith [mul_nonneg hj (by linarith : 0 ≤ 1 - q), mul_nonneg hk (by linarith : 0 ≤ 1 + q)]
  have t3 : -(1 * 0.15 * (0.46 * 1.15)) ≤ d / 2 * q * (sj * (1 - q) - sk * (1 + q)) := by
    have : |d / 2 * q * (sj * (1 - q) - sk * (1 + q))| ≤ 1 * 0.15 * (0.46 * 1.15) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ d / 2)]
      exact mul_le_mul (mul_le_mul (by linarith) hq (abs_nonneg _) (by norm_num)) t2
        (abs_nonneg _) (by norm_num)
    exact (abs_le.1 this).1
  have t4 : (0.08:ℝ) ≤ 0.32 / d ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have := mul_le_mul t4 (by linarith : (1.785:ℝ) ≤ M * (1 - 3 * q ^ 2)
    + d / 2 * q * (sj * (1 - q) - sk * (1 + q))) (by norm_num) (by positivity)
  linarith

lemma Smbc_eq {m0 sj sk k ε B0 β γ D b c : ℝ} (h : 0 < 2 - b - c) :
    Smbc m0 sj sk k ε B0 β γ D b c =
      -((sj + sk) * f1 ((b+c)/2) / 4 + (m0 + (sj * b + sk * c) / 2) * f2 ((b+c)/2) / 4)
      + 0.32 / (2 - b - c) ^ 2 * ((m0 + (sj * b + sk * c) / 2) * (1 - 3 * qr b c ^ 2)
        + (2 - b - c) / 2 * qr b c * (sj * (1 - qr b c) - sk * (1 + qr b c)))
      + D * (ε * ((k * (B0 + β * b + γ * c) - (β + γ) * (1 / 3 - 2 * k * ((b + c) / 2))) / 2)) := by
  rw [← mix_q h]; unfold Smbc; ring

/-- `F_bc > 0` without the skew term -/
lemma Smbc_nonneg {m0 sj sk k ε B0 β γ D b c : ℝ} (hm : 2 ≤ m0) (hj : 0 ≤ sj) (hj1 : sj ≤ 0.46)
    (hk : 0 ≤ sk) (hk1 : sk ≤ 0.46) (hkk : k = 0.093 ∨ k = 1/9)
    (hε : ε = 0 ∨ (ε = 1 ∧ |D| ≤ 0.64 ∧ 0 ≤ β + γ ∧ β + γ ≤ 0.665 ∧
      0 ≤ B0 + β * b + γ * c ∧ B0 + β * b + γ * c ≤ 2.13))
    (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26) :
    0 ≤ Smbc m0 sj sk k ε B0 β γ D b c := by
  have hsb := mul_nonneg hj hb
  have hsc := mul_nonneg hk hc
  rw [Smbc_eq (by linarith)]
  have a1 := mix_f (m0 := m0) (M := m0 + (sj * b + sk * c) / 2) (sj := sj) (sk := sk)
    (y := (b+c)/2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have a0 : 0 ≤ (0.232 * m0 - RB * (sj + sk)) / 4 := by unfold RB; linarith
  have a2 := mix_q_lb (M := m0 + (sj * b + sk * c) / 2) (by linarith) hj hj1 hk hk1 hb hb1 hc hc1
  have a3 : -0.08 ≤ D * (ε * ((k * (B0 + β * b + γ * c)
      - (β + γ) * (1 / 3 - 2 * k * ((b + c) / 2))) / 2)) := by
    rcases hε with rfl | ⟨rfl, hD, s0, s1, B1, B2⟩
    · norm_num
    · generalize B0 + β * b + γ * c = B at *
      generalize β + γ = s at *
      have g0 : 0 ≤ 1 / 3 - 2 * k * ((b + c) / 2) := by rcases hkk with rfl | rfl <;> linarith
      have g1 : 1 / 3 - 2 * k * ((b + c) / 2) ≤ 1 / 3 := by rcases hkk with rfl | rfl <;> linarith
      have u1 := mul_nonneg s0 g0
      have u2 := mul_le_mul s1 g1 g0 (by norm_num)
      have v1 : 0 ≤ k * B := by rcases hkk with rfl | rfl <;> positivity
      have v2 : k * B ≤ 2.13 / 9 := by rcases hkk with rfl | rfl <;> linarith
      have w : |1 * ((k * B - s * (1 / 3 - 2 * k * ((b + c) / 2))) / 2)| ≤ 0.12 := by
        rw [abs_le]; constructor <;> linarith
      have := mul_le_mul hD w (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this
      linarith [(abs_le.1 this).1]
  linarith

/-! ### The skew term on `FL`, `b < c`: `E = .23(1-c) q (.948 + .16y - L)` -/

noncomputable def E1 (D b c : ℝ) : ℝ := 0.23 * (1 - c) * qr b c * (0.948 + 0.16 * ((b+c)/2) - D)
noncomputable def E1b (D b c : ℝ) : ℝ :=
  0.23 * (1 - c) * (qb b c * (0.948 + 0.16 * ((b+c)/2) - D) + 0.08 * qr b c)
noncomputable def E1bc (D b c : ℝ) : ℝ :=
  -0.23 * (qb b c * (0.948 + 0.16 * ((b+c)/2) - D) + 0.08 * qr b c)
    + 0.23 * (1 - c) * (qbc b c * (0.948 + 0.16 * ((b+c)/2) - D) + 0.08 * qb b c + 0.08 * qc b c)

lemma E1_b {D b c : ℝ} (h : 2 - b - c ≠ 0) : HasDerivAt (fun b => E1 D b c) (E1b D b c) b := by
  have h1 := (q_b (b := b) (c := c) h).const_mul (0.23 * (1 - c))
  have h2 := (((y_b (b := b) (c := c)).const_mul 0.16).const_add 0.948).sub_const D
  refine (h1.mul h2).congr_deriv ?_
  unfold E1b; ring
lemma E1b_c {D b c : ℝ} (h : 2 - b - c ≠ 0) : HasDerivAt (fun c => E1b D b c) (E1bc D b c) c := by
  have h0 : HasDerivAt (fun c : ℝ => 0.23 * (1 - c)) (0.23 * (-1)) c :=
    ((hasDerivAt_id c).const_sub 1).const_mul 0.23
  have h2 := (((y_c (b := b) (c := c)).const_mul 0.16).const_add 0.948).sub_const D
  refine (h0.mul (((qb_c (b := b) (c := c) h).mul h2).add
    ((q_c (b := b) (c := c) h).const_mul 0.08))).congr_deriv ?_
  unfold E1bc; simp only [Pi.mul_apply, Pi.add_apply]; ring

/-- the mixed derivative of `E`, as in the text -/
lemma E1bc_eq {D b c : ℝ} (h : 0 < 2 - b - c) : E1bc D b c =
    0.115 * (-2 * (1 - qr b c ^ 2) * (0.948 + 0.16 * ((b+c)/2) - D) / (2 - b - c)
      + 0.16 * qr b c ^ 2) := by
  obtain ⟨e1, e2⟩ := q_rel h
  have e3 : 1 - c = (2 - b - c) * (1 + qr b c) / 2 := by unfold qr; field_simp; ring
  unfold E1bc; rw [e1, e2, e3]; unfold qbc; field_simp; ring

/-- `F_bc > 0` on `FL` for `b ≤ c` -/
lemma FL_bc_nonneg {sk k B0 β γ D b c : ℝ} (hk : sk = 0.46) (hD : -0.81 ≤ D) (hD1 : D ≤ 0.64)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 0.26) :
    0 ≤ Smbc 2.23 0 sk k 0 B0 β γ D b c + E1bc D b c := by
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 < 2 - b - c := by linarith
  rw [Smbc_eq hd, E1bc_eq hd]
  have a1 := mix_f (m0 := 2.23) (M := 2.23 + (0 * b + sk * c) / 2) (sj := 0) (sk := sk)
    (y := (b+c)/2) (by subst hk; linarith) (by norm_num) (by subst hk; norm_num) (by linarith) (by linarith)
  have a0 : 0.075 ≤ (0.232 * 2.23 - RB * (0 + sk)) / 4 := by subst hk; unfold RB; norm_num
  have hq := (qr_bounds hb (hbc.trans hc1) hc hc1).1
  have hq' : qr b c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  have ht0 : 0 ≤ 0.948 + 0.16 * ((b+c)/2) - D := by linarith
  have ht : 0.948 + 0.16 * ((b+c)/2) - D ≤ 1.80 := by linarith
  generalize 0.948 + 0.16 * ((b+c)/2) - D = t at *
  generalize qr b c = q at *
  obtain ⟨q0, -⟩ := abs_le.1 hq
  have hq2 : q ^ 2 ≤ 0.0225 := by nlinarith
  have hd1 : 2 - b - c ≤ 2 := by linarith
  generalize 2 - b - c = d at *
  -- `D' ≤ 2`, `q < 0`
  have t1 : 2.23 * 0.9325 ≤ (2.23 + (0 * b + sk * c) / 2) * (1 - 3 * q ^ 2)
      + d / 2 * q * (0 * (1 - q) - sk * (1 + q)) := by
    subst hk
    have : 0 ≤ d / 2 * (-q) * (0.46 * (1 + q)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by norm_num) (by linarith))
    nlinarith [mul_nonneg hc (by linarith : 0 ≤ 1 - 3 * q ^ 2)]
  have t2 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 0.32 / d ^ 2)
  have t3 : -(0.23 * 1.80 / d) ≤ 0.115 * (-2 * (1 - q ^ 2) * t / d + 0.16 * q ^ 2) := by
    have : (1 - q ^ 2) * t ≤ 1 * 1.80 := mul_le_mul (by nlinarith) ht ht0 (by norm_num)
    have := div_le_div_of_nonneg_right this hd.le
    have e : 0.115 * (-2 * (1 - q ^ 2) * t / d + 0.16 * q ^ 2) =
      -(0.23 * ((1 - q ^ 2) * t / d)) + 0.115 * 0.16 * q ^ 2 := by ring
    rw [e]
    have e2 : 0.23 * 1.80 / d = 0.23 * (1 * 1.80 / d) := by ring
    rw [e2]; nlinarith [sq_nonneg q]
  have t4 : -0.042 ≤ 0.32 / d ^ 2 * (2.23 * 0.9325) - 0.23 * 1.80 / d := by
    have hu : 1 / 2 ≤ 1 / d := one_div_le_one_div_of_le hd hd1
    have e : 0.32 / d ^ 2 * (2.23 * 0.9325) - 0.23 * 1.80 / d =
      0.32 * 2.23 * 0.9325 * (1 / d) ^ 2 - 0.23 * 1.80 * (1 / d) := by field_simp
    rw [e]; nlinarith [mul_self_nonneg (1 / d - 1 / 2)]
  have t5 : (2.23 + (0 * b + sk * c) / 2) = 2.23 + (0 * b + sk * c) / 2 := rfl
  linarith

/-! ### The skew term on `HL` -/

lemma HL_skew_mono {b c D : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 0.26) (hD : D ≤ 0.64) :
    (0.115 - 0.23 * c) * qr 0 c * (0.948 + 0.16 * ((0+c)/2) - D) ≤
      (0.115 + 0.02 * b - 0.23 * c) * qr b c * (0.948 + 0.16 * ((b+c)/2) - D) := by
  have hc : 0 ≤ c := hb.trans hbc
  have h := mono_of_deriv (u := 0) (v := b)
    (f := fun b => (0.115 + 0.02 * b - 0.23 * c) * qr b c * (0.948 + 0.16 * ((b+c)/2) - D))
    (f' := fun b => (0.02 * qr b c + (0.115 + 0.02 * b - 0.23 * c) * qb b c)
      * (0.948 + 0.16 * ((b+c)/2) - D) + (0.115 + 0.02 * b - 0.23 * c) * qr b c * 0.08) hb ?_ ?_
  · refine le_trans (le_of_eq ?_) h; simp
  · intro x x0 x1
    have hd : 2 - x - c ≠ 0 := by have : 0 < 2 - x - c := by linarith
                                  exact this.ne'
    have h1 : HasDerivAt (fun b : ℝ => 0.115 + 0.02 * b - 0.23 * c) 0.02 x := by
      simpa using (((hasDerivAt_id x).const_mul 0.02).const_add 0.115).sub_const (0.23 * c)
    have h2 := (((y_b (b := x) (c := c)).const_mul 0.16).const_add 0.948).sub_const D
    refine ((h1.mul (q_b (b := x) (c := c) hd)).mul h2).congr_deriv ?_
    simp only [Pi.mul_apply]; ring
  · intro x x0 x1
    have hd : 0 < 2 - x - c := by linarith
    have hq := (qr_bounds x0 (by linarith) hc hc1).1
    have e1 := (q_rel hd).1
    obtain ⟨q0, q1⟩ := abs_le.1 hq
    have hqb : 0.425 ≤ qb x c := by
      rw [e1, le_div_iff₀ hd]; linarith
    generalize qb x c = Q at *
    generalize qr x c = q at *
    have hδ : 0.0552 ≤ 0.115 + 0.02 * x - 0.23 * c := by linarith
    have hδ1 : 0.115 + 0.02 * x - 0.23 * c ≤ 0.1202 := by linarith
    generalize 0.115 + 0.02 * x - 0.23 * c = δ at *
    have ht : 0.308 ≤ 0.948 + 0.16 * ((x+c)/2) - D := by linarith
    generalize 0.948 + 0.16 * ((x+c)/2) - D = t at *
    have s1 : 0.02046 ≤ 0.02 * q + δ * Q := by
      have := mul_le_mul hδ hqb (by norm_num) (by linarith)
      linarith
    have s2 := mul_le_mul s1 ht (by norm_num) (by linarith)
    have s3 : -(0.1202 * 0.15) ≤ δ * q := by nlinarith
    linarith

/-! ### `F(0,b,c)` in the form used by the mixed derivative test -/

noncomputable def epsP (j k : Lab) : ℝ := if PY j k then 0 else 1

lemma F17s_zero (posL : Bool) (i j k : Lab) {b c D : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    F17s posL i j k 0 b c D =
      (W i 0 * (piB - 2 * AB) + D * M0 i j k + QQ posL j k * D ^ 2
        - (wt j + wt k) * (3 * AB - piB) / 2)
      + (price j k i - sl j * (3 * AB - piB) / 2 + D * sl j / 2) * b
      + (price k i j - sl k * (3 * AB - piB) / 2 + D * sl k / 2) * c
      + Sm (M0 i j k) (sl j) (sl k) (kG posL) (epsP j k) (Bz j k) (Bb j k) (Bc j k) D b c := by
  have x2 : xr 0 b c = (b+c)/2 := by simp [xr]
  have g : GG posL (ww j k 0 b c) = epsP j k * ((b+c)/2/3 - kG posL * ((b+c)/2)^2) := by
    unfold ww pp epsP; rw [x2]
    split_ifs
    · simp [GG]
    · simp [GG]
  unfold F17s NN Sm
  rw [g, x2]; unfold MM BB W; ring

lemma Smooth_split {i j k : Lab} (hr : Row i j k) (posL : Bool) {b c D : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26)
    (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    ∀ b c, 0 ≤ b → b ≤ 0.26 → 0 ≤ c → c ≤ 0.26 →
      0 ≤ Smbc (M0 i j k) (sl j) (sl k) (kG posL) (epsP j k) (Bz j k) (Bb j k) (Bc j k) D b c := by
  intro b c hb hb1 hc hc1
  have hk : kG posL = 0.093 ∨ kG posL = 1/9 := by cases posL <;> simp [kG]
  refine Smbc_nonneg (M0_ge hr).1 (sl_mem j).1 (sl_mem j).2 (sl_mem k).1 (sl_mem k).2 hk ?_ hb hb1 hc hc1
  by_cases hp : PY j k
  · left; simp [epsP, hp]
  · right
    refine ⟨by simp [epsP, hp], ?_, ?_⟩
    · have h1 : Lhi posL ≤ 0.64 := by cases posL <;> norm_num [Lhi]
      have h2 : -0.64 ≤ Llo posL j k := by
        revert hp
        refine row_elim (P := fun _ j k => ¬ PY j k → -0.64 ≤ Llo posL j k)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr <;> intro hp
        all_goals first | exact absurd (by decide) hp | skip
        all_goals cases posL <;> norm_num [Llo, Lneg]
      rw [abs_le]; constructor <;> linarith
    · revert hp
      refine row_elim (P := fun _ j k => ¬ PY j k → 0 ≤ Bb j k + Bc j k ∧ Bb j k + Bc j k ≤ 0.665 ∧
        0 ≤ Bz j k + Bb j k * b + Bc j k * c ∧ Bz j k + Bb j k * b + Bc j k * c ≤ 2.13)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr <;> intro hp
      all_goals first | exact absurd (by decide) hp | skip
      all_goals norm_num [Bz, Bb, Bc]
      all_goals constructor <;> linarith

/-- **Now separate `b, c` at `a = 0`** -/
theorem sepB {i j k : Lab} (hr : Row i j k) (posL : Bool) {b c D : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26)
    (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    F17 posL i j k 0 b 0 D + F17 posL i j k 0 0 c D ≤
      F17 posL i j k 0 b c D + F17 posL i j k 0 0 0 D := by
  have hpos := Smooth_split hr posL hb hb1 hc hc1 hD hD1
  have nz : ∀ b c : ℝ, 0 ≤ b → b ≤ 0.26 → 0 ≤ c → c ≤ 0.26 → 2 - b - c ≠ 0 := by
    intro b c h1 h2 h3 h4
    have : 0 < 2 - b - c := by linarith
    exact this.ne'
  have hDm : D ≤ 0.64 := hD1.trans (by cases posL <;> norm_num [Lhi])
  have ee0 : EE posL j k 0 0 0 D = 0 := by simp [EE, Ege]
  -- the smooth part alone
  have smooth : F17s posL i j k 0 b 0 D + F17s posL i j k 0 0 c D ≤
      F17s posL i j k 0 b c D + F17s posL i j k 0 0 0 D := by
    have h := mixed_jump
      (G₁ := Sm (M0 i j k) (sl j) (sl k) (kG posL) (epsP j k) (Bz j k) (Bb j k) (Bc j k) D)
      (G₂ := Sm (M0 i j k) (sl j) (sl k) (kG posL) (epsP j k) (Bz j k) (Bb j k) (Bc j k) D)
      (fun b c h1 h2 h3 h4 => Sm_b (nz b c h1 h2 h3 h4))
      (fun b c h1 h2 h3 h4 => Sm_b (nz b c h1 h2 h3 h4))
      (fun b c h1 h2 h3 h4 => Smb_c (nz b c h1 h2 h3 h4))
      (fun b c h1 h2 h3 h4 => Smb_c (nz b c h1 h2 h3 h4))
      (fun b c h1 h2 h3 => hpos b c h1 (h2.trans h3) (h1.trans h2) h3)
      (fun b c h1 h2 h3 => hpos b c (h1.trans h2) h3 h1 (h2.trans h3))
      (fun _ _ _ => le_rfl) (fun _ _ _ => rfl) hb hb1 hc hc1
    rw [ite_self] at h
    rw [F17s_zero posL i j k hb le_rfl, F17s_zero posL i j k le_rfl hc, F17s_zero posL i j k hb hc,
      F17s_zero posL i j k le_rfl le_rfl]
    linarith
  by_cases hF : j = F
  · -- `FL`, row 7 (and row 6 has a like free edge)
    subst hF
    have hik : i = L ∧ k = L := by revert hr; cases i <;> cases k <;> decide
    obtain ⟨rfl, rfl⟩ := hik
    have m0 : M0 L F L = 2.23 := by norm_num [M0, wt]
    have s0 : sl F = 0 := rfl
    have s1 : sl L = 0.46 := rfl
    have ep : epsP F L = 0 := by simp [epsP, PY]
    set e : ℝ := if posL then 0.115 * (0.9428 - D) else 0 with he
    have hDl : -0.81 ≤ D := le_trans (by cases posL <;> norm_num [Llo, Lneg]) hD
    have ej : e ≤ 0.115 * (0.948 - D) := by
      rw [he]; split_ifs <;> linarith
    have xz : ∀ b c : ℝ, xr 0 b c = (b+c)/2 := by intro b c; simp [xr]
    have E2 : ∀ b c : ℝ, Ege posL F L 0 b c D = e * (b - c) := by
      intro b c; rw [he]; cases posL <;> simp [Ege]; ring
    have E3 : ∀ b c : ℝ, Elt F L 0 b c D = E1 D b c := by
      intro b c; simp only [Elt, Unl, or_true, and_self, ite_true, xz]
      unfold E1 dl W; norm_num [wt, sl]; ring_nf; simp
    have dE : ∀ b c : ℝ, HasDerivAt (fun b => e * (b - c)) e b := by
      intro b c; simpa using ((hasDerivAt_id b).sub_const c).const_mul e
    have h := mixed_jump
      (G₁ := fun b c => Sm (M0 L F L) (sl F) (sl L) (kG posL) (epsP F L) (Bz F L) (Bb F L) (Bc F L) D b c
        + E1 D b c)
      (G₂ := fun b c => Sm (M0 L F L) (sl F) (sl L) (kG posL) (epsP F L) (Bz F L) (Bb F L) (Bc F L) D b c
        + e * (b - c))
      (fun b c h1 h2 h3 h4 => (Sm_b (nz b c h1 h2 h3 h4)).add (E1_b (nz b c h1 h2 h3 h4)))
      (fun b c h1 h2 h3 h4 => (Sm_b (nz b c h1 h2 h3 h4)).add (dE b c))
      (fun b c h1 h2 h3 h4 => (Smb_c (nz b c h1 h2 h3 h4)).add (E1b_c (nz b c h1 h2 h3 h4)))
      (fun b c h1 h2 h3 h4 => (Smb_c (nz b c h1 h2 h3 h4)).add_const e)
      (fun b c h1 h2 h3 => by
        rw [m0, s0, s1, ep]; exact FL_bc_nonneg rfl hDl hDm h1 h2 h3)
      (fun b c h1 h2 h3 => hpos b c (h1.trans h2) h3 h1 (h2.trans h3))
      (fun b h1 h2 => by
        -- the jump at `b = c`
        have hd : (1 - b) ≠ 0 := by have : 0 < 1 - b := by linarith
                                    exact this.ne'
        have q0 : qr b b = 0 := by simp [qr]
        have q1 : (1 - b) * qb b b = 1/2 := by
          unfold qb; rw [show 2 - b - b = 2 * (1 - b) by ring]; field_simp
        have : E1b D b b = 0.115 * (0.948 + 0.16 * b - D) := by
          unfold E1b; rw [q0]
          linear_combination 0.23 * (0.948 + 0.16 * ((b+b)/2) - D) * q1
        rw [this]; linarith)
      (fun b h1 h2 => by simp [E1, qr]) hb hb1 hc hc1
    have e1 : F17 posL L F L 0 b c D = F17s posL L F L 0 b c D
        + (if b < c then E1 D b c else e * (b - c)) := by
      unfold F17 EE; rw [E2, E3]
    have e2 : F17 posL L F L 0 b 0 D = F17s posL L F L 0 b 0 D + e * (b - 0) := by
      unfold F17 EE; rw [ite_eq_right (not_lt.2 hb), E2]
    have e3 : F17 posL L F L 0 0 c D = F17s posL L F L 0 0 c D + E1 D 0 c := by
      unfold F17 EE
      rcases hc.eq_or_lt with rfl | hc'
      · simp [E2, E1, qr]
      · rw [ite_eq_left hc', E3]
    have e4 : F17 posL L F L 0 0 0 D = F17s posL L F L 0 0 0 D + e * (0 - 0) := by
      unfold F17; rw [ee0]; ring
    rw [e1, e2, e3, e4, F17s_zero posL L F L hb le_rfl, F17s_zero posL L F L le_rfl hc,
      F17s_zero posL L F L hb hc, F17s_zero posL L F L le_rfl le_rfl]
    split_ifs at h ⊢ <;> linarith
  · -- otherwise `E = 0` for `b ≥ c`
    have Eg : ∀ b c, Ege posL j k 0 b c D = 0 := by intro b c; simp [Ege, hF]
    have skew : EE posL j k 0 b 0 D + EE posL j k 0 0 c D ≤ EE posL j k 0 b c D := by
      have z : EE posL j k 0 b 0 D = 0 := by unfold EE; rw [ite_eq_right (not_lt.2 hb), Eg]
      rw [z, zero_add]
      by_cases hu : Unl j k
      · obtain ⟨h | h, rfl⟩ := hu
        swap
        · exact absurd h hF
        subst h
        have E3 : ∀ b c : ℝ, Elt H L 0 b c D =
            (0.115 + 0.02 * b - 0.23 * c) * qr b c * (0.948 + 0.16 * ((b+c)/2) - D) := by
          intro b c; simp only [Elt, Unl, true_or, and_self, ite_true]
          unfold dl W xr; norm_num [wt, sl]; ring_nf; simp
        rcases hc.eq_or_lt with rfl | hc'
        · unfold EE; rw [ite_eq_right (lt_irrefl _), ite_eq_right (not_lt.2 hb), Eg, Eg]
        · unfold EE; rw [ite_eq_left hc', E3, Eg]
          split_ifs with hbc
          · rw [E3]
            refine le_trans (le_of_eq ?_) (HL_skew_mono hb hbc.le hc1 hDm)
            ring
          · have q0 : qr 0 c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            have : 0 ≤ (0.115 + 0.02 * 0 - 0.23 * c) * (-qr 0 c) * (0.948 + 0.16 * ((0+c)/2) - D) :=
              mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
            linarith
      · have : ∀ b c, EE posL j k 0 b c D = 0 := by
          intro b c; unfold EE; rw [Eg]; simp [Elt, hu]
        rw [this, this]
    unfold F17
    rw [ee0]; linarith

/-- **(18)** -/
theorem eq18 {i j k : Lab} (hr : Row i j k) (posL : Bool) {a b c D : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 0.26) (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26)
    (hz : a + (b+c)/2 ≤ 0.39) (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    F17 posL i j k a 0 0 D + F17 posL i j k 0 b 0 D + F17 posL i j k 0 0 c D
      - 2 * F17 posL i j k 0 0 0 D + kap18 posL j k * (a * ((b+c)/2)) ≤ F17 posL i j k a b c D := by
  have h1 := sepA hr posL ha ha1 hb hb1 hc hc1 hz hD hD1
  have h2 := sepB hr posL hb hb1 hc hc1 hD hD1
  linarith

end KeplerHand.Ch2C
