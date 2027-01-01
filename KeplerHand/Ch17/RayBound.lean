module

public import KeplerHand.Ch17.Lam
public import KeplerHand.Ch17.EndPt

/-! Chapter 17, Section 2 of `PureLift.tex`, conclusion: (1) applies with
`Q = [w₁ + 1.14 s₁ - (w₂+w₃)/2]₊ α₁|_{λ=.6}` and gives `.042`; the third angle decreases along the
diagonal. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set

variable {l v : ℝ}

theorem near0 : ∀ᶠ y : ℝ in nhds 0, |y| < 3 / 10 :=
  (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp : |(0 : ℝ)| < 3 / 10)

/-- from degree three on the coefficients of `v α₁` are at most those of `1.14 α₁` -/
theorem aco_114 (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (a : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    aco l a (ff l) (n - 1) ≤ 114 / 100 * aco l a (ff l) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have k := ff_114 h0 h1 (n := m + 2) (by omega)
  have q := sqrt_pos.2 (Q0_pos h0 h1)
  rw [show m + 3 - 1 = m + 1 + 1 from rfl]
  rw [show m + 2 - 1 = m + 1 from rfl] at k
  simp only [aco]
  push_cast at k ⊢
  have e : (1 + 1 / ((m : ℝ) + 2)) * ff l (m + 1) = ff l (m + 1) * (m + 3) / (m + 2) := by
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at k
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left k q.le
  linarith
theorem aco_half (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (a b : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    aco l b (fun n => -GG l n) n ≤ -(aco l a (ff l) n / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have k := GG_ge h0 h1 (n := m + 2) (by omega)
  have q := sqrt_pos.2 (Q0_pos h0 h1)
  simp only [aco]
  have p : 0 < √(Q0 l) * (((m + 2 : ℕ) : ℝ) + 1) := by positivity
  generalize √(Q0 l) * (((m + 2 : ℕ) : ℝ) + 1) = D at *
  have e : -(ff l (m + 2) / D / 2) = (-(ff l (m + 2) / 2)) / D := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (neg_le_neg k) p.le
theorem aco_neg (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (b : ℝ) (n : ℕ) :
    aco l b (fun n => -GG l n) (n + 1) ≤ 0 := by
  have q := sqrt_pos.2 (Q0_pos h0 h1)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [GG_nonneg h0 h1 n]) (by positivity)
theorem aco_pos (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (a : ℝ) (n : ℕ) : 0 < aco l a (ff l) (n + 1) := by
  have q := sqrt_pos.2 (Q0_pos h0 h1)
  exact div_pos (ff_pos h0 h1 n) (by positivity)

/-- the angles on the ray, less a constant -/
noncomputable def b1f (l c v : ℝ) : ℝ := ang (tb l v) (xb v) (xb v) - c
noncomputable def b2f (l c v : ℝ) : ℝ := ang (xb v) (xb v) (tb l v) - c

/-- the error on the ray `B`. Here `C` is any bound for `[w₁ + 1.14 s₁ - (w₂+w₃)/2]₊`. -/
theorem rayB_main (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (c : ℝ) {W S W2 S2 C x : ℝ} (_hW : 0 ≤ W) (hS : 0 ≤ S)
    (hW2 : 0 ≤ W2) (hS2 : 0 ≤ S2) (hC : W + 114 / 100 * S - W2 / 2 ≤ C) (hC0 : 0 ≤ C)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    -(42 / 1000 * C * (x ^ 2 * (1 - x))) ≤
      Er (fun x => (W + S * (13 / 50 * x)) * b1f l c (13 / 50 * x)
          + (W2 + S2 * (13 / 50 * x)) * b2f l c (13 / 50 * x))
        (13 / 50 * (W * (Zb l 0 * Pf l 0) + S * b1f l c 0
          + W2 * -(Zb l 0 * (Pf l 0 / 2 + Lf l 0)) + S2 * b2f l c 0)) x := by
  set a := ang (tb l 0) (xb 0) (xb 0) with ha
  set b := ang (xb 0) (xb 0) (tb l 0) with hb
  obtain ⟨cA, eA⟩ := al1_ser h0 h1
  obtain ⟨cB, eB⟩ := al2_ser h0 h1
  rw [← ha] at cA eA; rw [← hb] at cB eB
  have δ := (conv_one (3 / 10)).smul (-c)
  have cA' := cA.add δ
  have cB' := cB.add δ
  -- the series of the whole function in `v`
  set A' : ℕ → ℝ := fun n => aco l a (ff l) n + -c * (if n = 0 then 1 else 0) with hA'
  set B' : ℕ → ℝ := fun n => aco l b (fun n => -GG l n) n + -c * (if n = 0 then 1 else 0) with hB'
  have cF := ((cA'.smul W).add (cA'.sh.smul S)).add ((cB'.smul W2).add (cB'.sh.smul S2))
  set F : ℕ → ℝ := fun n => W * A' n + S * sh A' n + (W2 * B' n + S2 * sh B' n) with hF
  have eA' : ∀ v, |v| < 3 / 10 → ser A' v = b1f l c v := fun v hv => by
    rw [ser_add cA δ hv, ser_smul, ser_one, ← eA v hv]; unfold b1f; ring
  have eB' : ∀ v, |v| < 3 / 10 → ser B' v = b2f l c v := fun v hv => by
    rw [ser_add cB δ hv, ser_smul, ser_one, ← eB v hv]; unfold b2f; ring
  have eF : ∀ v, |v| < 3 / 10 → ser F v = (W + S * v) * b1f l c v + (W2 + S2 * v) * b2f l c v := by
    intro v hv
    rw [ser_add ((cA'.smul W).add (cA'.sh.smul S)) ((cB'.smul W2).add (cB'.sh.smul S2)) hv,
      ser_add (cA'.smul W) (cA'.sh.smul S) hv, ser_add (cB'.smul W2) (cB'.sh.smul S2) hv,
      ser_smul, ser_smul, ser_smul, ser_smul, ser_sh cA' hv, ser_sh cB' hv, eA' v hv, eB' v hv]
    ring
  have hv : ∀ x ∈ Icc (0 : ℝ) 1, |13 / 50 * x| < 3 / 10 := fun x hx => by
    rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  -- the comparison series
  have t0 : (0 : ℝ) ≤ 3 / 5 := by norm_num
  obtain ⟨cQ, eQ⟩ := al1_ser t0 le_rfl
  set a' := ang (tb (3 / 5) 0) (xb 0) (xb 0) with ha'
  have v1 : |(13 / 50 : ℝ)| < 3 / 10 := by rw [abs_of_pos] <;> norm_num
  have z1 : |(0 : ℝ)| < 3 / 10 := by simp
  have one1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have q1 : HasSum (fun n => C * (aco (3 / 5) a' (ff (3 / 5)) n * (13 / 50) ^ n))
      (C * ang (tb (3 / 5) (13 / 50)) (xb (13 / 50)) (xb (13 / 50))) := by
    rw [eQ _ v1]; exact (cQ.sum v1).mul_left C
  have q2 : HasSum (fun n : ℕ => (n : ℝ) * (C * (aco (3 / 5) a' (ff (3 / 5)) n * (13 / 50) ^ n)))
      (C * (13 / 50 * (Zb (3 / 5) (13 / 50) * Pf (3 / 5) (13 / 50)))) := by
    have d := cQ.d.sum v1
    rw [aco_d t0 le_rfl, ser_smul, ff_ser t0 le_rfl v1, ← aco_d t0 le_rfl a',
      inv_mul_cancel_left₀ (sqrt_pos.2 (Q0_pos t0 le_rfl)).ne'] at d
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    convert (d.mul_left (C * (13 / 50))) using 1
    · funext n; unfold dco; push_cast; ring
    · ring
  have q3 : aco (3 / 5) a' (ff (3 / 5)) 1 = Zb (3 / 5) 0 * Pf (3 / 5) 0 := by
    have := (cQ.hasDerivAt z1).unique ((b1_dv t0 le_rfl z1).congr_of_eventuallyEq (by
      filter_upwards [near0] with y hy
      exact (eQ y hy).symm))
    rw [ser_zero] at this
    simpa [dco] using this
  have main := interp (g := fun x => (W + S * (13 / 50 * x)) * b1f l c (13 / 50 * x)
      + (W2 + S2 * (13 / 50 * x)) * b2f l c (13 / 50 * x))
    (a := fun n => F n * (13 / 50) ^ n) (x := x) hx
    (by simp only [mul_zero, pow_zero, mul_one]
        have := eF 0 z1
        simp only [mul_zero] at this
        rw [← this, ser_zero])
    (by have := cF.sum (hv 1 one1)
        rw [eF _ (hv 1 one1)] at this
        simpa using this)
    (by have := cF.sum (hv x hx)
        rw [eF _ (hv x hx)] at this
        refine this.congr_fun fun n => ?_
        rw [mul_pow]; ring)
    q1 q2
    (fun n hn => by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have k1 := aco_114 h0 h1 a hn
      have k2 := aco_half h0 h1 a b hn
      have k3 := aco_neg h0 h1 b (m + 1)
      have k4 := aco_pos h0 h1 a (m + 2)
      have k5 := coef_lam h0 h1 a a' (n := m + 3) (by omega)
      rw [show m + 3 - 1 = m + 1 + 1 from rfl] at k1
      rw [show m + 2 + 1 = m + 3 from rfl] at k4
      have j1 := mul_le_mul_of_nonneg_left k1 hS
      have j2 := mul_le_mul_of_nonneg_left k2 hW2
      have j3 := mul_nonpos_of_nonneg_of_nonpos hS2 k3
      have j4 := mul_le_mul_of_nonneg_right hC k4.le
      have j5 := mul_le_mul_of_nonneg_left k5 hC0
      have e : F (m + 3) = W * aco l a (ff l) (m + 3) + S * aco l a (ff l) (m + 1 + 1)
          + (W2 * aco l b (fun n => -GG l n) (m + 3) + S2 * aco l b (fun n => -GG l n) (m + 1 + 1)) := by
        simp [hF, hA', hB', sh]
      rw [e]; linarith)
    (fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact mul_nonneg hC0 (mul_nonneg (aco_pos t0 le_rfl a' (m + 2)).le (by positivity)))
  -- the derivative at `0`
  have d1 : F 1 * (13 / 50) ^ 1 = 13 / 50 * (W * (Zb l 0 * Pf l 0) + S * b1f l c 0
          + W2 * -(Zb l 0 * (Pf l 0 / 2 + Lf l 0)) + S2 * b2f l c 0) := by
    have u1 : aco l a (ff l) 1 = Zb l 0 * Pf l 0 := by
      have := (cA.hasDerivAt z1).unique ((b1_dv h0 h1 z1).congr_of_eventuallyEq (by
        filter_upwards [near0] with y hy
        exact (eA y hy).symm))
      rw [ser_zero] at this
      simpa [dco] using this
    have u2 : aco l b (fun n => -GG l n) 1 = -(Zb l 0 * (Pf l 0 / 2 + Lf l 0)) := by
      have := (cB.hasDerivAt z1).unique ((b2_dv h0 h1 z1).congr_of_eventuallyEq (by
        filter_upwards [near0] with y hy
        exact (eB y hy).symm))
      rw [ser_zero] at this
      simpa [dco] using this
    have e : F 1 = W * aco l a (ff l) 1 + S * (a - c)
          + (W2 * aco l b (fun n => -GG l n) 1 + S2 * (b - c)) := by
      simp [hF, hA', hB', sh, aco]; ring
    rw [e, u1, u2]; unfold b1f b2f; ring
  simp only [d1] at main
  refine le_trans ?_ main
  rw [neg_le_neg_iff, q3]
  have w : 0 ≤ x ^ 2 * (1 - x) := mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx.2)
  have e0 : aco (3 / 5) a' (ff (3 / 5)) 0 = a' := rfl
  rw [e0, mul_comm (42 / 1000 * C)]
  refine mul_le_mul_of_nonneg_left ?_ w
  have n1 := delta_gt; have n2 := dot0_lt; have n3 := dot1_lt
  rw [← ha'] at n1
  have := mul_le_mul_of_nonneg_left
    (by linarith : 13 / 50 * (Zb (3 / 5) 0 * Pf (3 / 5) 0)
      + 13 / 50 * (Zb (3 / 5) (13 / 50) * Pf (3 / 5) (13 / 50))
      - 2 * (ang (tb (3 / 5) (13 / 50)) (xb (13 / 50)) (xb (13 / 50)) - a') ≤ 42 / 1000) hC0
  simp only [pow_one, pow_zero, mul_one]
  linarith

/-- the third angle decreases on the diagonal -/
theorem b2_dv_neg (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : 0 ≤ v) (hv' : v < 3 / 10) :
    -(Zb l v * (Pf l v / 2 + Lf l v)) ≤ 0 := by
  have a : |v| < 3 / 10 := by rwa [abs_of_nonneg hv]
  have e := (GG_ser h0 h1).2 v a
  have p : 0 ≤ ser (GG l) v := tsum_nonneg fun n => mul_nonneg (GG_nonneg h0 h1 n).le (pow_nonneg hv n)
  rw [e] at p
  have := (mul_nonneg_iff_of_pos_left (sqrt_pos.2 (Q0_pos h0 h1))).1 p
  linarith

theorem angle3Diag : Angle3Diag := by
  intro l X X' hl hl' h1 h2 h3
  have hl2 : l ≤ 3 / 5 := by norm_num at hl' ⊢; exact hl'
  norm_num at h1 h3
  have r : ∀ x ∈ Icc (0 : ℝ) (13 / 50), |x| < 3 / 10 := fun x hx => by
    rw [abs_of_nonneg hx.1]; linarith [hx.2]
  have anti : AntitoneOn (fun v => ang (xb v) (xb v) (tb l v)) (Icc 0 (13 / 50)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (b2_dv hl hl2 (r x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (b2_dv hl hl2 (r x (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => b2_dv_neg hl hl2 (interior_subset hx).1 (by linarith [(interior_subset hx).2]))
  have e : ∀ Z : ℝ, xb (2 * Z - 1) = Z ∧ tb l (2 * Z - 1) = tl l Z Z := by
    intro Z; constructor <;> simp only [xb, tb, tl] <;> ring
  have := anti (a := 2 * X - 1) (b := 2 * X' - 1) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  simp only [(e X).1, (e X).2, (e X').1, (e X').2] at this
  rwa [ang_swap X X (tl l X X), ang_swap X' X' (tl l X' X')]

end KeplerHand.Ch17
