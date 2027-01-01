module

public import KeplerHand.Ch2C.SepB
public import KeplerHand.Ch2C.Ends

/-! Chapter 2, section 8, "Two endpoint draws": formulas (21) and (22). -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

/-- the costs per unit lift on the two axes -/
noncomputable def hB (posL : Bool) (i j k : Lab) (D t : ℝ) : ℝ :=
  hc (price j k i) (sl j) (M0 i j k) (kG posL) (epsP j k) (Bz j k) (Bb j k)
    (if j = F ∧ posL = true then 0.115 * (0.9428 - D) else 0) 0 0 D t
noncomputable def hC (posL : Bool) (i j k : Lab) (D t : ℝ) : ℝ :=
  hc (price k i j) (sl k) (M0 i j k) (kG posL) (epsP j k) (Bz j k) (Bc j k)
    0 (if Unl j k then 1 else 0) ((wt j - wt k) / 2) D t

lemma Sm_axis_b {m0 sj sk k ε B0 β γ D t : ℝ} (h : 1 - t / 2 ≠ 0) :
    Sm m0 sj sk k ε B0 β γ D t 0 - Sm m0 sj sk k ε B0 β γ D 0 0 =
      t * (-((m0 + sj * t / 2) * (RB / 2 - 0.0491 * t + 0.012875 * t ^ 2))
        + D * (-β - ε * ((B0 + β * t) * (1 / 6 - k * t / 4)))
        - 0.04 * (m0 + sj * t / 2) * (t / (1 - t / 2) ^ 2)) := by
  have h2 : 2 - t ≠ 0 := by intro h2; apply h; linarith
  unfold Sm ff qr
  rw [show 2 - t - 0 = 2 * (1 - t / 2) by ring]
  field_simp; ring
lemma Sm_axis_c {m0 sj sk k ε B0 β γ D t : ℝ} (h : 1 - t / 2 ≠ 0) :
    Sm m0 sj sk k ε B0 β γ D 0 t - Sm m0 sj sk k ε B0 β γ D 0 0 =
      t * (-((m0 + sk * t / 2) * (RB / 2 - 0.0491 * t + 0.012875 * t ^ 2))
        + D * (-γ - ε * ((B0 + γ * t) * (1 / 6 - k * t / 4)))
        - 0.04 * (m0 + sk * t / 2) * (t / (1 - t / 2) ^ 2)) := by
  unfold Sm ff qr
  rw [show 2 - 0 - t = 2 * (1 - t / 2) by ring]
  field_simp; ring

lemma axis_b (posL : Bool) (i j k : Lab) {D t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 0.26) :
    F17 posL i j k 0 t 0 D = F17 posL i j k 0 0 0 D + t * hB posL i j k D t := by
  have h : 1 - t / 2 ≠ 0 := by have : 0 < 1 - t / 2 := by linarith
                               exact this.ne'
  have s := Sm_axis_b (m0 := M0 i j k) (sj := sl j) (sk := sl k) (k := kG posL) (ε := epsP j k)
    (B0 := Bz j k) (β := Bb j k) (γ := Bc j k) (D := D) h
  have e0 : EE posL j k 0 0 0 D = 0 := by simp [EE, Ege]
  have e1 : EE posL j k 0 t 0 D = t * (if j = F ∧ posL = true then 0.115 * (0.9428 - D) else 0) := by
    unfold EE Ege; rw [ite_eq_right (not_lt.2 h0)]; split_ifs <;> ring
  unfold F17 hB hc
  rw [e0, e1, F17s_zero posL i j k h0 le_rfl, F17s_zero posL i j k le_rfl le_rfl]
  unfold TT
  linear_combination s

lemma axis_c (posL : Bool) (i j k : Lab) {D t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 0.26)
    (hs : Unl j k → sl k = 0.46) :
    F17 posL i j k 0 0 t D = F17 posL i j k 0 0 0 D + t * hC posL i j k D t := by
  have h : 1 - t / 2 ≠ 0 := by have : 0 < 1 - t / 2 := by linarith
                               exact this.ne'
  have s := Sm_axis_c (m0 := M0 i j k) (sj := sl j) (sk := sl k) (k := kG posL) (ε := epsP j k)
    (B0 := Bz j k) (β := Bb j k) (γ := Bc j k) (D := D) h
  have e0 : EE posL j k 0 0 0 D = 0 := by simp [EE, Ege]
  have e1 : EE posL j k 0 0 t D = -(t * ((if Unl j k then 1 else 0) * (((wt j - wt k) / 2 - 0.23 * t)
      * (0.948 + 0.08 * t - D) / (2 * (1 - t / 2))))) := by
    rcases h0.eq_or_lt with rfl | h0'
    · simp [EE, Ege]
    · unfold EE Elt; rw [ite_eq_left h0']
      split_ifs with hu
      · unfold dl W qr xr
        rw [hs hu, show 2 - 0 - t = 2 * (1 - t / 2) by ring]
        field_simp; ring
      · ring
  unfold F17 hC hc
  rw [e0, e1, F17s_zero posL i j k le_rfl h0, F17s_zero posL i j k le_rfl le_rfl]
  unfold TT
  linear_combination s

/-- the lesser of the two boundary values, at an end `D` of the interval -/
noncomputable def mB (posL : Bool) (i j k : Lab) (D : ℝ) : ℝ := min (hB posL i j k D 0) (hB posL i j k D D0)
noncomputable def mC (posL : Bool) (i j k : Lab) (D : ℝ) : ℝ := min (hC posL i j k D 0) (hC posL i j k D D0)
/-- the affine function on `I` with values `u` at `L₋` and `v` at `L₊` -/
noncomputable def interp (posL : Bool) (j k : Lab) (u v D : ℝ) : ℝ :=
  ((Lhi posL - D) * u + (D - Llo posL j k) * v) / (Lhi posL - Llo posL j k)
/-- the sum of the `m` smallest of the two numbers, at an end -/
noncomputable def Gend (posL : Bool) (i j k : Lab) (m : ℕ) (D : ℝ) : ℝ :=
  match m with
  | 0 => 0
  | 1 => min (mB posL i j k D) (mC posL i j k D)
  | _ => mB posL i j k D + mC posL i j k D
/-- `G_m(L)` -/
noncomputable def Gm (posL : Bool) (i j k : Lab) (m : ℕ) (D : ℝ) : ℝ :=
  interp posL j k (Gend posL i j k m (Llo posL j k)) (Gend posL i j k m (Lhi posL)) D

lemma len_pos (posL : Bool) (j k : Lab) : 0 < Lhi posL - Llo posL j k := by
  have : 0 < Lneg j k := by unfold Lneg; split <;> norm_num
  cases posL
  · simpa [Lhi, Llo] using this
  · norm_num [Lhi, Llo]
lemma interp_mono {posL : Bool} {j k : Lab} {u v u' v' D : ℝ} (hD : Llo posL j k ≤ D)
    (hD1 : D ≤ Lhi posL) (hu : u ≤ u') (hv : v ≤ v') : interp posL j k u v D ≤ interp posL j k u' v' D := by
  unfold interp
  refine div_le_div_of_nonneg_right ?_ (len_pos posL j k).le
  have := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hD1)
  have := mul_le_mul_of_nonneg_left hv (sub_nonneg.2 hD)
  linarith
/-- affine functions of `L` are recovered from their end values -/
lemma interp_affine (posL : Bool) (j k : Lab) (x y D : ℝ) :
    interp posL j k (x + y * Llo posL j k) (x + y * Lhi posL) D = x + y * D := by
  unfold interp
  rw [div_eq_iff (len_pos posL j k).ne']; ring

lemma hB_affine (posL : Bool) (i j k : Lab) (t : ℝ) : ∃ x y : ℝ, ∀ D, hB posL i j k D t = x + y * D := by
  refine ⟨hB posL i j k 0 t, hB posL i j k 1 t - hB posL i j k 0 t, fun D => ?_⟩
  unfold hB hc; split_ifs <;> ring
lemma hC_affine (posL : Bool) (i j k : Lab) (t : ℝ) : ∃ x y : ℝ, ∀ D, hC posL i j k D t = x + y * D := by
  refine ⟨hC posL i j k 0 t, hC posL i j k 1 t - hC posL i j k 0 t, fun D => ?_⟩
  unfold hC hc; ring

/-- the side conditions of the concavity statement -/
lemma ends_ok {i j k : Lab} (hr : Row i j k) (posL : Bool) {D : ℝ} (hD : D = Llo posL j k ∨ D = Lhi posL) :
    (epsP j k = 0 ∨ (epsP j k = 1 ∧ |D| ≤ 0.64 ∧ |Bb j k| ≤ 0.333)) ∧
    (epsP j k = 0 ∨ (epsP j k = 1 ∧ |D| ≤ 0.64 ∧ |Bc j k| ≤ 0.333)) ∧
    (Unl j k → 0 ≤ (0.46 - (wt j - wt k) / 2) * (1.108 - D) ∧
      (0.46 - (wt j - wt k) / 2) * (1.108 - D) ≤ 0.6) := by
  revert hD
  refine row_elim (P := fun _ j k => (D = Llo posL j k ∨ D = Lhi posL) →
    (epsP j k = 0 ∨ (epsP j k = 1 ∧ |D| ≤ 0.64 ∧ |Bb j k| ≤ 0.333)) ∧
    (epsP j k = 0 ∨ (epsP j k = 1 ∧ |D| ≤ 0.64 ∧ |Bc j k| ≤ 0.333)) ∧
    (Unl j k → 0 ≤ (0.46 - (wt j - wt k) / 2) * (1.108 - D) ∧
      (0.46 - (wt j - wt k) / 2) * (1.108 - D) ≤ 0.6)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr <;>
  (cases posL <;> rintro (rfl | rfl) <;>
    norm_num [epsP, PY, Unl, Llo, Lhi, Lneg, Bb, Bc, wt, abs_of_nonneg, abs_of_nonpos, abs_of_pos, abs_of_neg])

lemma kG_or (posL : Bool) : kG posL = 0.093 ∨ kG posL = 1/9 := by cases posL <;> simp [kG]

/-- lower bounds for the costs throughout `I` -/
lemma cost_b {i j k : Lab} (hr : Row i j k) (posL : Bool) {D t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ D0)
    (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    interp posL j k (mB posL i j k (Llo posL j k)) (mB posL i j k (Lhi posL)) D ≤ hB posL i j k D t := by
  obtain ⟨x, y, h⟩ := hB_affine posL i j k t
  rw [h D, ← interp_affine posL j k x y D, ← h, ← h]
  exact interp_mono hD hD1
    (hc_ends (sl_mem j).1 (sl_mem j).2 (M0_ge hr).1 (kG_or posL) (ends_ok hr posL (.inl rfl)).1
      (.inl rfl) h0 h1)
    (hc_ends (sl_mem j).1 (sl_mem j).2 (M0_ge hr).1 (kG_or posL) (ends_ok hr posL (.inr rfl)).1
      (.inl rfl) h0 h1)
lemma cost_c {i j k : Lab} (hr : Row i j k) (posL : Bool) {D t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ D0)
    (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    interp posL j k (mC posL i j k (Llo posL j k)) (mC posL i j k (Lhi posL)) D ≤ hC posL i j k D t := by
  have hu : ∀ D, (D = Llo posL j k ∨ D = Lhi posL) → ((if Unl j k then (1:ℝ) else 0) = 0 ∨
      ((if Unl j k then (1:ℝ) else 0) = 1 ∧ 0 ≤ (0.46 - (wt j - wt k) / 2) * (1.108 - D) ∧
        (0.46 - (wt j - wt k) / 2) * (1.108 - D) ≤ 0.6)) := by
    intro D hD
    by_cases h : Unl j k
    · right; exact ⟨by simp [h], (ends_ok hr posL hD).2.2 h⟩
    · left; simp [h]
  obtain ⟨x, y, h⟩ := hC_affine posL i j k t
  rw [h D, ← interp_affine posL j k x y D, ← h, ← h]
  exact interp_mono hD hD1
    (hc_ends (sl_mem k).1 (sl_mem k).2 (M0_ge hr).1 (kG_or posL) (ends_ok hr posL (.inl rfl)).2.1
      (hu _ (.inl rfl)) h0 h1)
    (hc_ends (sl_mem k).1 (sl_mem k).2 (M0_ge hr).1 (kG_or posL) (ends_ok hr posL (.inr rfl)).2.1
      (hu _ (.inr rfl)) h0 h1)

/-- the term of (21) for an outcome with `m` nonzero draws -/
noncomputable def outcome (posL : Bool) (i j k : Lab) (m : ℕ) (a D : ℝ) : ℝ :=
  F17 posL i j k a 0 0 D + D0 * (Gm posL i j k m D + m * kap18 posL j k * a / 2)

/-- **(21)**: `b`, `c` are rounded independently to `0`, `D₀`, with probabilities `b/D₀`, `c/D₀`
of the nonzero value. -/
theorem eq21 {i j k : Lab} (hr : Row i j k) (posL : Bool) {a b c D : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 0.26) (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26)
    (hz : a + (b+c)/2 ≤ 0.39) (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    (1 - b/D0) * (1 - c/D0) * outcome posL i j k 0 a D
      + (b/D0 * (1 - c/D0) + (1 - b/D0) * (c/D0)) * outcome posL i j k 1 a D
      + b/D0 * (c/D0) * outcome posL i j k 2 a D ≤ F17 posL i j k a b c D := by
  have h18 := eq18 hr posL ha ha1 hb hb1 hc hc1 hz hD hD1
  have hs : Unl j k → sl k = 0.46 := by rintro ⟨_, rfl⟩; rfl
  rw [axis_b posL i j k hb hb1, axis_c posL i j k hc hc1 hs] at h18
  have d0 : (0:ℝ) < D0 := by norm_num [D0]
  have cb := cost_b hr posL hb (show b ≤ D0 from hb1) hD hD1
  have cc := cost_c hr posL hc (show c ≤ D0 from hc1) hD hD1
  -- `G₁ ≤` each cost, `G₂ ≤` their sum
  have g1b : Gm posL i j k 1 D ≤ hB posL i j k D b :=
    (interp_mono hD hD1 (min_le_left _ _) (min_le_left _ _)).trans cb
  have g1c : Gm posL i j k 1 D ≤ hC posL i j k D c :=
    (interp_mono hD hD1 (min_le_right _ _) (min_le_right _ _)).trans cc
  have g2 : Gm posL i j k 2 D ≤ hB posL i j k D b + hC posL i j k D c := by
    refine le_trans (le_of_eq ?_) (add_le_add cb cc)
    change interp posL j k (mB posL i j k (Llo posL j k) + mC posL i j k (Llo posL j k))
      (mB posL i j k (Lhi posL) + mC posL i j k (Lhi posL)) D = _
    unfold interp; ring
  have g0 : Gm posL i j k 0 D = 0 := by simp [Gm, interp, Gend]
  obtain ⟨β, hβ⟩ : ∃ β, β = b / D0 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = c / D0 := ⟨_, rfl⟩
  have eb : b = D0 * β := by rw [hβ]; field_simp
  have ec : c = D0 * γ := by rw [hγ]; field_simp
  have b0 : 0 ≤ β := by rw [hβ]; positivity
  have c0 : 0 ≤ γ := by rw [hγ]; positivity
  have b1 : 0 ≤ 1 - β := by rw [hβ, sub_nonneg, div_le_one d0]; exact hb1
  have c1 : 0 ≤ 1 - γ := by rw [hγ, sub_nonneg, div_le_one d0]; exact hc1
  rw [← hβ, ← hγ]
  unfold outcome
  rw [g0]
  generalize hB posL i j k D b = x at *
  generalize hC posL i j k D c = y at *
  have p1 := mul_le_mul_of_nonneg_left g1b (mul_nonneg d0.le (mul_nonneg b0 c1))
  have p2 := mul_le_mul_of_nonneg_left g1c (mul_nonneg d0.le (mul_nonneg b1 c0))
  have p3 := mul_le_mul_of_nonneg_left g2 (mul_nonneg d0.le (mul_nonneg b0 c0))
  refine le_trans ?_ h18
  rw [eb, ec]
  push_cast
  linarith

/-- the quadratic (22) in `(a, L)` for `F(a,0,0)` -/
noncomputable def ell (posL : Bool) (m : ℕ) (a : ℝ) : ℝ :=
  if posL then (if m = 0 then 2 * D0 * a - D0 ^ 2 else 0) else D0 * a
noncomputable def Q22 (posL : Bool) (i j k : Lab) (m : ℕ) (a D : ℝ) : ℝ :=
  wt i * (piB - 2 * AB) - (wt j + wt k) * TT / 2
    + (price i j k + sl i * (piB - 2 * AB) - M0 i j k * RB) * a
    + ((M0 i j k + sl i * D0) * (0.1964 - 0.103 * D0) - sl i * RB) * a ^ 2
    + D * (M0 i j k - Bz j k + (sl i - Bz j k / 3) * a + kG posL * Bz j k * ell posL m a)
    + QQ posL j k * D ^ 2

/-- **(22)** -/
theorem eq22 {i j k : Lab} (hr : Row i j k) (posL : Bool) (m : ℕ) {a D : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 0.26) (hD : Llo posL j k ≤ D) (hD1 : D ≤ Lhi posL) :
    Q22 posL i j k m a D ≤ F17 posL i j k a 0 0 D := by
  have hB0 : 0 ≤ Bz j k := by cases j <;> cases k <;> norm_num [Bz]
  have e : F17 posL i j k a 0 0 D = wt i * (piB - 2 * AB) - (wt j + wt k) * TT / 2
      + (price i j k + sl i * (piB - 2 * AB) - M0 i j k * RB) * a
      + ((M0 i j k + sl i * a) * (0.1964 - 0.103 * a) - sl i * RB) * a ^ 2
      + D * (M0 i j k - Bz j k + (sl i - Bz j k / 3) * a + kG posL * Bz j k * a ^ 2)
      + QQ posL j k * D ^ 2 := by
    have e0 : EE posL j k a 0 0 D = 0 := by simp [EE, Ege]
    have x1 : xr a 0 0 = a := by simp [xr]
    have w1 : ww j k a 0 0 = a := by unfold ww pp; rw [x1]; split_ifs <;> simp
    have q0 : qr 0 0 = 0 := by simp [qr]
    unfold F17 F17s NN; rw [e0, x1, w1, q0]
    unfold MM BB GG ff W TT; ring
  -- `(M₀+sa)(.1964-.103a)` decreases
  have h1 : (M0 i j k + sl i * D0) * (0.1964 - 0.103 * D0) ≤
      (M0 i j k + sl i * a) * (0.1964 - 0.103 * a) := by
    have m2 := (M0_ge hr).1
    obtain ⟨s0, s1⟩ := sl_mem i
    unfold D0
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 m2), mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 s1),
      mul_nonneg (sub_nonneg.2 ha1) (mul_nonneg s0 ha)]
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg a)
  -- chord or tangent of the square
  have h3 : D * (kG posL * Bz j k * ell posL m a) ≤ D * (kG posL * Bz j k * a ^ 2) := by
    cases posL
    · have d0 : D ≤ 0 := by simpa [Lhi] using hD1
      refine mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left ?_ (by simp [kG]; positivity)) d0
      simp only [ell, D0, Bool.false_eq_true, ite_false]; nlinarith
    · have d0 : 0 ≤ D := by simpa [Llo] using hD
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by simp [kG]; positivity)) d0
      simp only [ell, ite_true]; split_ifs
      · nlinarith [sq_nonneg (a - D0)]
      · exact sq_nonneg a
  rw [e]; unfold Q22; linarith

end KeplerHand.Ch2C
