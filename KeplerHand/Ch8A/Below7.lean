module

public import KeplerHand.Ch8A.Below6

/-! Chapter 8, Section 2, "Below the switch on HM, HX": the three rows of the last table and
**`hexBelow : HexBelow`**. In each row `a` is the lift at the opposite vertex, `b` the lift at `H`,
`c` the lift at the other endpoint, `y = (b+c)/2`. -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Supported

/-! ### Coefficients at the two contacts -/
theorem C_HH_contact {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    C Lab.H Lab.H b c (contact (1 + b) (1 + c)) = 0 := by
  have := CHH_contact contactBounds hb hc h
  rw [← this]
  simp only [C, lam, ex, Supported.Cf, W, wt, sl]
  congr 2; ring
theorem C_MH_contact {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    C Lab.M Lab.H b c (contact (1 + b) (1 + c)) = 0 := by
  have := C_HM_contact contactBounds hc hb (by linarith)
  rw [contact_comm] at this; rw [← C_swap]; exact this
theorem C_XH_contact {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    C Lab.X Lab.H b c (contact (1 + b) (1 + c)) = 0 := by
  have := C_X_contact contactBounds (j := Lab.H) (k := Lab.X) ⟨.inl rfl, rfl⟩ hc hb (by linarith)
  rw [contact_comm] at this; rw [← C_swap]; exact this
theorem C_XM_contact {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) :
    C Lab.X Lab.M b c (contact (1 + b) (1 + c)) = 0 := by
  have := C_X_contact contactBounds (j := Lab.M) (k := Lab.X) ⟨.inr rfl, rfl⟩ hc hb (by linarith)
  rw [contact_comm] at this; rw [← C_swap]; exact this

/-! ### Row `M`, the free side `HX` -/
set_option maxHeartbeats 1000000 in
theorem rowM : BelowSwitch Lab.M Lab.H Lab.X := by
  intro a b c t hA hsw
  obtain ⟨h, hT, hD⟩ := face_data hA
  have ha := hA.h₁; have hb := hA.h₂; have hc := hA.h₃; have hs := hA.sum
  have he : 0 ≤ 0.26 - a - b - c := by linarith
  rw [score_two (i := Lab.M) (j := Lab.H) (k := Lab.X) rfl rfl
    (C_XM_contact hc ha (by linarith)) (C_MH_contact ha hb (by linarith)) hsw]
  simp only [W, wt, sl, lam, ex, pr, eps] at hsw ⊢
  change _ ≤ _ * ang t (Xc a c) (Yc a b) + _ * sgnAng t (Xc a c) (Yc a b)
    + _ * Es (Xc a c) (Yc a b) t - _ + _ + _
  generalize Xc a c = X at *
  generalize Yc a b = Y at *
  have t1 := hT.lo₁
  have ht : t ≤ 0.28 := switch_HX (by linarith) (by linarith) hsw
  have k0 : (0 : ℝ) < 1.28 ^ (1 / 3 : ℝ) := by positivity
  have k1 := k128_lo; have k2 := k128_hi
  have l1 : (1.46 + 0.26 * b + (0.59 + 0.95 * c)) / 1.28 ^ (1 / 3 : ℝ) ≤
      (2.05 + 0.26 * b + 0.95 * c) * 0.921009 := by
    rw [div_le_iff₀ k0]; nlinarith
  have l2 : (2.05 + 0.26 * b + 0.95 * c) * 0.921006 ≤
      (1.46 + 0.26 * b + (0.59 + 0.95 * c)) / 1.28 ^ (1 / 3 : ℝ) := by
    rw [le_div_iff₀ k0]; nlinarith
  generalize (1.46 + 0.26 * b + (0.59 + 0.95 * c)) / (1.28 : ℝ) ^ (1 / 3 : ℝ) = l at *
  have N1 := L_lo h hT (N := 0.40) (T := 0.28) ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have N2 := L_hi h hT hD
  have N3 : ang t X Y - ang (X + Y - 1) X Y ≤ 0.572 := by linarith
  have v0 := h.v0; have v1 := h.v1; have v2 := h.vlin; have va := h.va
  -- "the gain coefficient": here `|δ q_*| ≤ .469(.15)`
  have skewHX : (0.2175 - 0.12875 * c) * c ≤ 0.469 * 0.15 := by nlinarith [mul_nonneg hc (by linarith : 0 ≤ 0.26 - c)]
  have R := R4 h hT (by linarith) hD (Wi := 0.98 + 0.72 * a) (K := 2.05 + 0.26 * b + 0.95 * c)
    (M₀ := 2.005) (M₁ := 0.72 * a + 0.13 * b + 0.475 * c) (U := 2.1922)
    (δ := (1.46 + 0.26 * b - (0.59 + 0.95 * c)) / 2) (l := l) (B := (0.2175 - 0.12875 * c) * c)
    (Q := 0) (ε := 0) (P := 0.965 * a + 0.89 * b + 0.94 * c) (ct := 0) (m := 0.72) (g := 1.60)
    (S := _) (by linarith) (by linarith) (by ring) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (B_HX h) (mul_nonneg (by linarith) hc) (by norm_num) (by norm_num) (by linarith)
    (by nlinarith [psq v0 v1]) (by norm_num) (by linarith [skewHX]) N3 rfl
  have T1 := tabM_R ha hb hc he
  have T2 := tabM_Dp ha hb hc he
  have T3 := tabM_Dm ha hb hc he
  have p1 := cbrt_hi v0; have p2 := cbrt_lo v0 v1
  have q1 : l * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) ≤
      (2.05 + 0.26 * b + 0.95 * c) * 0.921009 * (1 + (a + (b + c) / 2) / 3) :=
    mul_le_mul l1 (by linarith) (by positivity) (by linarith)
  have q2 : (2.05 + 0.26 * b + 0.95 * c) * 0.921006 * (1 + 0.308 * a) ≤
      l * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) :=
    mul_le_mul l2 (by linarith) (by linarith) (le_trans (by linarith) l2)
  generalize l * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) = lp at *
  generalize ang t X Y - ang (X + Y - 1) X Y = L at *
  obtain ⟨D, hDe⟩ : ∃ D, D = 0.98 + 0.72 * a + (2.05 + 0.26 * b + 0.95 * c) / 2 - lp
      + 0 * √(gramD (X + Y - 1) X Y) + (0.2175 - 0.12875 * c) * c := ⟨_, rfl⟩
  rw [← hDe] at R
  have D1 : -0.035 ≤ D := by linarith
  have D2 : D ≤ 0.154 := by linarith
  have fin : 0 < 0.097 + D * L := by
    clear R T1 T2 T3 q1 q2 hDe
    rcases le_total 0 L with h0 | h0
    · have := mul_le_mul_of_nonneg_right D1 h0; linarith
    · have := mul_le_mul_of_nonpos_right D2 h0; linarith
  refine le_trans ?_ (R.trans (le_of_eq (by ring)))
  linarith

/-! ### Row `H`, the free side `HM` in `HHM` -/
set_option maxHeartbeats 1000000 in
theorem rowH : BelowSwitch Lab.H Lab.H Lab.M := by
  intro a b c t hA hsw
  obtain ⟨h, hT, hD⟩ := face_data hA
  have ha := hA.h₁; have hb := hA.h₂; have hc := hA.h₃; have hs := hA.sum
  have he : 0 ≤ 0.26 - a - b - c := by linarith
  have ct := (contactBounds b c hb (by linarith) hc (by linarith)).2.1
  rw [score_two (i := Lab.H) (j := Lab.H) (k := Lab.M) rfl rfl
    (C_MH_contact hc ha (by linarith)) (C_HH_contact ha hb (by linarith)) hsw]
  simp only [W, wt, sl, lam, ex, pr, eps] at hsw ⊢
  change _ ≤ _ * ang t (Xc a c) (Yc a b) + _ * sgnAng t (Xc a c) (Yc a b)
    + _ * Es (Xc a c) (Yc a b) t - _ + _ + _
  generalize Xc a c = X at *
  generalize Yc a b = Y at *
  have t1 := hT.lo₁
  have ht : t ≤ 0.37 := switch_HM hb hc (by linarith) (by linarith) hsw
  have N1 := L_lo h hT (N := 0.53) (T := 0.37) ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have N2 := L_hi h hT hD
  have N3 : ang t X Y - ang (X + Y - 1) X Y ≤ 0.572 := by linarith
  have v0 := h.v0; have v1 := h.v1; have v2 := h.vlin; have va := h.va; have v8 := v_ge8 h
  -- "the gain coefficient": here `|δ q_*| ≤ .024`
  have skewHM : (0.12 - 0.12 * c) * c ≤ 0.024 := by nlinarith [mul_nonneg hc (by linarith : 0 ≤ 0.26 - c)]
  have R := R4 h hT (by linarith) hD (Wi := 1.46 + 0.26 * a) (K := 2.44 + 0.26 * b + 0.72 * c)
    (M₀ := 2.68) (M₁ := 0.26 * a + 0.13 * b + 0.36 * c) (U := 2.7736)
    (δ := (1.46 + 0.26 * b - (0.98 + 0.72 * c)) / 2) (l := 2.25 + 0.25 * b + 0.45 * c)
    (B := (0.12 - 0.12 * c) * c)
    (Q := 0.045) (ε := -0.589) (P := 0.875 * a + 0.875 * b + 1 * c)
    (ct := contact (1 + b) (1 + c)) (m := 0.63) (g := 1.92)
    (S := _) (by linarith) (by linarith) (by ring) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (B_HM h) (mul_nonneg (by linarith) hc) (by norm_num) (by norm_num) (by linarith)
    (by nlinarith [psq v0 v1]) (by norm_num) (by linarith [skewHM]) N3 rfl
  have T1 := tabH_R ha hb hc he
  have T2 := tabH_Dp ha hb hc he
  have T3 := tabH_Dm ha hb hc he
  have T4 := tabH_p ha hb hc he
  have T5 := tabH_m ha hb hc he
  have p1 := cbrt_hi v0; have p2 := cbrt_lo v0 v1
  have q1 : (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) ≤
      (2.25 + 0.25 * b + 0.45 * c) * (1 + (a + (b + c) / 2) / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have q2 : (2.25 + 0.25 * b + 0.45 * c) * (1 + 0.308 * a) ≤
      (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have f1 := F0_minus h
  have f2 := F0_plus h
  have LA := last_nonpos h hT rfl N1
  generalize (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) = lp at *
  generalize ang t X Y - ang (X + Y - 1) X Y = L at *
  generalize √(gramD (X + Y - 1) X Y) = F at *
  obtain ⟨D, hDe⟩ : ∃ D, D = 1.46 + 0.26 * a + (2.44 + 0.26 * b + 0.72 * c) / 2 - lp
      + -0.589 * F + (0.12 - 0.12 * c) * c := ⟨_, rfl⟩
  rw [← hDe] at R
  have D1 : 0.0135 - 0.324 * a - 0.434 * b - 0.313 * c ≤ D := by linarith
  have D2 : D ≤ 0.0136 + 0.035 * b + 0.167 * c := by linarith
  have fin : 0 ≤ 0.0252 + 0.377 * a + 0.154 * b + 0.051 * c + D * L + 0.045 * L ^ 2 := by
    clear R T1 T2 T3 q1 q2 hDe
    rcases le_total 0 L with h0 | h0
    · have m := mul_le_mul_of_nonneg_right D1 h0
      nlinarith [sq_nonneg (0.09 * L + (0.0135 - 0.324 * a - 0.434 * b - 0.313 * c))]
    · have m := mul_le_mul_of_nonpos_right D2 h0
      nlinarith [sq_nonneg (0.09 * L + (0.0136 + 0.035 * b + 0.167 * c))]
  refine le_trans ?_ (R.trans (le_of_eq (by ring)))
  linarith [mul_nonneg hb hc]

/-! ### Row `X`, the free side `HM` in `HMX` -/
set_option maxHeartbeats 1000000 in
theorem rowX : BelowSwitch Lab.X Lab.H Lab.M := by
  intro a b c t hA hsw
  obtain ⟨h, hT, hD⟩ := face_data hA
  have ha := hA.h₁; have hb := hA.h₂; have hc := hA.h₃; have hs := hA.sum
  have he : 0 ≤ 0.26 - a - b - c := by linarith
  have ct := (contactBounds b c hb (by linarith) hc (by linarith)).1
  rw [score_two (i := Lab.X) (j := Lab.H) (k := Lab.M) rfl rfl
    (C_X_contact contactBounds ⟨.inr rfl, rfl⟩ hc ha (by linarith))
    (C_XH_contact ha hb (by linarith)) hsw]
  simp only [W, wt, sl, lam, ex, pr, eps] at hsw ⊢
  change _ ≤ _ * ang t (Xc a c) (Yc a b) + _ * sgnAng t (Xc a c) (Yc a b)
    + _ * Es (Xc a c) (Yc a b) t - _ + _ + _
  generalize Xc a c = X at *
  generalize Yc a b = Y at *
  have t1 := hT.lo₁
  have ht : t ≤ 0.37 := switch_HM hb hc (by linarith) (by linarith) hsw
  have N1 := L_lo h hT (N := 0.53) (T := 0.37) ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have N2 := L_hi h hT hD
  have N3 : ang t X Y - ang (X + Y - 1) X Y ≤ 0.572 := by linarith
  have v0 := h.v0; have v1 := h.v1; have v2 := h.vlin; have va := h.va
  -- "the gain coefficient": here `|δ q_*| ≤ .024`
  have skewHM : (0.12 - 0.12 * c) * c ≤ 0.024 := by nlinarith [mul_nonneg hc (by linarith : 0 ≤ 0.26 - c)]
  have R := R4 h hT (by linarith) hD (Wi := 0.59 + 0.95 * a) (K := 2.44 + 0.26 * b + 0.72 * c)
    (M₀ := 1.81) (M₁ := 0.95 * a + 0.13 * b + 0.36 * c) (U := 2.057)
    (δ := (1.46 + 0.26 * b - (0.98 + 0.72 * c)) / 2) (l := 2.25 + 0.25 * b + 0.45 * c)
    (B := (0.12 - 0.12 * c) * c)
    (Q := 0.045) (ε := 0.589) (P := 0.94 * a + 0.89 * b + 0.965 * c)
    (ct := contact (1 + b) (1 + c)) (m := 0.63) (g := 1.92)
    (S := _) (by linarith) (by linarith) (by ring) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (B_HM h) (mul_nonneg (by linarith) hc) (by norm_num) (by norm_num) (by linarith)
    (by nlinarith [psq v0 v1]) (by norm_num) (by linarith [skewHM]) N3 rfl
  have T1 := tabX_R ha hb hc he
  have T2 := tabX_Dp ha hb hc he
  have T3 := tabX_Dm ha hb hc he
  have T4 := tabX_R0 ha hb hc he
  have T5 := tabX_exp ha hb hc he
  have T6 := tabX_fin ha hb hc he
  have p1 := cbrt_hi v0; have p2 := cbrt_lo v0 v1
  have q1 : (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) ≤
      (2.25 + 0.25 * b + 0.45 * c) * (1 + (a + (b + c) / 2) / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have q2 : (2.25 + 0.25 * b + 0.45 * c) * (1 + 0.308 * a) ≤
      (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have f1 := F0_minus h
  have f2 := F0_plus h
  have LA := last_neg h hT (L := ang t X Y - ang (X + Y - 1) X Y) rfl
  have LB := last_pos (P := 0.26 + 1.2 * (a + (b + c) / 2)) h hT (L := ang t X Y - ang (X + Y - 1) X Y) rfl
  generalize (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) = lp at *
  generalize ang t X Y - ang (X + Y - 1) X Y = L at *
  generalize √(gramD (X + Y - 1) X Y) = F at *
  obtain ⟨D, hDe⟩ : ∃ D, D = 0.59 + 0.95 * a + (2.44 + 0.26 * b + 0.72 * c) / 2 - lp
      + 0.589 * F + (0.12 - 0.12 * c) * c := ⟨_, rfl⟩
  rw [← hDe] at R
  have D1 : -0.0236 - 0.073 * a - 0.661 * b - 0.551 * c ≤ D := by linarith
  have D2 : D ≤ 0 := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = X + Y - 1 - t - F * L := ⟨_, rfl⟩
  rw [← hV] at R
  have fin : 0 ≤ RX a b c + D * L + 0.045 * L ^ 2 + 0.589 * V := by
    clear R T1 T2 T3 q1 q2 hDe
    rcases le_total 0 L with h0 | h0
    · have V1 := LB h0 N2
      rw [← hV] at V1
      have m := mul_le_mul_of_nonneg_right D1 h0
      obtain ⟨s, hs'⟩ : ∃ s, s = a + (b + c) / 2 := ⟨_, rfl⟩
      rw [← hs'] at V1 T5 N2
      have s0 : 0 ≤ s := by linarith
      have s1 : s ≤ 0.26 := by linarith
      -- the net quadratic cost is at most `.047`
      have cost : 0.589 * ((1 - 1.392 * s) / 8 + 0.70711 * (0.26 + 1.2 * s) / 6) - 0.045 ≤ 0.047 := by
        linarith
      have c1 := mul_le_mul_of_nonneg_right cost (sq_nonneg L)
      have c2 : L ^ 2 ≤ (0.26 + 1.2 * s) ^ 2 := by gcongr
      have c3 : (-0.0236 - 0.073 * a - 0.661 * b - 0.551 * c) * (0.26 + 1.2 * s) ≤
          (-0.0236 - 0.073 * a - 0.661 * b - 0.551 * c) * L :=
        mul_le_mul_of_nonpos_left N2 (by linarith)
      linarith
    · have V1 := LA h0
      rw [← hV] at V1
      have m := mul_nonneg_of_nonpos_of_nonpos D2 h0
      nlinarith
  refine le_trans ?_ (R.trans (le_of_eq (by ring)))
  linarith

/-- **Below the switch on `HM`, `HX`**: rows `M`, `H`, `X` of the last table of Section 2. -/
theorem hexBelow : HexBelow := ⟨rowM, rowH, rowX⟩

end KeplerHand.Hex
#print axioms KeplerHand.Hex.hexBelow
