module

public import KeplerHand.MixedSquare.Angles
public import KeplerHand.MixedSquare.Edge

/-! Chapter 12 (`MixedSquare.tex`), "The mixed term": `MixedSquareBound`.

* `inv_chord`: the chord of `1/a` exceeds it by at most `.062`.
* `combine`: the lower bound is concave and nondecreasing in `C, L, N`.
* `mixedSquareBound`: `[R_*]` is at least the chord in `u` of `B(s,r,u)`. -/

@[expose] public section

namespace KeplerHand.MixedSquare
open Real

/-- the chord of `1/a` exceeds it by at most `.062` -/
theorem inv_chord {l a d δ : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (ha : a = (1 - 0.26 * l) / 2)
    (hδ : 0.062 * max d 0 ≤ δ) :
    (1 - l) * (d / ((1 - 0) / 2)) + l * (d / ((1 - 0.26) / 2)) - δ ≤ d / a := by
  have a1 : 0.37 ≤ a := by linarith
  have ap : 0 < a := by linarith
  set g := (1 - l) * (1 / ((1 - 0) / 2)) + l * (1 / ((1 - 0.26) / 2)) - 1 / a with hg
  have e : g * a = l * (1 - l) * (0.0169 / 0.185) := by
    rw [hg, sub_mul, one_div_mul_cancel ap.ne', ha]; ring
  have g0 : 0 ≤ g := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_neg_of_neg_of_pos h ap]
  have g1 : g ≤ 0.062 := by
    by_contra h; push Not at h
    nlinarith [sq_nonneg (l - 1 / 2), mul_lt_mul_of_pos_right h ap]
  have e2 : (1 - l) * (d / ((1 - 0) / 2)) + l * (d / ((1 - 0.26) / 2)) - d / a = d * g := by
    rw [hg]; ring
  have := le_max_left d 0
  have h3 := le_max_right d 0
  nlinarith [mul_le_mul_of_nonneg_right this g0, mul_le_mul_of_nonneg_left g1 h3]

/-- `Φ(C,L,N)` is concave and nondecreasing, so the chord may be taken inside. -/
theorem combine {l s r C C0 C1 L L0 L1 N N0 N1 A₁ A₂ : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h0 : 0 ≤ l) (h1 : l ≤ 1) (cC : C = (1 - l) * C0 + l * C1)
    (cL : (1 - l) * L0 + l * L1 ≤ L) (cN : (1 - l) * N0 + l * N1 ≤ N) :
    (1 - l) * (0.85 * (C0 + (L0 * s + N0 * r) / 2)
        + 0.95 * min 0 (C0 - mm * (max (-L0) 0 + max (-N0) 0))
        - A₁ * s * (1.30 - 0.65 * r) - A₂ * r * (1.30 - 0.65 * s))
      + l * (0.85 * (C1 + (L1 * s + N1 * r) / 2)
        + 0.95 * min 0 (C1 - mm * (max (-L1) 0 + max (-N1) 0))
        - A₁ * s * (1.66 - 0.86 * r) - A₂ * r * (1.66 - 0.86 * s)) ≤
      0.85 * (C + (L * s + N * r) / 2) + 0.95 * min 0 (C - mm * (max (-L) 0 + max (-N) 0))
      - A₁ * (s * ((1.30 + 0.36 * l) - (0.65 + 0.21 * l) * r))
      - A₂ * (r * ((1.30 + 0.36 * l) - (0.65 + 0.21 * l) * s)) := by
  have hm : (0 : ℝ) < mm := by unfold mm; norm_num
  have l1 : 0 ≤ 1 - l := by linarith
  have mxL : max (-L) 0 ≤ (1 - l) * max (-L0) 0 + l * max (-L1) 0 := by
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (-L0) 0) l1,
        mul_le_mul_of_nonneg_left (le_max_left (-L1) 0) h0]
    · positivity
  have mxN : max (-N) 0 ≤ (1 - l) * max (-N0) 0 + l * max (-N1) 0 := by
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (-N0) 0) l1,
        mul_le_mul_of_nonneg_left (le_max_left (-N1) 0) h0]
    · positivity
  have mn : (1 - l) * min 0 (C0 - mm * (max (-L0) 0 + max (-N0) 0))
      + l * min 0 (C1 - mm * (max (-L1) 0 + max (-N1) 0)) ≤
      min 0 (C - mm * (max (-L) 0 + max (-N) 0)) := by
    apply le_min
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left 0 (C0 - mm * (max (-L0) 0 + max (-N0) 0))) l1,
        mul_le_mul_of_nonneg_left (min_le_left 0 (C1 - mm * (max (-L1) 0 + max (-N1) 0))) h0]
    · have i0 := mul_le_mul_of_nonneg_left (min_le_right 0 (C0 - mm * (max (-L0) 0 + max (-N0) 0))) l1
      have i1 := mul_le_mul_of_nonneg_left (min_le_right 0 (C1 - mm * (max (-L1) 0 + max (-N1) 0))) h0
      have i2 := mul_le_mul_of_nonneg_left (add_le_add mxL mxN) hm.le
      rw [cC]; linarith
  have j1 := mul_le_mul_of_nonneg_right cL hs
  have j2 := mul_le_mul_of_nonneg_right cN hr
  generalize min 0 (C0 - mm * (max (-L0) 0 + max (-N0) 0)) = m0 at *
  generalize min 0 (C1 - mm * (max (-L1) 0 + max (-N1) 0)) = m1 at *
  generalize min 0 (C - mm * (max (-L) 0 + max (-N) 0)) = m2 at *
  rw [cC]
  linarith

set_option maxHeartbeats 1000000 in
theorem mixedSquareBound (hAD : AngDeriv) : MixedSquareBound := by
  intro w₁ w₂ w₃ s₁ s₂ A₁ A₂ s r l hA₁ hA₂ hss hs hs' hr hr' h0 h1
  have hm : (0 : ℝ) < mm := by unfold mm; norm_num
  set u := 0.26 * l with hu
  set a := (1 - u) / 2 with ha
  have a1 : 0.37 ≤ a := by linarith
  have a2 : a ≤ 0.5 := by linarith
  have ap : 0 < a := by linarith
  set W := w₁ + s₁ * u with hW
  set C := (2 - a) * w₃ - 11 / 27 * (W + w₂) with hC
  set L := (w₂ - (1 - a) * W) / a with hL
  set N := (W - (1 - a) * w₂) / a with hN
  have ang := angle_lower hAD (W₁ := W) (W₂ := w₂) (W₃ := w₃) (L := L) (N := N) a1 a2 hC
    (by rw [hL]; field_simp) (by rw [hN]; field_simp) hs hs' hr hr'
  have ed1 := edge_part hs hs' hr hr' h0 h1
  have ed2 := edge_part hr hr' hs hs' h0 h1
  have sw : ∀ x y, MM u x y = MM u y x := by intro x y; unfold MM; congr 1; ring
  rw [← hu, ← ha] at ed1 ed2
  rw [sw r s, sw r 0] at ed2
  have eT : (1 + u) / 2 = 1 - a := by rw [ha]; ring
  have eR : mixR w₁ w₂ w₃ s₁ A₁ A₂ u s r - mixR w₁ w₂ w₃ s₁ A₁ A₂ u s 0
        - mixR w₁ w₂ w₃ s₁ A₁ A₂ u 0 r + mixR w₁ w₂ w₃ s₁ A₁ A₂ u 0 0 =
      (angS W w₂ w₃ a s r - angS W w₂ w₃ a s 0 - angS W w₂ w₃ a 0 r + angS W w₂ w₃ a 0 0)
      - A₁ * (s ^ 2 * (a + r - s) / MM u s r - s ^ 2 * (a + 0 - s) / MM u s 0)
      - A₂ * (r ^ 2 * (a + s - r) / MM u s r - r ^ 2 * (a + 0 - r) / MM u 0 r) := by
    unfold mixR angS; rw [eT, ← ha, ← hW]; ring
  rw [eR]
  -- interpolation in the lift
  set L0 := mL w₁ w₂ s₁ s₂ 0 with hL0
  set L1 := mL w₁ w₂ s₁ s₂ 0.26 with hL1
  set N0 := mN w₁ w₂ s₁ 0 with hN0
  set N1 := mN w₁ w₂ s₁ 0.26 with hN1
  have cL : (1 - l) * L0 + l * L1 ≤ L := by
    have := inv_chord (d := w₂ - w₁ - s₁) (δ := 0.062 * max (w₂ + s₂ - w₁) 0) h0 h1 ha
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (by norm_num))
    have e : L = W + 2 * s₁ + (w₂ - w₁ - s₁) / a := by
      rw [hL, hW, show u = 1 - 2 * a by rw [ha]; ring]; field_simp; ring
    rw [e, hL0, hL1, hW, hu]; unfold mL
    refine le_trans (le_of_eq ?_) (add_le_add_right this _)
    ring
  have cN : (1 - l) * N0 + l * N1 ≤ N := by
    have := inv_chord (d := w₁ + s₁ - w₂) (δ := 0.062 * max (w₁ + s₁ - w₂) 0) h0 h1 ha le_rfl
    have e : N = w₂ - 2 * s₁ + (w₁ + s₁ - w₂) / a := by
      rw [hN, hW, show u = 1 - 2 * a by rw [ha]; ring]; field_simp; ring
    rw [e, hN0, hN1]; unfold mN
    refine le_trans (le_of_eq ?_) (add_le_add_right this _)
    ring
  have cC : C = (1 - l) * mC w₁ w₂ w₃ s₁ 0 + l * mC w₁ w₂ w₃ s₁ 0.26 := by
    rw [hC, hW, ha, hu]; unfold mC; ring
  set C0 := mC w₁ w₂ w₃ s₁ 0 with hC0
  set C1 := mC w₁ w₂ w₃ s₁ 0.26 with hC1
  have fin := combine (A₁ := A₁) (A₂ := A₂) hs hr h0 h1 cC cL cN
  have t1 := mul_le_mul_of_nonneg_left fin (mul_nonneg hs hr)
  have t2 := mul_le_mul_of_nonneg_left ed1 hA₁
  have t3 := mul_le_mul_of_nonneg_left ed2 hA₂
  change s * r * ((1 - l) * _ + l * _) ≤ _
  refine le_trans t1 ?_
  linarith

end KeplerHand.MixedSquare
