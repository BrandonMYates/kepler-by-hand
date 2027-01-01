module

public import KeplerHand.Ch8A.Below3
public import KeplerHand.Ch8A.Three

/-! Chapter 8, Section 2: the reduction of the score to `R(t)`, the skew bound `B`, and (R4) before
the constants are inserted ("Three elementary quadratic bounds"). -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Supported

/-! ### The score with two contacts, at or below the switch -/
theorem score_two {i j k : Lab} {a b c t x y : ℝ} (hx : x = contact (1 + c) (1 + a))
    (hy : y = contact (1 + a) (1 + b)) (h2 : C k i c a x = 0) (h3 : C i j a b y = 0)
    (hs : lam j k b c * (1 + t) ^ ex j k ≤ W j b + W k c) :
    score i j k a b c t x y =
      (W i a + (W j b + W k c) / 2) * ang t x y + lam j k b c * (1 + t) ^ ex j k * sgnAng t x y
        + (W j b - W k c) / 2 * Es x y t - (W i a + (W j b + W k c)) * Astar
        + (pr i j k * a + pr j k i * b + pr k i j * c)
        + eps i j k * (contact (1 + b) (1 + c) - t) := by
  unfold score term
  rw [h2, h3, ← hx, ← hy, show C j k b c t = W j b + W k c - lam j k b c * (1 + t) ^ ex j k from
    max_eq_left (by linarith)]
  unfold Es
  rw [ang_eq_sgn t x y, ang_eq_sgn x y t, ang_eq_sgn y t x]
  ring

/-! ### The skew bound -/
section
variable {a b c X' Y' t : ℝ}
theorem skew_B (h : Two a b c X' Y') {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hb : b ≤ c → δ * (c - b) ≤ B * (2 - b - c)) : -(δ * qs X' Y') ≤ B := by
  have := h.h₁; have := h.h₂; have := h.h₃; have := h.sum
  rcases le_total c b with hbc | hbc
  · have := mul_nonneg hδ (qs_sgn h hbc); linarith
  · have h1 := qs_le h
    rw [abs_of_nonpos (by linarith : b - c ≤ 0), neg_sub] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : δ * ((c - b) / (2 - b - c)) ≤ B := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; exact hb hbc
    nlinarith [mul_le_mul_of_nonneg_left h2 hδ]
/-- `δ (c-b)/(2-b-c)` "decreases in `b` since `∂_b δ = .13`, `δ > .146` and
`.13 (c-b)(2-b-c) < 2δ(1-c)`"; here `δ = k + .13 b - l c`. -/
theorem skew_anti {k l b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 0.26)
    (hδ : 0.146 < k - l * c) :
    (k + 0.13 * b - l * c) * (c - b) / (2 - b - c) ≤ (k - l * c) * c / (2 - c) := by
  have d : ∀ u ∈ Set.Icc 0 c, HasDerivAt (fun u => (k + 0.13 * u - l * c) * (c - u) / (2 - u - c))
      ((0.13 * (c - u) * (2 - u - c) - 2 * (k + 0.13 * u - l * c) * (1 - c)) / (2 - u - c) ^ 2) u := by
    intro u hu
    have h2 : 2 - u - c ≠ 0 := by linarith [hu.2]
    have i := hasDerivAt_id u
    have n := (((i.const_mul 0.13).const_add k).sub_const (l * c)).mul (i.const_sub c)
    refine (n.div ((i.const_sub 2).sub_const c) h2).congr_deriv ?_
    simp only [id, Pi.mul_apply]; field_simp; ring
  have mono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 c)
    (fun u hu => (d u hu).continuousAt.continuousWithinAt)
    (fun u hu => (d u (interior_subset hu)).hasDerivWithinAt) (fun u hu => by
      have hu := interior_subset hu
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have e1 : 0.13 * (c - u) * (2 - u - c) ≤ 0.13 * 0.26 * 2 :=
        mul_le_mul (by linarith [hu.1]) (by linarith [hu.1, hu.2]) (by linarith [hu.2]) (by norm_num)
      have e2 : 0.146 * 0.74 ≤ (k + 0.13 * u - l * c) * (1 - c) :=
        mul_le_mul (by linarith [hu.1]) (by linarith) (by norm_num) (by linarith [hu.1])
      linarith)
  have := mono (Set.left_mem_Icc.2 (hb.trans hbc)) (⟨hb, hbc⟩ : b ∈ Set.Icc 0 c) hb
  simpa using this

/-- "Set `b = 0` and use `(k-lc)/(2-c) = k/2 - (l-k/2)c/(2-c)`". -/
theorem skew_bound {k l b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 0.26)
    (hδ : 0.146 < k - l * c) (hl : k / 2 ≤ l) :
    (k + 0.13 * b - l * c) * (c - b) ≤ (k / 2 - (l - k / 2) / 2 * c) * c * (2 - b - c) := by
  have h0 : 0 ≤ c := hb.trans hbc
  rw [← div_le_iff₀ (by linarith)]
  refine (skew_anti hb hbc hc hδ).trans ?_
  have h2 : 0 < 2 - c := by linarith
  have e : (k - l * c) * c / (2 - c) = (k / 2 - (l - k / 2) * (c / (2 - c))) * c := by
    field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ h0
  have : c / 2 ≤ c / (2 - c) := div_le_div_of_nonneg_left h0 h2 (by linarith)
  have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 hl)
  linarith

/-- `HM`: `(k, l) = (.24, .36)`, `B = (.12 - .12c)c` -/
theorem B_HM (h : Two a b c X' Y') :
    -((1.46 + 0.26 * b - (0.98 + 0.72 * c)) / 2 * qs X' Y') ≤ (0.12 - 0.12 * c) * c := by
  have ha := h.h₁; have hb := h.h₂; have hc := h.h₃; have := h.sum
  apply skew_B h (by linarith) (mul_nonneg (by linarith) hc)
  intro hbc
  have := skew_bound (k := 0.24) (l := 0.36) hb hbc (by linarith) (by linarith) (by norm_num)
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_)) <;> ring
/-- `HX`: `(k, l) = (.435, .475)`, `B = (.2175 - .12875c)c` -/
theorem B_HX (h : Two a b c X' Y') :
    -((1.46 + 0.26 * b - (0.59 + 0.95 * c)) / 2 * qs X' Y') ≤ (0.2175 - 0.12875 * c) * c := by
  have ha := h.h₁; have hb := h.h₂; have hc := h.h₃; have := h.sum
  apply skew_B h (by linarith) (mul_nonneg (by linarith) hc)
  intro hbc
  have := skew_bound (k := 0.435) (l := 0.475) hb hbc (by linarith) (by linarith) (by norm_num)
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_)) <;> ring

/-! ### The constants -/
theorem J0_lo : 0.67967381889 ≤ π - 2 * Astar := by linarith [pi_gt, Astar_lt]
theorem G_hi : 3 * Astar - π ≤ 0.5512855985 := by linarith [pi_gt, Astar_lt]
theorem rho_hi : √2 / 3 ≤ 0.4714045209 := by linarith [sqrt_two_lt]
theorem k128_lo : 1.085767 ≤ (1.28 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  norm_num
theorem k128_hi : (1.28 : ℝ) ^ (1 / 3 : ℝ) ≤ 1.085768 := by
  rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  norm_num

/-! ### (R4) -/
/-- (R4), with the exact linear coefficient. `R` is the paper's `R`, written with `p·u` for the sum
of the prices and `ct` for the `jk` contact. The paper's `D_±` come from bounding `F₀` and
`(1+v)^{1/3}` in the coefficient of `L`. -/
theorem R4 (h : Two a b c X' Y') (ht : TriDots t X' Y') (ht2 : t ≤ 0.37)
    (hh : HeightGe 0.63 t X' Y')
    {Wi K M₀ M₁ U δ l B Q ε P ct m g S : ℝ} (hWi : 0 ≤ Wi) (hK : 0 ≤ K)
    (hM : Wi + K / 2 = M₀ + M₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hU : M₀ + M₁ ≤ U)
    (hε : 0 ≤ M₀ * 0.4714045209 + ε) (hB : -(δ * qs X' Y') ≤ B) (hB0 : 0 ≤ B)
    (hm0 : 0 < m) (hm : m ≤ 0.74) (hmt : t ≤ 1 - m)
    (hg : g * ((1 + (X' + Y' - 1)) ^ (1 / 3 : ℝ)) ^ 2 ≤ l) (hg0 : 0 ≤ g)
    (hQ : Q + B * (0.75 / (2 * m)) ≤ g * 0.578 * 0.06)
    (hL : ang t X' Y' - ang (X' + Y' - 1) X' Y' ≤ 0.572)
    (hS : S = (Wi + K / 2) * ang t X' Y' + l * (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X' Y'
        + δ * Es X' Y' t - (Wi + K) * Astar + P + ε * (ct - t)) :
    Wi * 0.67967381889 - K * 0.5512855985 / 2 + P
      - (M₀ * 0.4714045209 + ε) * (a + (b + c) / 2 - 1.1 * a * (b + c))
      - 0.4714045209 * M₁ * (a + (b + c) / 2) + 0.169 * M₀ * (a ^ 2 + ((b + c) / 2) ^ 2)
      - 0.16 * U * (0.575 * (b - c)) ^ 2 - 0.99 * B + ε * ct
      + (Wi + K / 2 - l * (1 + (X' + Y' - 1)) ^ (1 / 3 : ℝ) + ε * √(gramD (X' + Y' - 1) X' Y') + B)
        * (ang t X' Y' - ang (X' + Y' - 1) X' Y')
      + Q * (ang t X' Y' - ang (X' + Y' - 1) X' Y') ^ 2
      + ε * (X' + Y' - 1 - t - √(gramD (X' + Y' - 1) X' Y')
        * (ang t X' Y' - ang (X' + Y' - 1) X' Y')) ≤ S := by
  have h1 := displaced (M := Wi + K / 2) h ht ht2 hh hm0 hm hmt hB0 hB rfl hg hg0 hQ
  obtain ⟨z, J, j1, j2, j3⟩ := ref13 h
  have eE : Es X' Y' (X' + Y' - 1) = J * qs X' Y' := j3
  rw [eE] at h1
  have hq := qs_sq h
  have v1 := h.vhi; have v2 := h.vlin; have v3 := v_sq h; have v0 := h.v0
  have ha := h.h₁; have hb := h.h₂; have hc := h.h₃
  have c1 := J0_lo; have c2 := G_hi; have c3 := rho_hi
  have hsk : -B * (0.99 - (ang t X' Y' - ang (X' + Y' - 1) X' Y')) ≤
      δ * qs X' Y' * (J - (ang t X' Y' - ang (X' + Y' - 1) X' Y')) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ B + δ * qs X' Y')
      (by linarith : 0 ≤ J - (ang t X' Y' - ang (X' + Y' - 1) X' Y')),
      mul_nonneg hB0 (sub_nonneg.2 j2)]
  have eZ : ang t X' Y' = ang (X' + Y' - 1) X' Y' + (ang t X' Y' - ang (X' + Y' - 1) X' Y') := by
    ring
  rw [hS]
  have hMM : 0 ≤ Wi + K / 2 := by linarith
  have z2 := mul_le_mul_of_nonneg_left z hMM
  have n1 := mul_le_mul_of_nonneg_left c1 hWi
  have n2 := mul_le_mul_of_nonneg_left c2 hK
  have n3 : (Wi + K / 2) * (√2 / 3 * (X' + Y' - 1)) ≤
      (Wi + K / 2) * (0.4714045209 * (X' + Y' - 1)) := by gcongr
  have n4 : (M₀ * 0.4714045209 + ε) * (X' + Y' - 1) ≤
      (M₀ * 0.4714045209 + ε) * (a + (b + c) / 2 - 1.1 * a * (b + c)) := by gcongr
  have n5 : 0.4714045209 * M₁ * (X' + Y' - 1) ≤ 0.4714045209 * M₁ * (a + (b + c) / 2) := by gcongr
  have n6 : 0.169 * M₀ * (a ^ 2 + ((b + c) / 2) ^ 2) ≤ 0.169 * (Wi + K / 2) * (X' + Y' - 1) ^ 2 := by
    apply mul_le_mul _ v3 (by positivity) (by positivity)
    linarith
  have n7 : 0.16 * (Wi + K / 2) * qs X' Y' ^ 2 ≤ 0.16 * U * (0.575 * (b - c)) ^ 2 := by
    apply mul_le_mul _ hq (by positivity) (by linarith)
    linarith
  have e3 : (Wi + K / 2) * (0.4714045209 * (X' + Y' - 1)) =
      M₀ * 0.4714045209 * (X' + Y' - 1) + 0.4714045209 * M₁ * (X' + Y' - 1) := by rw [hM]; ring
  generalize ang t X' Y' - ang (X' + Y' - 1) X' Y' = L at *
  rw [eZ]
  linarith
end
end KeplerHand.Hex
