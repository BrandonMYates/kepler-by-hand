module

public import KeplerHand.Ch2B.Eleven
public import KeplerHand.Ch2B.Ref
public import KeplerHand.Ch2B.Angles
public import KeplerHand.Ch2C.Beyond

/-! (11) of Chapter 2 at one edge: the displacement and the quadratic gain `Q`, from (12) and the
transfer term, with the printed constants. -/

@[expose] public section

open Real
namespace KeplerHand.Ch2B
open KeplerHand.Ch2 Lab

/-- What is needed at an edge `j k`: the range of `D` and the quadratic gain. -/
def EdgeGain (j k : Lab) (b c X Y t q : ℝ) : Prop :=
  -Lneg j k ≤ ang t X Y - ang (X + Y - 1) X Y ∧
  ang t X Y - ang (X + Y - 1) X Y ≤ 0.26 + 1.2 * (X + Y - 1) ∧
  (if 0 ≤ ang t X Y - ang (X + Y - 1) X Y then Qpos j k else Qneg j k) *
      (ang t X Y - ang (X + Y - 1) X Y) ^ 2 ≤
    lam j k b c * ((1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y +
      (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * (ang t X Y - ang (X + Y - 1) X Y))
      + (W j b - W k c) / 2 * ((ang X Y t - ang Y t X) - (ang X Y (X + Y - 1) - ang Y (X + Y - 1) X))
      + (W j b - W k c) / 2 * q * (ang t X Y - ang (X + Y - 1) X Y)

namespace Setup
variable {X Y t : ℝ} (h : Setup X Y t)
include h

/-- `B ≥ 0` for `t ≥ v`, `B ≤ 0` for `t ≤ v`, and `|B| < π/2` -/
theorem sgn_sign : (X + Y - 1 ≤ t → 0 ≤ sgnAng t X Y) ∧ (t ≤ X + Y - 1 → sgnAng t X Y ≤ 0) ∧
    sgnAng t X Y < π / 2 := by
  have e := (h.rsin (s := t) Set.right_mem_uIcc).1
  have hr := h.rr_pos
  have hp := pi_gt_three
  have b1 : -(π / 2) < sgnAng t X Y ∧ sgnAng t X Y < π / 2 := by
    rw [sgnArctan _ _ _ (h.tri Set.right_mem_uIcc)]
    exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
  refine ⟨fun ht => ?_, fun ht => ?_, b1.2⟩
  · by_contra hc
    have h1 := mul_neg_of_pos_of_neg hr (sin_neg_of_neg_of_neg_pi_lt (not_le.1 hc) (by linarith [b1.1]))
    rw [e] at h1
    exact absurd h1 (not_lt.2 (div_nonneg (by linarith) (by positivity)))
  · by_contra hc
    have h1 := mul_pos hr (sin_pos_of_pos_of_lt_pi (not_le.1 hc) (by linarith [b1.2]))
    rw [e] at h1
    exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

/-- `s ≤ |L|` for `L ≤ 0` -/
theorem s_le_L (ht : X + Y - 1 ≤ t) : sgnAng t X Y ≤ -(ang t X Y - ang (X + Y - 1) X Y) := by
  have a := h.L_eq
  have b := h.sgn_sign
  have := IA_nonneg h.rr_pos.le (b.1 ht) (by linarith [b.2.2, pi_lt_four, pi_lt_d2])
  linarith

/-- `H(v) ≥ .544` -/
theorem H_ge (hv : X + Y - 1 ≤ 0.316)
    (hP : (1 - (X + Y - 1)) ^ 2 - 0.0169 ≤ 4 * ((1 - X) * (1 - Y))) :
    0.544 ≤ √(gramD (X + Y - 1) X Y) := by
  apply Real.le_sqrt_of_sq_le
  rw [gram_at]
  have hv0 := h.v0
  generalize X + Y - 1 = v at *
  have := mul_le_mul_of_nonneg_right hP (by linarith : 0 ≤ 1 + v)
  have k : 0.5919 ≤ ((1 - v) ^ 2 - 0.0169) * (1 + v) := by
    norm_num at *
    nlinarith [mul_nonneg hv0 (sub_nonneg.2 hv), mul_nonneg (mul_nonneg hv0 hv0) (sub_nonneg.2 hv)]
  norm_num at *; nlinarith

/-- `λ W^{1/3} r = (λ/l²) H(v)/2 ≥ .272 κ` when `λ ≥ 1.201 κ ≥ l² κ` -/
theorem kappa {lam κ : ℝ} (hκ : 0 ≤ κ) (hl : 1.201 * κ ≤ lam) (hv : X + Y - 1 ≤ 0.316)
    (hP : (1 - (X + Y - 1)) ^ 2 - 0.0169 ≤ 4 * ((1 - X) * (1 - Y))) :
    κ * 0.272 ≤ lam * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * rr X Y := by
  have hH := h.H_ge hv hP
  rw [h.H_eq] at hH
  have hr := h.rr_pos
  have hW : 0 < 1 + (X + Y - 1) := by linarith [h.v0]
  have e3 : ((1 + (X + Y - 1)) ^ (1 / 3 : ℝ)) ^ 3 = 1 + (X + Y - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le]; norm_num
  have hl0 : 0 < (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) := by positivity
  have hl1 : (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) ≤ 1.0959 :=
    cube_le (by norm_num) (by rw [e3]; norm_num at *; linarith)
  set l := (1 + (X + Y - 1)) ^ (1 / 3 : ℝ)
  rw [← e3] at hH
  have h2 : l ^ 2 ≤ 1.201 := by nlinarith
  have h3 : κ * l ^ 2 ≤ lam := le_trans (by nlinarith) hl
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hl0.le hr.le)
  have h5 := mul_le_mul_of_nonneg_left hH hκ
  nlinarith

end Setup

/-- (11) at one edge. `κ ≤ λ/l²`, `-D_* ≤ δ q`, `m ≤ 1 - t`. -/
theorem edge_gain {j k : Lab} {b c X Y t q κ Dst m : ℝ} (h : Setup X Y t)
    (hX : 1 / 2 ≤ X) (hY : 1 / 2 ≤ Y) (hl : 0 < lam j k b c) (hκ : 0 ≤ κ) (hκl : 1.201 * κ ≤ lam j k b c)
    (hD : -Dst ≤ (W j b - W k c) / 2 * q) (hD0 : 0 ≤ Dst)
    (hq : Y - X = q * (1 - (X + Y - 1))) (hv : X + Y - 1 ≤ 0.316)
    (hP : (1 - (X + Y - 1)) ^ 2 - 0.0169 ≤ 4 * ((1 - X) * (1 - Y)))
    (hm : 0 < m) (hm1 : m ≤ 0.684) (hmt : m ≤ 1 - t)
    (hup : t ≤ X + Y - 1 → ang t X Y - ang (X + Y - 1) X Y ≤ 0.26 + 1.2 * (X + Y - 1))
    (hcap : t ≤ X + Y - 1 → -0.725 ≤ sgnAng t X Y)
    (hLn : X + Y - 1 ≤ t → 2 * (t - (X + Y - 1)) ≤
      Lneg j k * (√(gramD (X + Y - 1) X Y) + √(gramD t X Y)))
    (hLn0 : 0 ≤ Lneg j k) (hLn1 : Lneg j k ≤ 0.81)
    (qn : Qneg j k ≤ κ * 0.272 * 0.122 - Dst * 0.75 / (2 * m))
    (qp : Qpos j k ≤ κ * 0.272 * 0.1005 - Dst * 0.708 / (2 * 0.684)) :
    EdgeGain j k b c X Y t q := by
  have hv0 := h.v0
  have hk := h.kappa hκ hκl hv hP
  obtain ⟨s0, -⟩ := h.sqrtD (s := X + Y - 1) Set.left_mem_uIcc
  obtain ⟨t0, -⟩ := h.sqrtD (s := t) Set.right_mem_uIcc
  unfold EdgeGain
  rcases le_total (X + Y - 1) t with ht | ht
  · have hmon := angAntitone _ _ X Y ht
    have hch := h.chord.1 ht
    have hlow : -Lneg j k ≤ ang t X Y - ang (X + Y - 1) X Y := by
      have : 2 * (t - (X + Y - 1)) / (√(gramD (X + Y - 1) X Y) + √(gramD t X Y)) ≤ Lneg j k := by
        rw [div_le_iff₀ (by positivity)]; exact hLn ht
      linarith
    refine ⟨hlow, by linarith, ?_⟩
    have g1 := h.gain_L_neg tab_81 (h.sgn_sign.1 ht) (by linarith [h.s_le_L ht])
    have g2 := h.skew hq hD hD0 hm (Hs := 0.75) (fun s _ => h.H_le_75 hX hY)
      (fun s hs => by rw [Set.uIcc_of_le ht] at hs; linarith [hs.2])
    have hg := Q_bound (by norm_num) hk qn hl.le g1 g2
    split_ifs with hz
    · have : ang t X Y - ang (X + Y - 1) X Y = 0 := by linarith
      rw [this] at hg ⊢; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hg ⊢
      linarith
    · linarith
  · have hmon := angAntitone _ _ X Y ht
    refine ⟨by linarith, hup ht, ?_⟩
    rw [ite_eq_left (by linarith)]
    have g1 := h.gain_L_pos tab_725 (h.sgn_sign.2.1 ht) (hcap ht)
    have g2 := h.skew hq hD hD0 (m := 0.684) (by norm_num) (Hs := 0.708)
      (fun s hs => by rw [Set.uIcc_of_ge ht] at hs; exact h.H_le_708 hs.2)
      (fun s hs => by rw [Set.uIcc_of_ge ht] at hs; norm_num at *; linarith [hs.2])
    have hg := Q_bound (by norm_num) hk qp hl.le g1 g2
    linarith

end KeplerHand.Ch2B
