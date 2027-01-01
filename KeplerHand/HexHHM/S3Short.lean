module

public import KeplerHand.HexHHM.S3Defs
public import KeplerHand.HexHHM.S3ShortR6
public import KeplerHand.HexHHM.S6
public import KeplerHand.Circle
public import KeplerHand.Numerics

/-! Chapter 8, Section 3, "The short bare interval". -/

@[expose] public section

open Real Filter Topology
namespace KeplerHand.HexHHM

/-- no coordinate exceeds `φ = π/2 - q` -/
theorem coord_le_phi {h w : ℝ} (h0 : 0 < h) (h1 : h < 1) (hw : |w| < π / 2)
    (ht : circT h w ≤ 0.63) : w ≤ π / 2 - qq h := by
  have hp : 0 < 1 - h ^ 2 := by nlinarith
  rcases le_total w 0 with hw0 | hw0
  · have := arcsin_le_pi_div_two √(0.185 / (1 - h ^ 2)); unfold qq; linarith
  · have hc := cos_pos_of_abs hw
    have hs : √(0.185 / (1 - h ^ 2)) ≤ cos w := by
      refine sqrt_le_iff.2 ⟨hc.le, ?_⟩
      rw [div_le_iff₀ hp]
      unfold circT at ht; norm_num at *; linarith
    have : qq h ≤ π / 2 - w := by
      unfold qq
      refine (arcsin_le_iff_le_sin ⟨by linarith [sqrt_nonneg (0.185 / (1 - h ^ 2))],
        hs.trans (cos_le_one w)⟩ ⟨by linarith [pi_pos, (abs_lt.1 hw).2], by linarith⟩).2 ?_
      rw [sin_pi_div_two_sub]; exact hs
    linarith

/-- the switch of `HM` is above `.27`: a bare dot exceeds it -/
theorem bare_dot {a b X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 0.26) (hX : -1 < X)
    (h : KHM b a ≤ lamHM b a * (1 + X) ^ (1 / 3 : ℝ)) : 0.27 < X := by
  have hl : 0 < lamHM b a := by unfold lamHM; positivity
  have h1 : 1.0831 * lamHM b a ≤ KHM b a := by unfold KHM lamHM; linarith
  have h2 : 1.0831 ≤ (1 + X) ^ (1 / 3 : ℝ) := by
    by_contra hh; push Not at hh
    nlinarith
  have h3 := pow_le_pow_left₀ (by norm_num) h2 3
  rw [← rpow_natCast ((1 + X) ^ (1 / 3 : ℝ)), ← rpow_mul (by linarith),
    show (1 / 3 : ℝ) * ((3:ℕ):ℝ) = 1 by norm_num, rpow_one] at h3
  norm_num at h3 ⊢; linarith

/-- `p < .365/cos² (.20)`, so `h > .787` -/
theorem short_h {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (x0 : 0 < x) (x1 : x < 0.20)
    (hX : 0.27 < circT h x) : 1 - h ^ 2 < 0.38003 ∧ 0.787 < h ∧ 0.9605 < cos x ^ 2 := by
  have hc : cos 0.20 < cos x :=
    cos_lt_cos_of_nonneg_of_le_pi x0.le (by linarith [pi_gt_three]) x1
  have k0 : (0.9605:ℝ) < cos 0.20 ^ 2 := by num_bound
  have k1 : (0:ℝ) < cos 0.20 := by num_bound
  have hc2 : 0.9605 < cos x ^ 2 := k0.trans (pow_lt_pow_left₀ hc k1.le (by norm_num))
  have hp : 0 < 1 - h ^ 2 := by nlinarith
  have hp2 : 1 - h ^ 2 < 0.38003 := by
    unfold circT at hX
    by_contra hh; push Not at hh
    nlinarith [mul_le_mul hh hc2.le (by norm_num) hp.le]
  exact ⟨hp2, by nlinarith, hc2⟩

/-- `q > .772` -/
theorem short_q {h : ℝ} (h1 : 0 < 1 - h ^ 2) (hp : 1 - h ^ 2 < 0.38003) : 0.772 < qq h := by
  unfold qq
  rw [lt_arcsin_iff_sin_lt' ⟨by linarith [pi_pos], by linarith [pi_gt_d2]⟩]
  have k : sin (0.772:ℝ) ^ 2 < 0.48678 := by num_bound
  refine lt_sqrt_of_sq_lt (k.trans ?_)
  rw [lt_div_iff₀ h1]; norm_num at *; linarith

/-- the other two dots exceed `.46` -/
theorem short_dot {h y : ℝ} (hp0 : 0 < 1 - h ^ 2) (hp : 1 - h ^ 2 < 0.38003) (y0 : 0.572 < y)
    (y1 : y < π / 2) : 0.46 < circT h y := by
  have hc : cos y < cos 0.572 :=
    cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) y0
  have hc0 : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], y1⟩
  have k : cos (0.572:ℝ) ^ 2 < 0.7072 := by num_bound
  have := (pow_lt_pow_left₀ hc hc0.le (two_ne_zero)).trans k
  unfold circT
  nlinarith

/-- `h < .869`, in the form `p ≥ .37/1.5`, from the largest coordinate -/
theorem p_lower {h w : ℝ} (h0 : 0 < 1 - h ^ 2) (hw : π / 6 ≤ w) (hw1 : w < π / 2)
    (ht : circT h w ≤ 0.63) : 0.37 / 1.5 ≤ 1 - h ^ 2 := by
  have hc : cos w ≤ cos (π / 6) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) hw
  have hc0 : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hw1⟩
  have := pow_le_pow_left₀ hc0.le hc 2
  rw [cos_pi_div_six, div_pow, sq_sqrt (by norm_num)] at this
  have k := mul_le_mul_of_nonneg_left this h0.le
  unfold circT at ht
  generalize cos w ^ 2 = C at *
  rw [div_le_iff₀ (by norm_num)]
  norm_num at k ht ⊢
  linarith

/-- "Consequently `∂_X G_X < 0`" -/
theorem short_dG {K Jy Jz t X Y : ℝ} (hK : 2.44 ≤ K) (y0 : 2.44 ≤ Jy) (y1 : Jy < 2.988)
    (z0 : 2.44 ≤ Jz) (z1 : Jz < 2.988) (t0 : 0.46 ≤ t) (t1 : t ≤ 0.63) (Y0 : 0.46 ≤ Y)
    (Y1 : Y ≤ 0.63) (X0 : 0.27 ≤ X) (X1 : X ≤ 0.53) :
    0.5 < √(gramD t X Y) ∧ dGX K Jy Jz t Y X < 0 := by
  have hD : 0.26 ≤ gramD t X Y := by
    refine gramBox 0.26 0.46 0.63 0.27 0.53 0.46 0.63 t X Y t0 t1 X0 X1 Y0 Y1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      <;> norm_num [gramD]
  have hF : 0.5 < √(gramD t X Y) := lt_sqrt_of_sq_lt (by norm_num at *; linarith)
  refine ⟨hF, ?_⟩
  have a1 : 1.22 * 0.92 / 1.53 ^ 2 ≤ K * (t + Y) / (2 * (1 + X) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have e1 : 2.44 * 0.92 ≤ K * (t + Y) := by nlinarith
    have e2 : (1 + X) ^ 2 ≤ 1.53 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have a2 : (Jz - Jy) * (t - Y) / (2 * (1 - X) ^ 2) ≤ 0.55 * 0.17 / (2 * 0.47 ^ 2) := by
    have e1 : (Jz - Jy) * (t - Y) ≤ 0.55 * 0.17 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_nonneg _) (by norm_num)
    have e2 : 0.47 ^ 2 ≤ (1 - X) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    exact div_le_div₀ (by norm_num) e1 (by norm_num) (by linarith)
  have a3 : -(0.127 / 0.5) ≤ (X - t * Y) / √(gramD t X Y) := by
    rw [le_div_iff₀ (by linarith)]
    have : t * Y ≤ 0.63 * 0.63 := mul_le_mul t1 Y1 (by linarith) (by norm_num)
    nlinarith
  unfold dGX
  norm_num at *
  linarith

theorem shortBare : ShortBare := by
  intro a b c h z x y hl h63 h1 hC hm hX x0 x1 hb
  obtain ⟨hf, hmin⟩ := hm
  obtain ⟨ha, hb0, hc0, hs⟩ := hl
  have h0 : 0 < h := by linarith
  have hp0 : 0 < 1 - h ^ 2 := by nlinarith
  obtain ⟨cz, cx, cy, hsum⟩ := id hC
  have z1 := (abs_lt.1 cz).2
  have y1 := (abs_lt.1 cy).2
  have t63 : circT h z ≤ 0.63 := hf.ht.trans (contactSmall b c hb0 hc0 (by linarith)).2
  have Y63 : circT h y ≤ 0.63 := hf.hY.trans (contactSmall c a hc0 ha (by linarith)).2
  have X27 := bare_dot ha hb0 (by linarith) (circT_gt h0 h1 x) hb
  obtain ⟨hp, h787, cx2⟩ := short_h h0 h1 x0 x1 X27
  have hq := short_q hp0 hp
  have zp := coord_le_phi h0 h1 cz t63
  have yp := coord_le_phi h0 h1 cy Y63
  have t46 := short_dot hp0 hp (y := z) (by linarith) z1
  have Y46 := short_dot hp0 hp (y := y) (by linarith) y1
  have pl : 0.37 / 1.5 ≤ 1 - h ^ 2 := by
    rcases le_total (π / 6) z with k | k
    · exact p_lower hp0 k z1 t63
    · exact p_lower hp0 (by linarith [pi_gt_three]) y1 Y63
  have X53 : circT h x ≤ 0.53 := by
    unfold circT; nlinarith [mul_le_mul pl cx2.le (by norm_num) hp0.le]
  have hT : TriDots (circT h z) (circT h x) (circT h y) :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hf.height.1⟩
  -- the two fixed coefficients
  have hbc : KHH b c < 2.988 := by unfold KHH; linarith
  have Jz0 : 2.44 ≤ FHH b c (circT h z) := by
    refine le_min (by unfold KHH; linarith) ?_
    have : (1:ℝ) ≤ (1 + circT h z) ^ (1 / 4 : ℝ) := one_le_rpow (by linarith) (by norm_num)
    linarith
  have Jz1 : FHH b c (circT h z) < 2.988 := (min_le_left _ _).trans_lt hbc
  have Jye : FHM c a (circT h y) = KHM c a := by
    refine min_eq_left (le_of_not_gt fun hh => ?_)
    have := active_dot ha hc0 (by linarith) (circT_gt h0 h1 y) (show Active c a (circT h y) from hh.le)
    linarith
  have Jy0 : 2.44 ≤ FHM c a (circT h y) := by rw [Jye]; unfold KHM; linarith
  have Jy1 : FHM c a (circT h y) < 2.988 := by rw [Jye]; unfold KHM; linarith
  have K0 : 2.44 ≤ KHM b a := by unfold KHM; linarith
  -- `b_x > 0`
  have bpos : 0 < sgnAng (circT h x) (circT h y) (circT h z) := by
    rw [(circleFormulas h x y z h0 h1 hC.rot).2.2.1]
    exact arctan_pos.2 (div_pos (tan_pos_of_pos_of_lt_pi_div_two x0 (by linarith [pi_gt_three])) h0)
  have hhe : 0.63 ^ 2 < h ^ 2 := by nlinarith
  have hstr : 2 * 0.63 ^ 2 * ((1 - circT h z) * (1 - circT h x) * (1 - circT h y)) <
      (1 - 0.63 ^ 2) * gramD (circT h z) (circT h x) (circT h y) := by
    have hg := ((circleFormulas h z x y h0 h1 hC).2.1 h h0 le_rfl).2
    have hP : 0 < (1 - circT h z) * (1 - circT h x) * (1 - circT h y) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hD := hf.height.1
    generalize gramD (circT h z) (circT h x) (circT h y) = D at *
    generalize (1 - circT h z) * (1 - circT h x) * (1 - circT h y) = P at *
    nlinarith [mul_lt_mul_of_pos_right hhe hP, mul_lt_mul_of_pos_right hhe hD]
  obtain ⟨hF, hG⟩ := short_dG K0 Jy0 Jy1 Jz0 Jz1 t46.le t63 Y46.le Y63 X27.le X53
  generalize circT h z = t at *
  generalize circT h x = X at *
  generalize circT h y = Y at *
  have hd := R6_first (base a b c - 0.325 * t + 0.589 * Y) (KHM b a) (FHM c a Y) (FHH b c t) hT
  have dn := sgnDeriv (fun x => x) (fun _ => Y) (fun _ => t) 1 0 0 X (hasDerivAt_id X)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) hT.rot
  have hsc : score a b c t X Y =
      bareX (base a b c - 0.325 * t + 0.589 * Y) (KHM b a) (FHM c a Y) (FHH b c t) t Y X := by
    have : FHM b a X = KHM b a := min_eq_left hb
    unfold score bareX; rw [this]; ring
  have hle : ∀ᶠ x in 𝓝 X, score a b c t x Y ≤
      bareX (base a b c - 0.325 * t + 0.589 * Y) (KHM b a) (FHM c a Y) (FHH b c t) t Y x := by
    filter_upwards [dn.continuousAt.eventually (lt_mem_nhds bpos)] with u hu
    have : FHM b a u ≤ KHM b a := min_le_left _ _
    unfold score bareX
    linarith [mul_le_mul_of_nonneg_right this (le_of_lt hu)]
  have c1 : Continuous fun x => gramD t x Y := by unfold gramD; fun_prop
  have hloc : ∀ᶠ x in 𝓝 X, score a b c t X Y ≤ score a b c t x Y := by
    have e2 := ((by fun_prop : Continuous fun x : ℝ =>
      2 * 0.63 ^ 2 * ((1 - t) * (1 - x) * (1 - Y))).continuousAt (x := X)).eventually_lt
      ((c1.const_mul (1 - 0.63 ^ 2)).continuousAt (x := X)) hstr
    filter_upwards [e2, triDots_near hT, gt_mem_nhds hX] with u k1 k2 k3
    exact hmin t u Y ⟨hf.ht, le_of_lt k3, hf.hY, k2.pos, le_of_lt k1⟩
  have st : GX (KHM b a) (FHM c a Y) (FHH b c t) t Y X = 0 := by
    have lm : IsLocalMin (bareX (base a b c - 0.325 * t + 0.589 * Y) (KHM b a) (FHM c a Y)
        (FHH b c t) t Y) X := by
      filter_upwards [hle, hloc] with u k1 k2
      rw [← hsc]; exact k2.trans k1
    have := lm.hasDerivAt_eq_zero hd
    exact (div_eq_zero_iff.1 this).resolve_right (by linarith)
  exact no_local_min (f := fun x => score a b c t x Y) hsc.symm hle
    ((triDots_near hT).mono fun u hu => R6_first _ _ _ _ hu)
    (R6_stationary _ _ _ hT st)
    (div_neg_of_neg_of_pos hG (by linarith)) hloc

end KeplerHand.HexHHM
