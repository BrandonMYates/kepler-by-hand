module

public import KeplerHand.HexHHM.S3Defs
public import KeplerHand.CircleCurv
public import KeplerHand.Trig
public import KeplerHand.Numerics
public import KeplerHand.Ch3A.S7a

/-! Chapter 8, Section 3, main line, first part: the caps on the section coordinates, the
branches of the two edge terms, and what a minimum says about them. -/

@[expose] public section

open Real Filter Topology
namespace KeplerHand.HexHHM

/-! ### The caps -/

/-- The three coordinates `z, x, y` at height `h ≥ .63`, all dots at most `.63`. -/
structure Caps (h z x y : ℝ) : Prop where
  h63 : 0.63 ≤ h
  h1 : h < 1
  comp : IsComp z x y
  tz : circT h z ≤ 0.63
  tx : circT h x ≤ 0.63
  ty : circT h y ≤ 0.63

namespace Caps
variable {h z x y : ℝ}

theorem rot (H : Caps h z x y) : Caps h x y z := ⟨H.h63, H.h1, H.comp.rot, H.tx, H.ty, H.tz⟩
theorem h0 (H : Caps h z x y) : 0 < h := by linarith [H.h63]
theorem p_le (H : Caps h z x y) : 1 - h ^ 2 ≤ 0.6031 := by nlinarith [H.h63]
theorem p_pos (H : Caps h z x y) : 0 < 1 - h ^ 2 := by nlinarith [H.h63, H.h1]

theorem cos_sq (H : Caps h z x y) : 0.185 ≤ (1 - h ^ 2) * cos z ^ 2 := by
  have := H.tz; unfold circT at this; linarith

/-- `h < .869` in the form `p ≥ .24666`: some coordinate is at least `π/6` -/
theorem p_ge (H : Caps h z x y) : 0.24666 ≤ 1 - h ^ 2 := by
  have key : ∀ {z x y : ℝ}, Caps h z x y → π / 6 ≤ z → 0.24666 ≤ 1 - h ^ 2 := by
    intro z x y H hz
    have c1 : cos z ≤ cos (π / 6) := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos])
      (by linarith [(abs_lt.1 H.comp.1).2, pi_pos]) hz
    rw [cos_pi_div_six] at c1
    have c0 := cos_pos_of_abs H.comp.1
    have c2 : cos z ^ 2 ≤ (√3 / 2) ^ 2 := pow_le_pow_left₀ c0.le c1 2
    rw [div_pow, sq_sqrt (by norm_num)] at c2
    have := H.cos_sq
    nlinarith [mul_le_mul_of_nonneg_left c2 H.p_pos.le]
  have hs := H.comp.2.2.2
  by_contra hn
  have a1 : z < π / 6 := by by_contra h'; push Not at h'; exact hn (key H h')
  have a2 : x < π / 6 := by by_contra h'; push Not at h'; exact hn (key H.rot h')
  have a3 : y < π / 6 := by by_contra h'; push Not at h'; exact hn (key H.rot.rot h')
  linarith

/-- `h < .869` -/
theorem h_lt (H : Caps h z x y) : h < 0.869 := by nlinarith [H.p_ge, H.h63]

theorem r_ge (H : Caps h z x y) : 0.3067 ≤ 0.185 / (1 - h ^ 2) := by
  rw [le_div_iff₀ H.p_pos]; nlinarith [H.p_le]
theorem r_le (H : Caps h z x y) : 0.185 / (1 - h ^ 2) ≤ 0.7501 := by
  rw [div_le_iff₀ H.p_pos]; nlinarith [H.p_ge]

theorem sin_qq (H : Caps h z x y) : sin (qq h) = √(0.185 / (1 - h ^ 2)) := by
  have h1 : √(0.185 / (1 - h ^ 2)) ≤ 1 := sqrt_le_one.2 (by linarith [H.r_le])
  exact sin_arcsin (by linarith [sqrt_nonneg (0.185 / (1 - h ^ 2))]) h1
theorem sin_qq_sq (H : Caps h z x y) : sin (qq h) ^ 2 = 0.185 / (1 - h ^ 2) := by
  rw [H.sin_qq, sq_sqrt (by linarith [H.r_ge])]
theorem cos_two_qq (H : Caps h z x y) : cos (2 * qq h) = 1 - 2 * (0.185 / (1 - h ^ 2)) := by
  rw [cos_two_mul, ← H.sin_qq_sq]; linarith [sin_sq_add_cos_sq (qq h)]
/-- `q > .586`, with one more digit -/
theorem qq_gt (H : Caps h z x y) : 0.5868 < qq h := by
  refine lt_of_lt_of_le (by num_bound : (0.5868 : ℝ) < arcsin √0.3067) ?_
  exact monotone_arcsin (sqrt_le_sqrt H.r_ge)
theorem qq_lt (H : Caps h z x y) : qq h < π / 2 := by
  refine lt_of_le_of_lt (monotone_arcsin (sqrt_le_sqrt H.r_le)) ?_
  rw [arcsin_lt_pi_div_two]; num_bound
theorem cos_qq_pos (H : Caps h z x y) : 0 < cos (qq h) :=
  cos_pos_of_mem_Ioo ⟨by linarith [H.qq_gt, pi_pos], H.qq_lt⟩
theorem sin_qq_pos (H : Caps h z x y) : 0 < sin (qq h) :=
  sin_pos_of_pos_of_lt_pi (by linarith [H.qq_gt]) (by linarith [H.qq_lt, pi_pos])

/-- every coordinate is at most `φ = π/2 - q` in absolute value -/
theorem abs_le_phi (H : Caps h z x y) : |z| ≤ π / 2 - qq h := by
  by_contra hh; push Not at hh
  have h1 := cos_lt_cos_of_nonneg_of_le_pi (by linarith [H.qq_lt])
    (by linarith [H.comp.1, pi_pos]) hh
  rw [cos_abs, cos_pi_div_two_sub] at h1
  have h2 := H.cos_sq
  have h3 : cos z ^ 2 < sin (qq h) ^ 2 := pow_lt_pow_left₀ h1 (cos_pos_of_abs H.comp.1).le (by norm_num)
  rw [H.sin_qq_sq, lt_div_iff₀ H.p_pos] at h3
  linarith
/-- `φ < .985` -/
theorem phi_lt (H : Caps h z x y) : π / 2 - qq h < 0.985 := by linarith [H.qq_gt, pi_lt_d6]
/-- every pair has sum at least `q` -/
theorem pair_ge (H : Caps h z x y) : qq h ≤ z + x := by
  linarith [H.rot.rot.abs_le_phi, le_abs_self y, H.comp.2.2.2]
theorem pair_ge' (H : Caps h z x y) : qq h ≤ z + y := by
  linarith [H.rot.abs_le_phi, le_abs_self x, H.comp.2.2.2]

/-- a nonpositive coordinate has dot at most `.26` -/
theorem dot_of_nonpos (H : Caps h z x y) (hz : z ≤ 0) : circT h z ≤ 0.26 := by
  have h1 := circT_id (h := h) H.comp
  have h2 : sin z ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hz
    (by linarith [(abs_lt.1 H.comp.1).1, pi_pos])
  have h3 : 4 * (1 - h ^ 2) * sin z * cos x * cos y ≤ 0 := by
    have := H.p_pos; have := cos_pos_of_abs H.comp.2.1; have := cos_pos_of_abs H.comp.2.2.1
    have : 0 ≤ 4 * (1 - h ^ 2) * cos x * cos y := by positivity
    nlinarith
  linarith [H.tx, H.ty]
/-- then `h < .795` -/
theorem h_of_nonpos (H : Caps h z x y) (hz : z ≤ 0) : h < 0.795 := by
  have h1 := H.dot_of_nonpos hz
  unfold circT at h1
  have : cos z ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq z, sq_nonneg (sin z)]
  nlinarith [mul_le_mul_of_nonneg_left this H.p_pos.le, H.h63]
theorem neg_le (H : Caps h z x y) : -z ≤ π / 2 - 2 * qq h := by
  linarith [H.rot.abs_le_phi, H.rot.rot.abs_le_phi, le_abs_self x, le_abs_self y, H.comp.2.2.2]
/-- `sin s ≤ 1 - .37/p` for a negative coordinate `-s` -/
theorem sin_neg_le (H : Caps h z x y) (hz : z ≤ 0) : sin (-z) ≤ 1 - 0.37 / (1 - h ^ 2) := by
  have h1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ -z)
    (by linarith [H.qq_gt]) H.neg_le
  rw [sin_pi_div_two_sub, H.cos_two_qq] at h1
  refine h1.trans (le_of_eq (by ring))
/-- `s < .398` -/
theorem neg_lt (H : Caps h z x y) : -z < 0.398 := by linarith [H.neg_le, H.qq_gt, pi_lt_d6]

theorem S_le (H : Caps h z x y) : circS h z ≤ 0.815 := by
  have := H.tz; rw [circT_eq] at this; linarith

/-- `sin² z ≤ 1 - r < .70` -/
theorem sin_sq_le (H : Caps h z x y) : sin z ^ 2 ≤ 0.70 := by
  have h1 := H.cos_sq
  have h2 := sin_sq_add_cos_sq z
  nlinarith [H.p_le, sq_nonneg (cos z)]
end Caps

/-! ### Switches -/

theorem root_bounds {s : ℝ} (hs : 0 < s) : 0 < s ^ (1 / 3 : ℝ) ∧ (s ^ (1 / 3 : ℝ)) ^ 3 = s ∧
    0 < s ^ (1 / 4 : ℝ) ∧ (s ^ (1 / 4 : ℝ)) ^ 4 = s := by
  refine ⟨by positivity, ?_, by positivity, ?_⟩ <;>
  · rw [← rpow_natCast, ← rpow_mul hs.le]; norm_num

/-- `T > .27` on `HM` -/
theorem switch_low {a b X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 0.26) (h1 : -1 < X)
    (hX : X ≤ 0.27) : lamHM b a * (1 + X) ^ (1 / 3 : ℝ) < KHM b a := by
  obtain ⟨A0, A3, -⟩ := root_bounds (by linarith : 0 < 1 + X)
  have : (1 + X) ^ (1 / 3 : ℝ) ≤ 1.08294 := by
    by_contra hh; push Not at hh
    have := pow_lt_pow_left₀ hh (by norm_num) (n := 3) (by norm_num)
    rw [A3] at this; norm_num at this; linarith
  unfold lamHM KHM; nlinarith
/-- `T < .37` on `HM` -/
theorem switch_high {a b X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 0.26)
    (hX : 0.37 ≤ X) : KHM b a < lamHM b a * (1 + X) ^ (1 / 3 : ℝ) := by
  obtain ⟨A0, A3, -⟩ := root_bounds (by linarith : 0 < 1 + X)
  have : 1.1106 ≤ (1 + X) ^ (1 / 3 : ℝ) := by
    by_contra hh; push Not at hh
    have := pow_lt_pow_left₀ hh A0.le (n := 3) (by norm_num)
    rw [A3] at this; norm_num at this; linarith
  unfold lamHM KHM; nlinarith
/-- `HH` is active up to dot `.27` -/
theorem switchHH_low {b c t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : -1 < t) (ht : t ≤ 0.27) :
    2.66 * (1 + t) ^ (1 / 4 : ℝ) < KHH b c := by
  obtain ⟨-, -, A0, A3⟩ := root_bounds (by linarith : 0 < 1 + t)
  have : (1 + t) ^ (1 / 4 : ℝ) ≤ 1.07 := by
    by_contra hh; push Not at hh
    have := pow_lt_pow_left₀ hh (by norm_num) (n := 4) (by norm_num)
    rw [A3] at this; norm_num at this; linarith
  unfold KHH; nlinarith
/-- and bare from dot `.592` on -/
theorem switchHH_high {b c t : ℝ} (hbc : b + c ≤ 0.26) (ht : 0.592 ≤ t) :
    KHH b c ≤ 2.66 * (1 + t) ^ (1 / 4 : ℝ) := by
  obtain ⟨-, -, A0, A3⟩ := root_bounds (by linarith : 0 < 1 + t)
  have : 1.12316 ≤ (1 + t) ^ (1 / 4 : ℝ) := by
    by_contra hh; push Not at hh
    have := pow_lt_pow_left₀ hh A0.le (n := 4) (by norm_num)
    rw [A3] at this; norm_num at this; linarith
  unfold KHH; nlinarith

/-! ### Branches -/

/-- A smooth majorant of `f` touching at `x`, with derivative `s` there and curvature `κ`. -/
def Br (f : ℝ → ℝ) (x s κ : ℝ) : Prop := ∃ (m m' : ℝ → ℝ) (m'' : ℝ), m x = f x ∧
  (∀ᶠ y in 𝓝 x, f y ≤ m y) ∧ (∀ᶠ y in 𝓝 x, HasDerivAt m (m' y) y) ∧
  HasDerivAt m' m'' x ∧ m' x = s ∧ κ = -m''

/-- At a minimum along a pair the derivatives agree and the summed curvature is not positive. -/
theorem Br.pair {f g : ℝ → ℝ} {σ x s₁ s₂ a b : ℝ} (hf : Br f x s₁ a) (hg : Br g (σ - x) s₂ b)
    (loc : ∀ᶠ y in 𝓝 x, f x + g (σ - x) ≤ f y + g (σ - y)) : s₁ = s₂ ∧ a + b ≤ 0 := by
  obtain ⟨m, m', m'', e, l, d, d2, k, ka⟩ := hf
  obtain ⟨n, n', n'', e', l', d', d2', k', kb⟩ := hg
  constructor
  · have T : Tendsto (fun y => σ - y) (𝓝 x) (𝓝 (σ - x)) :=
      (continuous_const.sub continuous_id).tendsto x
    have r : HasDerivAt (fun y => σ - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub σ
    have lm : IsLocalMin (fun y => m y + n (σ - y)) x := by
      filter_upwards [l, T.eventually l', loc] with y h1 h2 h3
      show m x + n (σ - x) ≤ m y + n (σ - y)
      rw [e, e']; linarith
    have := lm.hasDerivAt_eq_zero
      (d.self_of_nhds.add (HasDerivAt.comp x d'.self_of_nhds r))
    rw [k, k'] at this; linarith
  · by_contra hh; push Not at hh
    exact CurvGe.pair ⟨m, m', m'', e, l, d, d2, ka.le⟩ ⟨n, n', n'', e', l', d', d2', kb.le⟩ hh loc

/-- the branch `λ (1+t)^m β - e t` -/
noncomputable def maj (lam m e h x : ℝ) : ℝ :=
  lam * ((2 * circS h x) ^ m * circB h x) - e * (2 * circS h x - 1)
noncomputable def dmaj (lam m e h x : ℝ) : ℝ := lam * Y1 m h x - 2 * e * ((1 - h ^ 2) * sin (2 * x))
noncomputable def cmaj (lam m e h x : ℝ) : ℝ :=
  lam * curvJ m h x + 4 * e * ((1 - h ^ 2) * cos (2 * x))

theorem hasDeriv_maj {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) (lam m e : ℝ) :
    HasDerivAt (maj lam m e h) (dmaj lam m e h x) x := by
  refine (((hasDerivAt_Y h0 h1 c m).const_mul lam).sub
    ((((hasDerivAt_circS h x).const_mul 2).sub_const 1).const_mul e)).congr_deriv ?_
  unfold dmaj; ring
theorem hasDeriv_dmaj {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) (lam m e : ℝ) :
    HasDerivAt (dmaj lam m e h) (-cmaj lam m e h x) x := by
  refine (((hasDerivAt_Y1 h0 h1 c m).const_mul lam).sub
    (((hasDerivAt_sin2 x).const_mul (1 - h ^ 2)).const_mul (2 * e))).congr_deriv ?_
  unfold cmaj; ring

theorem br_maj {f : ℝ → ℝ} {h x lam m e : ℝ} (h0 : 0 < h) (h1 : h < 1) (hx : |x| < π / 2)
    (he : f x = maj lam m e h x) (hle : ∀ᶠ y in 𝓝 x, f y ≤ maj lam m e h y) :
    Br f x (dmaj lam m e h x) (cmaj lam m e h x) :=
  ⟨maj lam m e h, dmaj lam m e h, -cmaj lam m e h x, he.symm, hle,
    (eventually_cos_pos hx).mono fun _ hy => hasDeriv_maj h0 h1 hy lam m e,
    hasDeriv_dmaj h0 h1 (cos_pos_of_abs hx) lam m e, rfl, by ring⟩

theorem circB_pos {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (hx : 0 < x) (hx' : x < π / 2) :
    0 < circB h x := lt_of_lt_of_le hx (circB_ge h0 h1 hx.le hx')

/-- the general edge term `min(K, λ(1+t)^m) β - e t` -/
noncomputable def edgeF (K lam m e h x : ℝ) : ℝ :=
  edgeTerm (fun t => min K (lam * (1 + t) ^ m)) (fun t => -(e * t)) h x

theorem edge_bare {K lam m e h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (hx : 0 < x) (hx' : x < π / 2)
    (hK : K ≤ lam * (1 + circT h x) ^ m) :
    Br (edgeF K lam m e h) x (dmaj K 0 e h x) (cmaj K 0 e h x) := by
  refine br_maj h0 h1 (abs_lt.2 ⟨by linarith, hx'⟩) ?_ ?_
  · unfold edgeF edgeTerm maj; simp only; rw [min_eq_left hK, circT_eq, rpow_zero]; ring
  · filter_upwards [lt_mem_nhds hx, gt_mem_nhds hx'] with y h2 h3
    unfold edgeF edgeTerm maj; simp only; rw [circT_eq, rpow_zero]
    have := mul_le_mul_of_nonneg_right (min_le_left K (lam * (1 + (2 * circS h y - 1)) ^ m))
      (circB_pos h0 h1 h2 h3).le
    linarith

theorem edge_active {K lam m e h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (hx : |x| < π / 2)
    (hK : 0 < x ∧ lam * (1 + circT h x) ^ m ≤ K ∨ lam * (1 + circT h x) ^ m < K) :
    Br (edgeF K lam m e h) x (dmaj lam m e h x) (cmaj lam m e h x) := by
  have e1 : ∀ y, 1 + circT h y = 2 * circS h y := fun y => by rw [circT_eq]; ring
  refine br_maj h0 h1 hx ?_ ?_
  · have hK' : lam * (1 + circT h x) ^ m ≤ K := by rcases hK with h | h; exacts [h.2, h.le]
    unfold edgeF edgeTerm maj; simp only; rw [min_eq_right hK', e1, circT_eq]; ring
  · rcases hK with ⟨h2, -⟩ | h2
    · filter_upwards [lt_mem_nhds h2, gt_mem_nhds (abs_lt.1 hx).2] with y h3 h4
      unfold edgeF edgeTerm maj; simp only
      have := mul_le_mul_of_nonneg_right (min_le_right K (lam * (1 + circT h y) ^ m))
        (circB_pos h0 h1 h3 h4).le
      rw [e1] at this ⊢; rw [circT_eq]; linarith
    · have c : ContinuousAt (fun y => lam * (1 + circT h y) ^ m) x := by
        refine continuousAt_const.mul (ContinuousAt.rpow_const
          (continuous_const.add (continuous_circT h)).continuousAt (Or.inl ?_))
        have := circT_gt h0 h1 x; linarith
      filter_upwards [c.eventually (gt_mem_nhds h2)] with y h3
      unfold edgeF edgeTerm maj; simp only
      rw [min_eq_right h3.le, e1, circT_eq]; apply le_of_eq; ring

/-! ### The minimum along a pair -/

/-- the score on the section -/
theorem score_circ {a b c h z x y : ℝ} (h0 : 0 < h) (h1 : h < 1) (H : IsComp z x y) :
    score a b c (circT h z) (circT h x) (circT h y) = base a b c
      + edgeF (KHH b c) 2.66 (1 / 4) 0.325 h z + edgeF (KHM b a) (lamHM b a) (1 / 3) (-0.589) h x
      + edgeF (KHM c a) (lamHM c a) (1 / 3) (-0.589) h y := by
  obtain ⟨-, -, e1, -, -⟩ := circleFormulas h z x y h0 h1 H
  obtain ⟨-, -, e2, -, -⟩ := circleFormulas h x y z h0 h1 H.rot
  obtain ⟨-, -, e3, -, -⟩ := circleFormulas h y z x h0 h1 H.rot.rot
  unfold score edgeF edgeTerm FHH FHM
  rw [e1, e2, e3]; ring

theorem pair_min {a b c h z x y : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (H : IsComp z x y)
    (hm : IsMin a b c (circT h z) (circT h x) (circT h y))
    (hz : circT h z < contact (1 + b) (1 + c)) (hx : circT h x < contact (1 + b) (1 + a)) :
    ∀ᶠ u in 𝓝 x, edgeF (KHM b a) (lamHM b a) (1 / 3) (-0.589) h x
        + edgeF (KHH b c) 2.66 (1 / 4) 0.325 h (z + x - x) ≤
      edgeF (KHM b a) (lamHM b a) (1 / 3) (-0.589) h u
        + edgeF (KHH b c) 2.66 (1 / 4) 0.325 h (z + x - u) := by
  have h0 : 0 < h := by linarith
  have c1 := (continuous_circT h).continuousAt (x := x) |>.eventually (gt_mem_nhds hx)
  have T : Tendsto (fun u => z + x - u) (𝓝 x) (𝓝 z) := by
    have h : Tendsto (fun u : ℝ => z + x - u) (𝓝 x) (𝓝 (z + x - x)) :=
      tendsto_const_nhds.sub tendsto_id
    have e : z + x - x = z := add_sub_cancel_right z x
    rwa [congrArg 𝓝 e] at h
  have c2 := T.eventually ((continuous_circT h).continuousAt.eventually (gt_mem_nhds hz))
  have c3 : ∀ᶠ u in 𝓝 x, |u| < π / 2 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds H.2.1)
  have c4 := T.eventually (continuous_abs.continuousAt.eventually (gt_mem_nhds H.1))
  filter_upwards [c1, c2, c3, c4] with u h2 h3 h4 h5
  have K : IsComp (z + x - u) u y := ⟨h5, h4, H.2.2.1, by linarith [H.2.2.2]⟩
  have F : Feas a b c (circT h (z + x - u)) (circT h u) (circT h y) :=
    ⟨h3.le, h2.le, hm.1.hY, (circleFormulas h _ _ _ h0 h1 K).2.1 0.63 (by norm_num) h63⟩
  have := hm.2 _ _ _ F
  rw [score_circ h0 h1 H, score_circ h0 h1 K] at this
  rw [show z + x - x = z by ring]; linarith

end KeplerHand.HexHHM
