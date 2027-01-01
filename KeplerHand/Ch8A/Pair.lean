module

public import KeplerHand.Contracts.Hexagon
public import KeplerHand.Ch8A.CircleFacts
public import KeplerHand.Trig

/-! Chapter 8, Section 2, "Pair concavity for `HMX`": two contacts suffice (`hmxPair`).

Curvature is minus the second derivative; the paper divides it by `1-h²`, here that factor is kept.
On a circle the edge term is `min(K, λ(2S)^{1/3}) β - ε t` up to a constant.

* `lam_plain`, `lam_plain_range`: `1.44 < λ < 2.12` for `HX, MX`; `switch_low`, `hm_switch_low`,
  `hm_switch_high`: the switches (`.26 < T`, and `T < .37` for `HM`)
* `cover_core`: the curvature at a positive partner covers `2.12 |J(-s)|`
* `hm_neg`: an `HM` term has positive net curvature at a nonpositive angle
* `hm_high`: for `θ ≥ π/4` the net curvature of `HM`, divided by `1-h²`, exceeds `1`
* `plainEdge`, `hmEdge`, `EdgeOK.pair`: pair concavity -/

@[expose] public section

open Real Filter Topology
namespace KeplerHand.Hex
open Lab Supported

theorem CurvGe.mono {f : ℝ → ℝ} {x a b : ℝ} (h : CurvGe f x a) (hb : b ≤ a) : CurvGe f x b := by
  obtain ⟨m, m', m'', h1, h2, h3, h4, h5⟩ := h
  exact ⟨m, m', m'', h1, h2, h3, h4, hb.trans h5⟩

/-- `min(K, l (1+t)^{1/3})` -/
noncomputable def Fe (K l t : ℝ) : ℝ := K - max (K - l * (1 + t) ^ (1 / 3 : ℝ)) 0
noncomputable def Ee (c e t : ℝ) : ℝ := e * (c - t)

theorem Fe_le_active (K l t : ℝ) : Fe K l t ≤ l * (1 + t) ^ (1 / 3 : ℝ) := by
  unfold Fe; linarith [le_max_left (K - l * (1 + t) ^ (1 / 3 : ℝ)) 0]
theorem Fe_le_bare (K l t : ℝ) : Fe K l t ≤ K := by
  unfold Fe; linarith [le_max_right (K - l * (1 + t) ^ (1 / 3 : ℝ)) 0]
theorem Fe_active {K l t : ℝ} (h : l * (1 + t) ^ (1 / 3 : ℝ) ≤ K) :
    Fe K l t = l * (1 + t) ^ (1 / 3 : ℝ) := by
  unfold Fe; rw [max_eq_left (by linarith)]; ring
theorem Fe_bare {K l t : ℝ} (h : K ≤ l * (1 + t) ^ (1 / 3 : ℝ)) : Fe K l t = K := by
  unfold Fe; rw [max_eq_right (by linarith)]; ring
theorem continuous_pow_third (l : ℝ) : Continuous fun t : ℝ => l * (1 + t) ^ (1 / 3 : ℝ) :=
  continuous_const.mul ((continuous_const.add continuous_id).rpow_const fun _ => .inr (by norm_num))
theorem continuous_Fe (K l : ℝ) : Continuous (Fe K l) :=
  continuous_const.sub ((continuous_const.sub (continuous_pow_third l)).max continuous_const)
theorem continuous_Ee (c e : ℝ) : Continuous (Ee c e) :=
  continuous_const.mul (continuous_const.sub continuous_id)

section curv
variable {K l c e h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (hx : |x| < π / 2)
include h0 h1 hx

/-- strictly below the switch, any sign of the angle -/
theorem curv_active (H : l * (1 + circT h x) ^ (1 / 3 : ℝ) < K) :
    CurvGe (edgeTerm (Fe K l) (Ee c e) h) x
      (l * curvJ (1/3) h x + 4 * e * (1 - h ^ 2) * cos (2 * x)) := by
  have := branchCurv (Fe K l) (Ee c e) h x l 0 (1/3) e (e * c) h0 h1 hx
    (by simp only [edgeTerm, Fe_active H.le, Ee]; ring) ?_
  · simpa using this
  · have ev : ∀ᶠ y in 𝓝 x, l * (1 + circT h y) ^ (1 / 3 : ℝ) < K :=
      ((continuous_pow_third l).comp (continuous_circT h)).continuousAt.eventually_lt
        continuousAt_const H
    filter_upwards [ev] with y hy
    simp only [edgeTerm, Fe_active hy.le, Ee]
    exact le_of_eq (by ring)

theorem circB_ev (x0 : 0 < x) : ∀ᶠ y in 𝓝 x, 0 ≤ circB h y := by
  filter_upwards [eventually_gt_nhds x0, eventually_lt_nhds (abs_lt.1 hx).2] with y y0 y1
  exact y0.le.trans (circB_ge h0 h1 y0.le y1)

theorem curv_active' (x0 : 0 < x) (H : l * (1 + circT h x) ^ (1 / 3 : ℝ) ≤ K) :
    CurvGe (edgeTerm (Fe K l) (Ee c e) h) x
      (l * curvJ (1/3) h x + 4 * e * (1 - h ^ 2) * cos (2 * x)) := by
  have := branchCurv (Fe K l) (Ee c e) h x l 0 (1/3) e (e * c) h0 h1 hx
    (by simp only [edgeTerm, Fe_active H, Ee]; ring) ?_
  · simpa using this
  · filter_upwards [circB_ev h0 h1 hx x0] with y hy
    have := mul_le_mul_of_nonneg_right (Fe_le_active K l (circT h y)) hy
    simp only [edgeTerm, Ee]; linarith

theorem curv_bare (x0 : 0 < x) (H : K ≤ l * (1 + circT h x) ^ (1 / 3 : ℝ)) :
    CurvGe (edgeTerm (Fe K l) (Ee c e) h) x
      (K * curvJ 0 h x + 4 * e * (1 - h ^ 2) * cos (2 * x)) := by
  have := branchCurv (Fe K l) (Ee c e) h x 0 K 0 e (e * c) h0 h1 hx
    (by simp only [edgeTerm, Fe_bare H, Ee]; ring) ?_
  · simpa using this
  · filter_upwards [circB_ev h0 h1 hx x0] with y hy
    have := mul_le_mul_of_nonneg_right (Fe_le_bare K l (circT h y)) hy
    simp only [edgeTerm, Ee]; linarith
end curv

/-- the two branches at a positive angle -/
theorem curv_pos {K l c e h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (hx : |x| < π / 2) (x0 : 0 < x) :
    CurvGe (edgeTerm (Fe K l) (Ee c e) h) x
      (l * curvJ (1/3) h x + 4 * e * (1 - h ^ 2) * cos (2 * x)) ∨
    CurvGe (edgeTerm (Fe K l) (Ee c e) h) x
      (K * curvJ 0 h x + 4 * e * (1 - h ^ 2) * cos (2 * x)) :=
  (le_total _ _).imp (curv_active' h0 h1 hx x0) (curv_bare h0 h1 hx x0)

/-- `h sin(2z)/S²` with `sin 2z > .922`, `S ≤ .815`; `1.388 < .922/.815²`. -/
theorem J0_ge {h z : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (l : 0.5867 ≤ z) (u : z ≤ 0.984)
    (ht : circT h z ≤ 0.63) : 1.388 * (h * (1 - h ^ 2)) ≤ curvJ 0 h z := by
  have h0 : 0 < h := by linarith
  have S := circS_pos h0 h1 z
  have S' := circS_le ht
  have s := sin_two_gt l u
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  rw [curvJ_zero_exp h1 h0]
  have : 1.388 * h ≤ h * sin (2 * z) / circS h z ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : circS h z ^ 2 ≤ 0.815 ^ 2 := by gcongr
    have := mul_le_mul_of_nonneg_left this h0.le
    have := mul_lt_mul_of_pos_left s h0
    nlinarith
  calc _ = 1.388 * h * (1 - h ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem J0_pos {h z : ℝ} (h0 : 0 < h) (h1 : h < 1) (z0 : 0 < z) (z1 : z < π / 2) :
    0 < curvJ 0 h z := by
  have S := circS_pos h0 h1 z
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have : 0 < sin (2 * z) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [curvJ_zero_exp h1 h0]; positivity
theorem J_pos {h z : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (z0 : 0 < z) (z1 : z < π / 2) :
    0 < curvJ (1/3) h z := by
  have := curvJ_third_strictMono hh h1 ⟨le_rfl, by linarith⟩ ⟨z0.le, z1⟩ z0
  rwa [curvJ_zero] at this

/-- The table: the curvature at the partner `z ≥ .586 + s` covers `2.12 |J(-s)|`, on both
branches, once `λ ≥ 1.44`, `K ≥ 1.57`. -/
theorem cover_core {K l h s z : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hl : 1.44 ≤ l) (hK : 1.57 ≤ K)
    (s0 : 0 ≤ s) (s1 : s < 0.3973) (h2 : h < 0.795) (h3 : 0.28 ≤ s → h < 0.70)
    (zl : 0.5867 + s < z) (zu : z < 0.984) (ht : circT h z ≤ 0.63) :
    2.12 * curvJ (1/3) h s < l * curvJ (1/3) h z ∧ 2.12 * curvJ (1/3) h s < K * curvJ 0 h z := by
  have p0 : 0 < h * (1 - h ^ 2) := mul_pos (by linarith) (by nlinarith)
  have a := J_small' hh h1 s0 (by linarith)
  have b := J0_ge hh h1 (by linarith) zu.le ht
  constructor
  · rcases le_total s 0.28 with g | g
    · have a := J_small hh h1 s0 g
      have b := J_large hh h1 h2.le (by linarith : 0.586 ≤ z) (by linarith)
      nlinarith
    · have b := J_large' hh h1 (h3 g).le (by linarith : 0.866 ≤ z) (by linarith)
      nlinarith
  · nlinarith

/-- What pair concavity needs to know about one edge term. -/
structure EdgeOK (F E : ℝ → ℝ) : Prop where
  /-- at a nonpositive angle `-s` -/
  neg : ∀ h x, 0.63 ≤ h → h < 1 → |x| < π / 2 → x ≤ 0 → circT h x ≤ 0.26 → -x < 0.3973 →
    h < 0.795 → ∃ κ, CurvGe (edgeTerm F E h) x κ ∧ -(2.12 * curvJ (1/3) h (-x)) ≤ κ
  /-- at a positive angle -/
  pos : ∀ h x, 0.63 ≤ h → h < 1 → 0 < x → x < 0.984 → circT h x ≤ 0.63 →
    ∃ κ, CurvGe (edgeTerm F E h) x κ ∧ 0 < κ
  /-- at the partner of a nonpositive angle `-s` -/
  cover : ∀ h s z, 0.63 ≤ h → h < 1 → 0 ≤ s → s < 0.3973 → h < 0.795 → (0.28 ≤ s → h < 0.70) →
    0.5867 + s < z → z < 0.984 → circT h z ≤ 0.63 →
    ∃ κ, CurvGe (edgeTerm F E h) z κ ∧ 2.12 * curvJ (1/3) h s < κ

theorem isComp_swap {x₁ x₂ x₃ : ℝ} (H : IsComp x₁ x₂ x₃) : IsComp x₂ x₁ x₃ :=
  ⟨H.2.1, H.1, H.2.2.1, by linarith [H.2.2.2]⟩

theorem EdgeOK.pair {F₁ E₁ F₂ E₂ : ℝ → ℝ} (e₁ : EdgeOK F₁ E₁) (e₂ : EdgeOK F₂ E₂)
    {c₁ c₂ c₃ : ℝ} (k₁ : c₁ ≤ 0.63) (k₂ : c₂ ≤ 0.63) (k₃ : c₃ ≤ 0.63) :
    PairCurv 0.63 c₁ c₂ c₃ F₁ F₂ E₁ E₂ := by
  intro h x₁ x₂ x₃ hh h1 H t₁ t₂ t₃
  have t₁ := t₁.le.trans k₁
  have t₂ := t₂.le.trans k₂
  have t₃ := t₃.trans k₃
  have a₁ := (abs_lt.1 (circ_abs_lt hh h1 H.1 t₁)).2
  have a₂ := (abs_lt.1 (circ_abs_lt hh h1 H.2.1 t₂)).2
  have s := circ_pair hh h1 H t₃
  rcases le_or_gt x₁ 0 with n₁ | n₁
  · obtain ⟨b1, b2, b3, -, -⟩ := circ_neg hh h1 H t₂ t₃ n₁
    obtain ⟨κ₁, c1, c2⟩ := e₁.neg h x₁ hh h1 H.1 n₁ b1 b2 b3
    obtain ⟨κ₂, d1, d2⟩ := e₂.cover h (-x₁) x₂ hh h1 (by linarith) b2 b3
      (circ_neg_h hh h1 H t₂ t₃ n₁) (by linarith) a₂ t₂
    exact ⟨κ₁, κ₂, c1, d1, by linarith⟩
  rcases le_or_gt x₂ 0 with n₂ | n₂
  · obtain ⟨b1, b2, b3, -, -⟩ := circ_neg hh h1 (isComp_swap H) t₁ t₃ n₂
    obtain ⟨κ₂, c1, c2⟩ := e₂.neg h x₂ hh h1 H.2.1 n₂ b1 b2 b3
    obtain ⟨κ₁, d1, d2⟩ := e₁.cover h (-x₂) x₁ hh h1 (by linarith) b2 b3
      (circ_neg_h hh h1 (isComp_swap H) t₁ t₃ n₂) (by linarith) a₁ t₁
    exact ⟨κ₁, κ₂, d1, c1, by linarith⟩
  obtain ⟨κ₁, c1, c2⟩ := e₁.pos h x₁ hh h1 n₁ a₁ t₁
  obtain ⟨κ₂, d1, d2⟩ := e₂.pos h x₂ hh h1 n₂ a₂ t₂
  exact ⟨κ₁, κ₂, c1, d1, by linarith⟩

/-! ### `HX`, `MX` -/

theorem lam_plain_range {K : ℝ} (h1 : 1.57 ≤ K) (h2 : K ≤ 2.297) :
    1.44 < K / 1.28 ^ (1 / 3 : ℝ) ∧ K / 1.28 ^ (1 / 3 : ℝ) < 2.12 := by
  have c0 : (0:ℝ) < 1.28 ^ (1 / 3 : ℝ) := by positivity
  have c1 : 1.44 * (1.28:ℝ) ^ (1 / 3 : ℝ) < 1.57 := by num_bound
  have c2 : 2.297 < 2.12 * (1.28:ℝ) ^ (1 / 3 : ℝ) := by num_bound
  exact ⟨(lt_div_iff₀ c0).2 (c1.trans_le h1), (div_lt_iff₀ c0).2 (h2.trans_lt c2)⟩
theorem switch_low {K : ℝ} (h1 : 0 < K) :
    K / 1.28 ^ (1 / 3 : ℝ) * 1.26 ^ (1 / 3 : ℝ) < K := by
  have a : (0 : ℝ) < 1.28 ^ (1 / 3 : ℝ) := by positivity
  have b : (1.26 : ℝ) ^ (1 / 3 : ℝ) < 1.28 ^ (1 / 3 : ℝ) :=
    rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [div_mul_eq_mul_div, div_lt_iff₀ a]
  gcongr
theorem below_of {K l t : ℝ} (hl : 0 ≤ l) (t0 : -1 < t) (ht : t ≤ 0.26)
    (H : l * 1.26 ^ (1 / 3 : ℝ) < K) : l * (1 + t) ^ (1 / 3 : ℝ) < K := by
  refine lt_of_le_of_lt ?_ H
  have : (1 + t) ^ (1 / 3 : ℝ) ≤ 1.26 ^ (1 / 3 : ℝ) :=
    rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  gcongr

theorem plainEdge {K l c : ℝ} (hK : 1.57 ≤ K) (hl : 1.44 ≤ l) (hl' : l ≤ 2.12)
    (H : l * 1.26 ^ (1 / 3 : ℝ) < K) : EdgeOK (Fe K l) (Ee c 0) where
  neg h x hh h1 hx x0 t s1 _ := by
    have h0 : 0 < h := by linarith
    refine ⟨_, curv_active h0 h1 hx (below_of (by linarith) (circT_gt h0 h1 x) t H), ?_⟩
    have J := curvJ_third_nonneg hh h1 (neg_nonneg.2 x0) (by linarith [pi_gt_three])
    have := curvJ_neg (1/3) h x
    nlinarith
  pos h x hh h1 x0 x1 t := by
    have h0 : 0 < h := by linarith
    have hx : |x| < π / 2 := abs_lt.2 ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
    have x2 : x < π / 2 := (abs_lt.1 hx).2
    have J := J_pos hh h1 x0 x2
    have J' := J0_pos h0 h1 x0 x2
    rcases curv_pos (K := K) (l := l) (c := c) (e := 0) h0 h1 hx x0 with g | g
    · exact ⟨_, g, by simp only [mul_zero, zero_mul, add_zero]; positivity⟩
    · exact ⟨_, g, by simp only [mul_zero, zero_mul, add_zero]; positivity⟩
  cover h s z hh h1 s0 s1 h2 h3 zl zu t := by
    have h0 : 0 < h := by linarith
    have hx : |z| < π / 2 := abs_lt.2 ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
    obtain ⟨a, b⟩ := cover_core hh h1 hl hK s0 s1 h2 h3 zl zu t
    rcases curv_pos (K := K) (l := l) (c := c) (e := 0) h0 h1 hx (by linarith) with g | g
    · exact ⟨_, g, by simpa using a⟩
    · exact ⟨_, g, by simpa using b⟩

/-! ### `HM`, with `ε = .589`; `b` is the lift at `H` and `c` that at `M` -/

theorem hm_switch_low {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b + c ≤ 0.26) :
    (2.25 + 0.25 * b + 0.45 * c) * 1.26 ^ (1 / 3 : ℝ) < 2.44 + 0.26 * b + 0.72 * c := by
  have : (1.26 : ℝ) ^ (1 / 3 : ℝ) < 1.0801 := by num_bound
  nlinarith
theorem hm_switch_high {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b + c ≤ 0.26) :
    2.44 + 0.26 * b + 0.72 * c < (2.25 + 0.25 * b + 0.45 * c) * 1.37 ^ (1 / 3 : ℝ) := by
  have : 1.1106 < (1.37 : ℝ) ^ (1 / 3 : ℝ) := by num_bound
  nlinarith

/-- At `θ ≥ π/4` the dot is at least `h² > .37`. -/
theorem circT_ge_sq {h z : ℝ} (h0 : 0 < h) (h1 : h < 1) (l : π / 4 ≤ z) (u : z ≤ π / 2) :
    h ^ 2 ≤ circT h z := by
  have b : cos (2 * z) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos])
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  unfold circT
  rw [cos_two_mul] at b
  nlinarith

/-- For `θ ≥ π/4` the net curvature is more than `1-h²`. -/
theorem hm_high {K h z : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hK : 2.44 ≤ K) (l : π / 4 ≤ z)
    (u : z < 0.984) (t : circT h z ≤ 0.63) :
    1 - h ^ 2 < K * curvJ 0 h z + 4 * 0.589 * (1 - h ^ 2) * cos (2 * z) := by
  have pi1 := pi_gt_d4
  have a := J0_ge hh h1 (by linarith) u.le t
  have b := cos_two_gt (by linarith) u.le
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have c : 1.388 * 0.63 * (1 - h ^ 2) ≤ curvJ 0 h z := by nlinarith
  have d : 2.44 * (1.388 * 0.63 * (1 - h ^ 2)) ≤ K * curvJ 0 h z := by gcongr
  nlinarith [mul_lt_mul_of_pos_left b p0]

/-- Positive net curvature at `-s`: `4(.589)(.70) > 2.367(.795)(.375)`. -/
theorem hm_neg {l h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hl' : l ≤ 2.367)
    (x0 : x ≤ 0) (s1 : -x < 0.3973) (h2 : h < 0.795) :
    0 < l * curvJ (1/3) h x + 4 * 0.589 * (1 - h ^ 2) * cos (2 * x) := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have a := J_small' hh h1 (neg_nonneg.2 x0) (by linarith)
  have b := cos_two_neg (neg_nonneg.2 x0) s1.le
  rw [show 2 * -x = -(2 * x) by ring, cos_neg] at b
  rw [curvJ_neg] at a
  have J := curvJ_third_nonneg hh h1 (neg_nonneg.2 x0) (by linarith [pi_gt_three])
  rw [curvJ_neg] at J
  have c : l * -curvJ (1/3) h x ≤ 2.367 * (0.375 * (h * (1 - h ^ 2))) :=
    mul_le_mul hl' a J (by norm_num)
  have d : h * (1 - h ^ 2) ≤ 0.795 * (1 - h ^ 2) := by gcongr
  nlinarith [mul_lt_mul_of_pos_left b p0]

theorem hmEdge {K l c : ℝ} (hK : 2.44 ≤ K) (hl : 2.25 ≤ l) (hl' : l ≤ 2.367)
    (H : l * 1.26 ^ (1 / 3 : ℝ) < K) (H' : K < l * 1.37 ^ (1 / 3 : ℝ)) :
    EdgeOK (Fe K l) (Ee c 0.589) := by
  -- at `θ ≥ π/4` the edge is bare
  have high : ∀ h z, 0.63 ≤ h → h < 1 → π / 4 ≤ z → z < 0.984 → circT h z ≤ 0.63 →
      ∃ κ, CurvGe (edgeTerm (Fe K l) (Ee c 0.589) h) z κ ∧ 1 - h ^ 2 < κ := by
    intro h z hh h1 zl zu t
    have h0 : 0 < h := by linarith
    have hx : |z| < π / 2 := abs_lt.2 ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
    have T := circT_ge_sq h0 h1 zl (by linarith [pi_gt_three])
    have T' : 0.37 ≤ circT h z := by nlinarith
    have r : (1.37 : ℝ) ^ (1 / 3 : ℝ) ≤ (1 + circT h z) ^ (1 / 3 : ℝ) :=
      rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ l)
    exact ⟨_, curv_bare h0 h1 hx (by linarith [pi_pos]) (by linarith), hm_high hh h1 hK zl zu t⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h x hh h1 hx x0 t s1 h2
    have h0 : 0 < h := by linarith
    refine ⟨_, curv_active h0 h1 hx (below_of (by linarith) (circT_gt h0 h1 x) t H), ?_⟩
    have J := curvJ_third_nonneg hh h1 (neg_nonneg.2 x0) (by linarith [pi_gt_three])
    have := hm_neg hh h1 hl' x0 s1 h2
    linarith
  · intro h x hh h1 x0 x1 t
    have h0 : 0 < h := by linarith
    have p0 : 0 < 1 - h ^ 2 := by nlinarith
    rcases le_total (π / 4) x with g | g
    · obtain ⟨κ, a, b⟩ := high h x hh h1 g x1 t
      exact ⟨κ, a, by linarith⟩
    · have hx : |x| < π / 2 := abs_lt.2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      have x2 : x < π / 2 := (abs_lt.1 hx).2
      have J := J_pos hh h1 x0 x2
      have J' := J0_pos h0 h1 x0 x2
      have cs : 0 ≤ cos (2 * x) :=
        cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith)
      have l0 : 0 < l := by linarith
      have K0 : 0 < K := by linarith
      rcases curv_pos (K := K) (l := l) (c := c) (e := 0.589) h0 h1 hx x0 with g | g
      · exact ⟨_, g, by positivity⟩
      · exact ⟨_, g, by positivity⟩
  · intro h s z hh h1 s0 s1 h2 h3 zl zu t
    have h0 : 0 < h := by linarith
    have p0 : 0 < 1 - h ^ 2 := by nlinarith
    rcases le_total (π / 4) z with g | g
    · obtain ⟨κ, a, b⟩ := high h z hh h1 g zu t
      have J := J_small' hh h1 s0 (by linarith)
      have d : h * (1 - h ^ 2) ≤ 0.795 * (1 - h ^ 2) := by gcongr
      exact ⟨κ, a, by linarith⟩
    · have hx : |z| < π / 2 := abs_lt.2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      have cs : 0 ≤ cos (2 * z) :=
        cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith)
      have cs' : 0 ≤ 4 * 0.589 * (1 - h ^ 2) * cos (2 * z) := by positivity
      obtain ⟨a, b⟩ := cover_core hh h1 (by linarith : 1.44 ≤ l) (by linarith : 1.57 ≤ K)
        s0 s1 h2 h3 zl zu t
      rcases curv_pos (K := K) (l := l) (c := c) (e := 0.589) h0 h1 hx (by linarith) with g | g
      · exact ⟨_, g, by linarith⟩
      · exact ⟨_, g, by linarith⟩

/-! ### The row `HMX` -/

/-- The score on dots with separated edge terms. -/
theorem score_XHM (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) :
    score X H M u₁ u₂ u₃ t₁ t₂ t₃ =
      (0.94 * u₁ + 0.89 * u₂ + 0.965 * u₃ - (W X u₁ + W H u₂ + W M u₃) * Astar)
      + (Fe (W H u₂ + W M u₃) (2.25 + 0.25 * u₂ + 0.45 * u₃) t₁ * sgnAng t₁ t₂ t₃
          + Ee (contact (1 + u₂) (1 + u₃)) 0.589 t₁)
      + (Fe (W M u₃ + W X u₁) ((W M u₃ + W X u₁) / 1.28 ^ (1 / 3 : ℝ)) t₂ * sgnAng t₂ t₃ t₁
          + Ee (contact (1 + u₃) (1 + u₁)) 0 t₂)
      + (Fe (W X u₁ + W H u₂) ((W X u₁ + W H u₂) / 1.28 ^ (1 / 3 : ℝ)) t₃ * sgnAng t₃ t₁ t₂
          + Ee (contact (1 + u₁) (1 + u₂)) 0 t₃) := by
  have := sum_weights (W X u₁) (W H u₂) (W M u₃) t₁ t₂ t₃
  simp only [score, term, pr, eps, C, lam, ex, Fe, Ee]
  linear_combination this

/-- **Pair concavity for `HMX`**: two contacts suffice. -/
theorem hmxPair : HMXPair := by
  intro H2 u₁ u₂ u₃ t₁ t₂ t₃ A
  obtain ⟨a1, a2, a3, as⟩ := A.toLifts
  have r2 : (1.28 : ℝ) ^ (1 / 3 : ℝ) > 0 := by positivity
  have B1 := contactSmall u₂ u₃ a2 a3 (by linarith)
  have B2 := contactSmall u₃ u₁ a3 a1 (by linarith)
  have B3 := contactSmall u₁ u₂ a1 a2 (by linarith)
  have D1 := (contactBounds u₂ u₃ a2 (by linarith) a3 (by linarith)).2.2.2.2.1
  have D2 := (contactBounds u₃ u₁ a3 (by linarith) a1 (by linarith)).2.2.2.2.1
  have D3 := (contactBounds u₁ u₂ a1 (by linarith) a2 (by linarith)).2.2.2.2.1
  have k1 := B1.2
  have k2 := B2.2
  have k3 := B3.2
  have eMX : 1.57 ≤ W M u₃ + W X u₁ ∧ W M u₃ + W X u₁ ≤ 2.297 := by
    simp only [W, wt, sl]; constructor <;> linarith
  have eXH : 1.57 ≤ W X u₁ + W H u₂ ∧ W X u₁ + W H u₂ ≤ 2.297 := by
    simp only [W, wt, sl]; constructor <;> linarith
  have eHM : W H u₂ + W M u₃ = 2.44 + 0.26 * u₂ + 0.72 * u₃ := by
    simp only [W, wt, sl]; ring
  have e1 : EdgeOK (Fe (W H u₂ + W M u₃) (2.25 + 0.25 * u₂ + 0.45 * u₃))
      (Ee (contact (1 + u₂) (1 + u₃)) 0.589) := by
    rw [eHM]
    exact hmEdge (by linarith) (by linarith) (by linarith)
      (hm_switch_low a2 a3 (by linarith)) (hm_switch_high a2 a3 (by linarith))
  have e2 : EdgeOK (Fe (W M u₃ + W X u₁) ((W M u₃ + W X u₁) / 1.28 ^ (1 / 3 : ℝ)))
      (Ee (contact (1 + u₃) (1 + u₁)) 0) :=
    plainEdge eMX.1 (lam_plain_range eMX.1 eMX.2).1.le (lam_plain_range eMX.1 eMX.2).2.le
      (switch_low (by linarith [eMX.1]))
  have e3 : EdgeOK (Fe (W X u₁ + W H u₂) ((W X u₁ + W H u₂) / 1.28 ^ (1 / 3 : ℝ)))
      (Ee (contact (1 + u₁) (1 + u₂)) 0) :=
    plainEdge eXH.1 (lam_plain_range eXH.1 eXH.2).1.le (lam_plain_range eXH.1 eXH.2).2.le
      (switch_low (by linarith [eXH.1]))
  rw [score_XHM]
  refine twoContactsSuffice 0.63 _ (contact (1 + u₂) (1 + u₃)) (contact (1 + u₃) (1 + u₁))
    (contact (1 + u₁) (1 + u₂)) _ _ _ _ _ _ (by norm_num) (by norm_num)
    (continuous_Fe _ _) (continuous_Fe _ _) (continuous_Fe _ _)
    (continuous_Ee _ _) (continuous_Ee _ _) (continuous_Ee _ _)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (e1.pair e2 k1 k2 k3) (e2.pair e3 k2 k3 k1) (e3.pair e1 k3 k1 k2)
    ?_ t₁ t₂ t₃ A.le₁ A.le₂ A.le₃ A.height
  intro s₁ s₂ s₃ l1 l2 l3 hH hc
  rw [← score_XHM]
  obtain ⟨m1, m2, m3⟩ := neg_one_lt_of_height (by linarith) (by linarith) (by linarith) hH
  refine H2 u₁ u₂ u₃ s₁ s₂ s₃ ⟨A.toLifts, m1, m2, m3, l1, l2, l3, hH⟩ ?_
  tauto

end KeplerHand.Hex
