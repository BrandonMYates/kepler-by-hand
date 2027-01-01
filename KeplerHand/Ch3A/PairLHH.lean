module

public import KeplerHand.Ch3A.Pair

/-! Pairs of edges in an `LHH` face: scalar bounds for a negative angle and its partner. -/

@[expose] public section

open Real Filter Topology
namespace KeplerHand.Supported

/-- What a term of an `LHH` face satisfies: positive curvature at a positive angle, a loss of at
most `l₁` (`s ≤ .28`), `l₂` (`.28 < s`) at a nonpositive angle `-s`, and a gain of at least `g₁`,
`g₂` at its partner. All are divided by `p = 1-h²`. The paper's table is `qual_HH`, `qual_HL`. -/
def Qual (F E : ℝ → ℝ) (l₁ l₂ g₁ g₂ : ℝ) : Prop := ∀ h x y w : ℝ, 0.63 ≤ h → h < 1 → IsComp x y w →
  circT h x ≤ 0.63 → circT h y ≤ 0.63 → circT h w ≤ 0.63 →
  (0 < x → ∃ κ, CurvGe (edgeTerm F E h) x κ ∧ 0 < κ) ∧
  (y ≤ 0 → ∃ κ, CurvGe (edgeTerm F E h) x κ ∧
    (-y ≤ 0.28 → g₁ * (1 - h ^ 2) ≤ κ) ∧ (0.28 < -y → g₂ * (1 - h ^ 2) ≤ κ)) ∧
  (x ≤ 0 → ∃ κ, CurvGe (edgeTerm F E h) x κ ∧
    (-x ≤ 0.28 → -(l₁ * (1 - h ^ 2)) ≤ κ) ∧ (0.28 < -x → -(l₂ * (1 - h ^ 2)) ≤ κ))

/-- Every allowed pair has positive net curvature once each loss is below the other gain. -/
lemma pair_of_qual {F₁ F₂ E₁ E₂ : ℝ → ℝ} {l₁ l₂ g₁ g₂ l₁' l₂' g₁' g₂' : ℝ}
    (q1 : Qual F₁ E₁ l₁ l₂ g₁ g₂) (q2 : Qual F₂ E₂ l₁' l₂' g₁' g₂')
    (n₁ : l₁ < g₁') (n₂ : l₂ < g₂') (n₃ : l₁' < g₁) (n₄ : l₂' < g₂) {c₁ c₂ c₃ : ℝ}
    (C1 : c₁ ≤ 0.63) (C2 : c₂ ≤ 0.63) (C3 : c₃ ≤ 0.63) : PairCurv 0.63 c₁ c₂ c₃ F₁ F₂ E₁ E₂ := by
  intro h x₁ x₂ x₃ h63 h1 hc t1 t2 t3
  have t1 : circT h x₁ ≤ 0.63 := by linarith
  have t2 : circT h x₂ ≤ 0.63 := by linarith
  have t3 : circT h x₃ ≤ 0.63 := by linarith
  have hc' : IsComp x₂ x₁ x₃ := ⟨hc.2.1, hc.1, hc.2.2.1, by linarith [hc.2.2.2]⟩
  obtain ⟨a1, a2, a3⟩ := q1 h x₁ x₂ x₃ h63 h1 hc t1 t2 t3
  obtain ⟨b1, b2, b3⟩ := q2 h x₂ x₁ x₃ h63 h1 hc' t2 t1 t3
  obtain ⟨p0, _⟩ := pp h63 h1
  rcases le_or_gt x₁ 0 with n1 | n1
  · obtain ⟨κ₁, u1, u2, u3⟩ := a3 n1
    obtain ⟨κ₂, v1, v2, v3⟩ := b2 n1
    refine ⟨κ₁, κ₂, u1, v1, ?_⟩
    rcases le_or_gt (-x₁) 0.28 with s | s
    · nlinarith [u2 s, v2 s, mul_lt_mul_of_pos_right n₁ p0]
    · nlinarith [u3 s, v3 s, mul_lt_mul_of_pos_right n₂ p0]
  rcases le_or_gt x₂ 0 with n2 | n2
  · obtain ⟨κ₁, u1, u2, u3⟩ := a2 n2
    obtain ⟨κ₂, v1, v2, v3⟩ := b3 n2
    refine ⟨κ₁, κ₂, u1, v1, ?_⟩
    rcases le_or_gt (-x₂) 0.28 with s | s
    · nlinarith [u2 s, v2 s, mul_lt_mul_of_pos_right n₃ p0]
    · nlinarith [u3 s, v3 s, mul_lt_mul_of_pos_right n₄ p0]
  obtain ⟨κ₁, u1, u2⟩ := a1 n1
  obtain ⟨κ₂, v1, v2⟩ := b1 n2
  exact ⟨κ₁, κ₂, u1, v1, by linarith⟩

/-- numerical facts in the presence of a nonpositive angle `-s` with partner `y` -/
lemma neg_facts {h s y w : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ s)
    (hc : IsComp (-s) y w) (ty : circT h y ≤ 0.63) (tw : circT h w ≤ 0.63) :
    h ≤ 0.795 ∧ s < 0.398 ∧ 0.586 + s < y ∧ 0.922 ≤ sin (2 * y) ∧ -0.387 ≤ cos (2 * y) ∧
      0 ≤ sin (2 * s) ∧ sin (2 * s) < 0.714 ∧ 0.70 < cos (2 * s) ∧ sin s ≤ capC h ∧
      (0.28 < s → h < 0.70) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := neg_partner h63 h1 s0 hc ty tw
  have C1 := capC_le h63 h1
  have m := capC_mul h63 h1
  obtain ⟨p0, p1⟩ := pp h63 h1
  have hs := sin2s_le n7 n1 C1
  have Csq : capC h ^ 2 ≤ 0.1495 := by nlinarith
  have s2 : 0 ≤ sin (2 * s) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [pi_gt_three])
  refine ⟨?_, n2, n3, ?_, by linarith [cap h63 h1 ty], s2, ?_, ?_, n1, ?_⟩
  · nlinarith
  · exact abs_le_of_sq_le_sq' (by linarith) n5.le |>.2
  · refine abs_lt_of_sq_lt_sq' ?_ (by norm_num) |>.2
    nlinarith
  · rw [cos_two_mul, cos_sq']
    nlinarith
  · intro H
    have : sin 0.28 < sin s := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_gt_three])
      (by linarith [pi_gt_three]) H
    have : (0.276 : ℝ) < sin 0.28 := by num_bound
    nlinarith

lemma sin_small {s : ℝ} (s0 : 0 ≤ s) (hs : s ≤ 0.28) :
    sin (2 * s) < 0.532 ∧ 0.847 < cos (2 * s) := by
  have a : sin (2 * s) ≤ sin 0.56 := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three]) (by linarith)
  have b : cos 0.56 ≤ cos (2 * s) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three]) (by linarith)
  have a' : sin 0.56 < 0.532 := by num_bound
  have b' : 0.847 < cos 0.56 := by num_bound
  constructor <;> linarith

/-- some angle is at least `π/6`, so `h < .869` -/
lemma h_lt {h x y w : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (hc : IsComp x y w)
    (tx : circT h x ≤ 0.63) (ty : circT h y ≤ 0.63) (tw : circT h w ≤ 0.63) : h < 0.869 := by
  have key : ∀ z, |z| < π / 2 → circT h z ≤ 0.63 → π / 6 ≤ z → h < 0.869 := by
    intro z hz tz z6
    have : cos z ≤ cos (π / 6) := cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [(abs_lt.1 hz).2, pi_pos]) z6
    have c0 := cos_pos_of_abs hz
    have c2 : cos z ^ 2 ≤ 3 / 4 := by
      rw [cos_pi_div_six] at this
      have := pow_le_pow_left₀ c0.le this 2
      rwa [div_pow, sq_sqrt (by norm_num), show (3:ℝ) / 2 ^ 2 = 3 / 4 by norm_num] at this
    obtain ⟨p0, _⟩ := pp h63 h1
    unfold circT at tz
    have : (1 - h ^ 2) * cos z ^ 2 ≤ (1 - h ^ 2) * (3 / 4) := by gcongr
    nlinarith
  by_contra H
  have a := fun q => H (key x hc.1 tx q)
  have b := fun q => H (key y hc.2.1 ty q)
  have c := fun q => H (key w hc.2.2.1 tw q)
  linarith [hc.2.2.2, not_le.1 a, not_le.1 b, not_le.1 c]

/-- the `HH` columns of the table, transfer `+.295` -/
lemma qual_HH {K c : ℝ} (hK : 2.92 ≤ K) : Qual (FHH K) (fun t => 0.295 * (c - t)) 0.45 1.10 0.79 1.25 := by
  intro h x y w h63 h1 hc tx ty tw
  obtain ⟨p0, p1⟩ := pp h63 h1
  have h0 : 0 < h := by linarith
  have ax := abs_lt.1 hc.1
  obtain ⟨cc, b, k, S, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := rows h63 h1
  have R0 := Rq_pos h0
  have pos : ∀ G : ℝ, 0 < x → G ≤ 2.66 * (0.965 * Rq h * sin (2 * x)) + 1.18 * cos (2 * x) →
      ∃ κ, CurvGe (edgeTerm (FHH K) (fun t => 0.295 * (c - t)) h) x κ ∧ G * (1 - h ^ 2) ≤ κ := by
    intro G x0 hG
    obtain ⟨κ, q1, q2⟩ := HH_pos (e := 0.295) (c := c) hK h63 h1 x0 ax.2 tx r5
      (by linarith) (r9 x x0.le ax.2 (sin_sq_le h63 h1 tx))
    refine ⟨κ, q1, le_trans ?_ q2⟩
    have s0 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have : 0.965 * Rq h * sin (2 * x) ≤ cc * Rq h * sin (2 * x) := by gcongr
    calc G * (1 - h ^ 2)
        ≤ (2.66 * (cc * Rq h * sin (2 * x)) + 1.18 * cos (2 * x)) * (1 - h ^ 2) := by
          gcongr; linarith
      _ = _ := by ring
  refine ⟨fun x0 => ?_, fun y0 => ?_, fun x0 => ?_⟩
  · have s0 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hr : 0.42 ≤ Rq h := Rq_ge h0 (h_lt h63 h1 hc tx ty tw).le (by norm_num) (by num_bound)
    have cx := cap h63 h1 tx
    have C1 := capC_le h63 h1
    have : 0 < 2.66 * (0.965 * Rq h * sin (2 * x)) + 1.18 * cos (2 * x) := by
      rcases le_or_gt 0 (cos (2 * x)) with n | n
      · positivity
      · have : 0.922 ≤ sin (2 * x) := by
          refine abs_le_of_sq_le_sq' ?_ s0.le |>.2
          nlinarith [sin_sq_add_cos_sq (2 * x)]
        have : 0.42 * 0.922 ≤ Rq h * sin (2 * x) := by gcongr
        linarith
    obtain ⟨κ, q1, q2⟩ := pos _ x0 le_rfl
    exact ⟨κ, q1, lt_of_lt_of_le (by positivity) q2⟩
  · obtain ⟨s, rfl⟩ : ∃ s, y = -s := ⟨-y, by ring⟩
    have hc' : IsComp (-s) x w := ⟨hc.2.1, hc.1, hc.2.2.1, by linarith [hc.2.2.2]⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := neg_facts h63 h1 (by linarith) hc' tx tw
    have x0 : 0 < x := by linarith
    obtain ⟨κ, q1, q2⟩ := pos _ x0 le_rfl
    refine ⟨κ, q1, fun hs => le_trans ?_ q2, fun hs => le_trans ?_ q2⟩
    · have hr : 0.527 ≤ Rq h := Rq_ge h0 f1 (by norm_num) (by num_bound)
      have : 0.527 * 0.922 ≤ Rq h * sin (2 * x) := by gcongr
      gcongr; linarith
    · have hr : 0.725 ≤ Rq h := Rq_ge h0 (f10 (by linarith)).le (by norm_num) (by num_bound)
      have : 0.725 * 0.922 ≤ Rq h * sin (2 * x) := by gcongr
      gcongr; linarith
  · obtain ⟨s, rfl⟩ : ∃ s, x = -s := ⟨-x, by ring⟩
    have s0 : 0 ≤ s := by linarith
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := neg_facts h63 h1 s0 hc ty tw
    obtain ⟨κ, q1, q2⟩ := HH_neg (e := 0.295) (c := c) hK h63 h1 hc.1
      (neg_dot h63 h1 hc x0 ty tw) (r10 s s0 (by linarith) f9)
    have hr := Rq_le h63
    have bR : b * Rq h ≤ 1.056 * 0.944 := by gcongr
    have gen : ∀ G : ℝ, -G ≤ -(2.66 * (1.056 * 0.944 * sin (2 * s))) + 1.18 * cos (2 * s) →
        -(G * (1 - h ^ 2)) ≤ κ := by
      intro G hG
      refine le_trans ?_ q2
      have : b * Rq h * sin (2 * s) ≤ 1.056 * 0.944 * sin (2 * s) := by gcongr
      calc -(G * (1 - h ^ 2)) = (-G) * (1 - h ^ 2) := by ring
        _ ≤ (-(2.66 * (b * Rq h * sin (2 * s))) + 1.18 * cos (2 * s)) * (1 - h ^ 2) := by
          gcongr; linarith
        _ = _ := by ring
    refine ⟨κ, q1, fun hs => gen _ ?_, fun hs => gen _ ?_⟩
    · obtain ⟨g1, g2⟩ := sin_small s0 (by linarith : s ≤ 0.28)
      linarith
    · linarith

/-! ### The `HL` edge -/

lemma third_upper {h x h' x' v : ℝ} (hh' : 0.63 ≤ h') (hle : h' ≤ h) (h1 : h < 1) (x0 : 0 ≤ x)
    (hx : x ≤ x') (x1 : x' ≤ 0.83) (x2 : 0 < x')
    (H : curvJ (1/3) h' x' ≤ v * (h' * (1 - h' ^ 2))) :
    curvJ (1/3) h x ≤ v * (h * (1 - h ^ 2)) := by
  obtain ⟨p0, _⟩ := pp (hh'.trans hle) h1
  obtain ⟨p0', _⟩ := pp hh' (lt_of_le_of_lt hle h1)
  have m1 : curvJ (1/3) h x ≤ curvJ (1/3) h x' := by
    rcases hx.eq_or_lt with e | e
    · rw [e]
    · exact (cubeCurv.2.1 h x x' (hh'.trans hle) h1 x0 e (by linarith [pi_gt_three])).le
  have m2 := cubeCurv.2.2 h' h x' hh' hle h1 x2 x1
  have d0 : 0 < h * (1 - h ^ 2) := mul_pos (by linarith) p0
  have d0' : 0 < h' * (1 - h' ^ 2) := mul_pos (by linarith) p0'
  have m3 : curvJ (1/3) h' x' / (h' * (1 - h' ^ 2)) ≤ v := (div_le_iff₀ d0').2 H
  exact m1.trans ((div_le_iff₀ d0).1 (m2.trans m3))

lemma third_lower {h x h' x' v : ℝ} (h63 : 0.63 ≤ h) (hle : h ≤ h') (h1 : h' < 1)
    (hx : x' ≤ x) (hx2 : x < π / 2) (x1 : x' ≤ 0.83) (x2 : 0 < x')
    (H : v * (h' * (1 - h' ^ 2)) ≤ curvJ (1/3) h' x') :
    v * (h * (1 - h ^ 2)) ≤ curvJ (1/3) h x := by
  have h1' : h < 1 := lt_of_le_of_lt hle h1
  obtain ⟨p0, _⟩ := pp h63 h1'
  obtain ⟨p0', _⟩ := pp (h63.trans hle) h1
  have m1 : curvJ (1/3) h x' ≤ curvJ (1/3) h x := by
    rcases hx.eq_or_lt with e | e
    · rw [e]
    · exact (cubeCurv.2.1 h x' x h63 h1' x2.le e hx2).le
  have m2 := cubeCurv.2.2 h h' x' h63 hle h1 x2 x1
  have d0 : 0 < h * (1 - h ^ 2) := mul_pos (by linarith) p0
  have d0' : 0 < h' * (1 - h' ^ 2) := mul_pos (by linarith) p0'
  have m3 : v ≤ curvJ (1/3) h' x' / (h' * (1 - h' ^ 2)) := (le_div_iff₀ d0').2 H
  exact ((le_div_iff₀ d0).1 (m3.trans m2)).trans m1

lemma third_pos {h x : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 < x) (x1 : x < π / 2) :
    0 < curvJ (1/3) h x := by
  have := cubeCurv.2.1 h 0 x h63 h1 le_rfl x0 x1
  rwa [curvJ_zero] at this

lemma curvJ0_le {h s : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ sin (2 * s)) :
    curvJ 0 h s ≤ 4 * ((1 - h ^ 2) * sin (2 * s)) := by
  have h0 : 0 < h := by linarith
  obtain ⟨p0, _⟩ := pp h63 h1
  have S1 : h ^ 2 ≤ circS h s := by unfold circS; nlinarith [sq_nonneg (sin s)]
  have S0 := circS_pos h0 h1 s
  rw [curvJ0, div_le_iff₀ (by positivity)]
  have a : h ^ 4 ≤ circS h s ^ 2 := by
    calc h ^ 4 = (h ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b : (0.25 : ℝ) ≤ h ^ 3 := by
    have : (0.63 : ℝ) ^ 3 ≤ h ^ 3 := by gcongr
    linarith
  have c : h ≤ 4 * circS h s ^ 2 := by nlinarith
  have ps : 0 ≤ (1 - h ^ 2) * sin (2 * s) := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- the `HL` columns of the table -/
lemma qual_HL {K K₀ lam c : ℝ} (hK : 2.46 ≤ K₀) (r0 : 0 ≤ K - K₀) (r1 : K - K₀ ≤ 0.0676)
    (l0 : 2.12 ≤ lam) (l1 : lam ≤ 2.312) (sw : lam * (1.26 : ℝ) ^ (1 / 3 : ℝ) < K₀) :
    Qual (Fb K K₀ lam (1 / 3)) (fun t => 0 * (c - t)) 0.49 0.94 0.53 1.44 := by
  intro h x y w h63 h1 hc tx ty tw
  obtain ⟨p0, p1⟩ := pp h63 h1
  have h0 : 0 < h := by linarith
  have ax := abs_lt.1 hc.1
  have J0 : 0 < x → 0 < curvJ 0 h x := by
    intro x0
    have s0 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact lt_of_lt_of_le (by positivity) (curvJ0_ge h63 h1 s0.le tx)
  refine ⟨fun x0 => ?_, fun y0 => ?_, fun x0 => ?_⟩
  · have j0 := J0 x0
    have j3 := third_pos h63 h1 x0 ax.2
    have a1 : 0 < lam * curvJ (1/3) h x + (K - K₀) * curvJ 0 h x := by
      have : 0 < lam * curvJ (1/3) h x := by positivity
      have : 0 ≤ (K - K₀) * curvJ 0 h x := by positivity
      linarith
    have a2 : 0 < K * curvJ 0 h x := mul_pos (by linarith) j0
    obtain ⟨κ, q1, q2⟩ := term_pos (K := K) (K₀ := K₀) (lam := lam) (m := 1/3) (e := 0) (c := c)
      h63 h1 x0 ax.2 (min_le_left _ _) (min_le_right _ _)
    exact ⟨κ, q1, by have := lt_min a1 a2; linarith⟩
  · obtain ⟨s, rfl⟩ : ∃ s, y = -s := ⟨-y, by ring⟩
    have hc' : IsComp (-s) x w := ⟨hc.2.1, hc.1, hc.2.2.1, by linarith [hc.2.2.2]⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := neg_facts h63 h1 (by linarith) hc' tx tw
    have x0 : 0 < x := by linarith
    have j0 := J0 x0
    have a3 : 0 ≤ (K - K₀) * curvJ 0 h x := by positivity
    have a2 : 1.44 * (1 - h ^ 2) ≤ K * curvJ 0 h x := by
      have := curvJ0_ge h63 h1 (by linarith : 0 ≤ sin (2 * x)) tx
      have : 0.922 * (1 - h ^ 2) ≤ (1 - h ^ 2) * sin (2 * x) := by nlinarith
      have : 0.87 * (1 - h ^ 2) ≤ curvJ 0 h x := by linarith
      nlinarith
    obtain ⟨κ, q1, q2⟩ := term_pos (K := K) (K₀ := K₀) (lam := lam) (m := 1/3) (e := 0) (c := c)
      h63 h1 x0 ax.2 (min_le_left _ _) (min_le_right _ _)
    refine ⟨κ, q1, fun hs => ?_, fun hs => ?_⟩
    · have j := third_lower (x := x) h63 f1 (by norm_num) (by linarith : 0.586 ≤ x) ax.2
        (by norm_num) (by norm_num) pt3
      have b1 : 0.252 * (1 - h ^ 2) ≤ curvJ (1/3) h x := by
        refine le_trans ?_ j
        nlinarith
      have b2 : 0.53 * (1 - h ^ 2) ≤ lam * curvJ (1/3) h x := by nlinarith
      have := le_min (b2.trans (le_add_of_nonneg_right a3)) (a2.trans' (by linarith))
      linarith
    · have j := third_lower (x := x) h63 (f10 (by linarith)).le (by norm_num)
        (by linarith : 0.83 ≤ x) ax.2 (by norm_num) (by norm_num) pt4
      have b1 : 0.6867 * (1 - h ^ 2) ≤ curvJ (1/3) h x := by
        refine le_trans ?_ j
        nlinarith
      have b2 : 1.44 * (1 - h ^ 2) ≤ lam * curvJ (1/3) h x := by nlinarith
      have := le_min (b2.trans (le_add_of_nonneg_right a3)) a2
      linarith
  · obtain ⟨s, rfl⟩ : ∃ s, x = -s := ⟨-x, by ring⟩
    have s0 : 0 ≤ s := by linarith
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := neg_facts h63 h1 s0 hc ty tw
    have nd := neg_dot h63 h1 hc x0 ty tw
    have gt := circT_gt h0 h1 (-s)
    have hsw : lam * (1 + circT h (-s)) ^ (1 / 3 : ℝ) < K₀ := by
      refine lt_of_le_of_lt ?_ sw
      gcongr
      · linarith
      · linarith
    obtain ⟨κ, q1, q2⟩ := term_neg (K := K) (K₀ := K₀) (lam := lam) (m := 1/3) (e := 0) (c := c)
      (by norm_num) h63 h1 hc.1 hsw
    rw [curvJ_neg, curvJ_neg] at q2
    have j0 := curvJ0_le h63 h1 f6
    have j0' : (K - K₀) * curvJ 0 h s ≤ 0.0676 * (4 * ((1 - h ^ 2) * sin (2 * s))) := by
      have : 0 ≤ (1 - h ^ 2) * sin (2 * s) := by positivity
      calc (K - K₀) * curvJ 0 h s ≤ (K - K₀) * (4 * ((1 - h ^ 2) * sin (2 * s))) := by gcongr
        _ ≤ _ := by gcongr
    refine ⟨κ, q1, fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨g1, g2⟩ := sin_small s0 (by linarith : s ≤ 0.28)
      have j := third_upper le_rfl h63 h1 s0 (by linarith : s ≤ 0.28) (by norm_num)
        (by norm_num) pt1
      have b1 : curvJ (1/3) h s ≤ 0.128 * (1 - h ^ 2) := by
        refine j.trans ?_; nlinarith
      have b2 : lam * curvJ (1/3) h s ≤ 2.312 * (0.128 * (1 - h ^ 2)) := by
        have : 0 ≤ 0.128 * (1 - h ^ 2) := by positivity
        calc lam * curvJ (1/3) h s ≤ lam * (0.128 * (1 - h ^ 2)) := by gcongr
          _ ≤ _ := by gcongr
      have b3 : (1 - h ^ 2) * sin (2 * s) ≤ (1 - h ^ 2) * 0.532 := by gcongr
      linarith
    · have j := third_upper le_rfl h63 h1 s0 f2.le (by norm_num) (by norm_num) pt2
      have b1 : curvJ (1/3) h s ≤ 0.2625 * (1 - h ^ 2) := by
        have := f10 (by linarith)
        refine j.trans ?_; nlinarith
      have b2 : lam * curvJ (1/3) h s ≤ 2.312 * (0.2625 * (1 - h ^ 2)) := by
        have : 0 ≤ 0.2625 * (1 - h ^ 2) := by positivity
        calc lam * curvJ (1/3) h s ≤ lam * (0.2625 * (1 - h ^ 2)) := by gcongr
          _ ≤ _ := by gcongr
      have b3 : (1 - h ^ 2) * sin (2 * s) ≤ (1 - h ^ 2) * 0.714 := by gcongr
      linarith

end KeplerHand.Supported
