module

public import Mathlib

/-! Chapter 2, section 8: the minimum of a quadratic on a rectangle. "Check the four sides and any
interior stationary point with positive definite Hessian. A singular minimum extends to the
boundary." -/

@[expose] public section

namespace KeplerHand.Ch2C

/-- a side: its two ends, and the stationary point if it lies inside -/
lemma side_min {p0 p1 p2 l u v t : ℝ} (hl : v ≤ p0 + p1 * l + p2 * l ^ 2)
    (hu : v ≤ p0 + p1 * u + p2 * u ^ 2)
    (hs : 0 < p2 → l < -p1 / (2 * p2) → -p1 / (2 * p2) < u → v ≤ p0 - p1 ^ 2 / (4 * p2))
    (h0 : l ≤ t) (h1 : t ≤ u) : v ≤ p0 + p1 * t + p2 * t ^ 2 := by
  rcases le_or_gt p2 0 with hp | hp
  · -- concave
    rcases eq_or_lt_of_le (h0.trans h1) with e | hlu
    · have : t = l := le_antisymm (h1.trans e.symm.le) h0
      rwa [this]
    · have a1 := mul_le_mul_of_nonneg_left hl (sub_nonneg.2 h1)
      have a2 := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 h0)
      have a3 := mul_nonneg (neg_nonneg.2 hp) (mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (sub_pos.2 hlu).le)
      have : (u - l) * v ≤ (u - l) * (p0 + p1 * t + p2 * t ^ 2) := by linear_combination a1 + a2 + a3
      exact le_of_mul_le_mul_left this (sub_pos.2 hlu)
  · obtain ⟨s, hs'⟩ : ∃ s, s = -p1 / (2 * p2) := ⟨_, rfl⟩
    have e1 : p1 = -(2 * p2 * s) := by rw [hs']; field_simp
    rw [← hs'] at hs
    have e2 : p0 - p1 ^ 2 / (4 * p2) = p0 - p2 * s ^ 2 := by rw [e1]; field_simp; ring
    rw [e2] at hs
    subst e1
    rcases le_or_gt s l with h | h
    · nlinarith [mul_nonneg hp.le (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 (h.trans h0))),
        mul_nonneg hp.le (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h))]
    rcases le_or_gt u s with h' | h'
    · nlinarith [mul_nonneg hp.le (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h1.trans h'))),
        mul_nonneg hp.le (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h'))]
    · nlinarith [hs hp h h', mul_nonneg hp.le (sq_nonneg (t - s))]

/-- the quadratic in `(a, L)` -/
def qd (c0 c1 c2 d0 d1 Q a D : ℝ) : ℝ := c0 + c1 * a + c2 * a ^ 2 + D * (d0 + d1 * a) + Q * D ^ 2

/-- a minimum with vanishing derivative in both directions -/
private lemma lin_zero {r g h : ℝ} (hr : 0 < r) (H : ∀ t, |t| ≤ r → 0 ≤ t * g + t ^ 2 * h) : g = 0 ∧ 0 ≤ h := by
  have g0 : g = 0 := by
    by_contra hg
    have hg' : 0 < |g| := abs_pos.2 hg
    obtain ⟨e, he⟩ : ∃ e, e = min r (|g| / (2 * (|h| + 1))) := ⟨_, rfl⟩
    have hh : 0 < 2 * (|h| + 1) := by positivity
    have e0 : 0 < e := by rw [he]; exact lt_min hr (by positivity)
    have e1 : e ≤ r := he ▸ min_le_left _ _
    have e2 : e * (2 * (|h| + 1)) ≤ |g| := by
      rw [← le_div_iff₀ hh, he]; exact min_le_right _ _
    have hh' : h ≤ |h| := le_abs_self h
    have key : e * |h| < |g| := by nlinarith [mul_nonneg e0.le (abs_nonneg h)]
    have k2 : 0 < e * (|g| - e * |h|) := mul_pos e0 (by linarith)
    have k3 : e ^ 2 * h ≤ e ^ 2 * |h| := mul_le_mul_of_nonneg_left hh' (sq_nonneg e)
    rcases lt_or_gt_of_ne hg with hn | hp
    · have := H e (by rw [abs_of_pos e0]; exact e1)
      rw [abs_of_neg hn] at k2; nlinarith
    · have := H (-e) (by rw [abs_neg, abs_of_pos e0]; exact e1)
      rw [abs_of_pos hp] at k2; nlinarith
  subst g0
  refine ⟨rfl, ?_⟩
  have := H r (by rw [abs_of_pos hr])
  have r2 : 0 < r ^ 2 := by positivity
  by_contra hh
  nlinarith [mul_pos r2 (neg_pos.2 (not_le.1 hh))]

/-- the four sides and the interior stationary point with positive definite Hessian suffice -/
theorem rect_min {c0 c1 c2 d0 d1 Q A l u v : ℝ} (hA : 0 ≤ A) (hlu : l ≤ u)
    (s0 : ∀ D, l ≤ D → D ≤ u → v ≤ qd c0 c1 c2 d0 d1 Q 0 D)
    (sA : ∀ D, l ≤ D → D ≤ u → v ≤ qd c0 c1 c2 d0 d1 Q A D)
    (sl : ∀ a, 0 ≤ a → a ≤ A → v ≤ qd c0 c1 c2 d0 d1 Q a l)
    (su : ∀ a, 0 ≤ a → a ≤ A → v ≤ qd c0 c1 c2 d0 d1 Q a u)
    (st : ∀ a D, 0 < a → a < A → l < D → D < u → c1 + 2 * c2 * a + d1 * D = 0 →
      d0 + d1 * a + 2 * Q * D = 0 → 0 < c2 → 0 < 4 * c2 * Q - d1 ^ 2 → v ≤ qd c0 c1 c2 d0 d1 Q a D)
    {a D : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ A) (hD : l ≤ D) (hD1 : D ≤ u) : v ≤ qd c0 c1 c2 d0 d1 Q a D := by
  -- a minimum exists
  have hcont : Continuous fun p : ℝ × ℝ => qd c0 c1 c2 d0 d1 Q p.1 p.2 := by
    simp only [qd]; fun_prop
  have hK : IsCompact (Set.Icc (0:ℝ) A ×ˢ Set.Icc l u) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0:ℝ) A ×ˢ Set.Icc l u).Nonempty := ⟨(0, l), ⟨⟨le_rfl, hA⟩, ⟨le_rfl, hlu⟩⟩⟩
  obtain ⟨⟨a₀, D₀⟩, hm, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  obtain ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩ := hm
  simp only at b0 b1 b2 b3
  have mn : ∀ x y, 0 ≤ x → x ≤ A → l ≤ y → y ≤ u → qd c0 c1 c2 d0 d1 Q a₀ D₀ ≤ qd c0 c1 c2 d0 d1 Q x y :=
    fun x y h1 h2 h3 h4 => isMinOn_iff.1 hmin (x, y) (Set.mk_mem_prod ⟨h1, h2⟩ ⟨h3, h4⟩)
  refine le_trans ?_ (mn a D ha ha1 hD hD1)
  rcases eq_or_lt_of_le b0 with h | b0
  · rw [← h]; exact s0 _ b2 b3
  rcases eq_or_lt_of_le b1 with h | b1
  · rw [h]; exact sA _ b2 b3
  rcases eq_or_lt_of_le b2 with h | b2
  · rw [← h]; exact sl _ b0.le b1.le
  rcases eq_or_lt_of_le b3 with h | b3
  · rw [h]; exact su _ b0.le b1.le
  -- an interior minimum is stationary
  obtain ⟨g1, h1⟩ := lin_zero (r := min a₀ (A - a₀)) (g := c1 + 2 * c2 * a₀ + d1 * D₀) (h := c2)
    (lt_min b0 (sub_pos.2 b1)) (by
      intro t ht
      have t1 := abs_le.1 (ht.trans (min_le_left _ _)); have t2 := abs_le.1 (ht.trans (min_le_right _ _))
      have := mn (a₀ + t) D₀ (by linarith) (by linarith) b2.le b3.le
      unfold qd at this; linear_combination this)
  obtain ⟨g2, h2⟩ := lin_zero (r := min (D₀ - l) (u - D₀)) (g := d0 + d1 * a₀ + 2 * Q * D₀) (h := Q)
    (lt_min (sub_pos.2 b2) (sub_pos.2 b3)) (by
      intro t ht
      have t1 := abs_le.1 (ht.trans (min_le_left _ _)); have t2 := abs_le.1 (ht.trans (min_le_right _ _))
      have := mn a₀ (D₀ + t) b0.le b1.le (by linarith) (by linarith)
      unfold qd at this; linear_combination this)
  have ex : ∀ x y, qd c0 c1 c2 d0 d1 Q (a₀ + x) (D₀ + y)
      = qd c0 c1 c2 d0 d1 Q a₀ D₀ + (c2 * x ^ 2 + d1 * x * y + Q * y ^ 2) := by
    intro x y; unfold qd; linear_combination x * g1 + y * g2
  rcases eq_or_lt_of_le h1 with hc | hc
  · -- `c₂ = 0`: constant in the direction of `a`
    have h8 := ex (A - a₀) 0
    have e : a₀ + (A - a₀) = A := by ring
    rw [e, add_zero] at h8
    have h9 := sA D₀ b2.le b3.le
    have h10 : c2 * (A - a₀) ^ 2 = 0 := by rw [← hc]; ring
    linear_combination h9 + h8 + h10
  rcases lt_or_ge 0 (4 * c2 * Q - d1 ^ 2) with hd | hd
  · exact st _ _ b0 b1 b2 b3 g1 g2 hc hd
  -- a singular minimum extends to the boundary along `(e, 1)`
  obtain ⟨e, he⟩ : ∃ e, e = -d1 / (2 * c2) := ⟨_, rfl⟩
  have he' : d1 = -(2 * c2 * e) := by rw [he]; field_simp
  have line : ∀ t, qd c0 c1 c2 d0 d1 Q (a₀ + t * e) (D₀ + t) ≤ qd c0 c1 c2 d0 d1 Q a₀ D₀ := by
    intro t
    rw [ex]
    have : Q ≤ c2 * e ^ 2 := by
      rw [he'] at hd
      have : c2 * Q ≤ c2 * (c2 * e ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this hc
    rw [he']
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 this)]
  have t0 : 0 < u - D₀ := sub_pos.2 b3
  -- first exit
  have fin : ∀ T, 0 ≤ T → T ≤ u - D₀ → 0 ≤ a₀ + T * e → a₀ + T * e ≤ A →
      (T = u - D₀ ∨ a₀ + T * e = 0 ∨ a₀ + T * e = A) → v ≤ qd c0 c1 c2 d0 d1 Q a₀ D₀ := by
    intro T T0 T1 A0 A1 h
    refine le_trans ?_ (line T)
    rcases h with h | h | h
    · have : D₀ + T = u := by rw [h]; ring
      rw [this]; exact su _ A0 A1
    · rw [h]; exact s0 _ (by linarith) (by linarith)
    · rw [h]; exact sA _ (by linarith) (by linarith)
  rcases lt_trichotomy e 0 with h | h | h
  · rcases le_total (u - D₀) (a₀ / (-e)) with k | k
    · have := (le_div_iff₀ (neg_pos.2 h)).1 k
      exact fin _ t0.le le_rfl (by linarith) (by nlinarith) (.inl rfl)
    · have z : a₀ + a₀ / (-e) * e = 0 := by have := h.ne; field_simp; ring
      exact fin _ (div_nonneg b0.le (neg_pos.2 h).le) k z.ge (z.le.trans hA) (.inr (.inl z))
  · exact fin _ t0.le le_rfl (by rw [h]; linarith) (by rw [h]; linarith) (.inl rfl)
  · rcases le_total (u - D₀) ((A - a₀) / e) with k | k
    · have := (le_div_iff₀ h).1 k
      exact fin _ t0.le le_rfl (by nlinarith) (by linarith) (.inl rfl)
    · have z : a₀ + (A - a₀) / e * e = A := by field_simp; ring
      exact fin _ (div_nonneg (sub_pos.2 b1).le h.le) k (hA.trans z.ge) z.le (.inr (.inr z))

/-- the finite list of values: corners, stationary points of the sides, interior stationary point -/
theorem rect_values {c0 c1 c2 d0 d1 Q A l u v : ℝ} (hA : 0 ≤ A) (hlu : l ≤ u)
    (k1 : v ≤ c0 + d0 * l + Q * l ^ 2) (k2 : v ≤ c0 + d0 * u + Q * u ^ 2)
    (k3 : v ≤ (c0 + c1 * A + c2 * A ^ 2) + (d0 + d1 * A) * l + Q * l ^ 2)
    (k4 : v ≤ (c0 + c1 * A + c2 * A ^ 2) + (d0 + d1 * A) * u + Q * u ^ 2)
    (e1 : 0 < Q → l < -d0 / (2 * Q) → -d0 / (2 * Q) < u → v ≤ c0 - d0 ^ 2 / (4 * Q))
    (e2 : 0 < Q → l < -(d0 + d1 * A) / (2 * Q) → -(d0 + d1 * A) / (2 * Q) < u →
      v ≤ (c0 + c1 * A + c2 * A ^ 2) - (d0 + d1 * A) ^ 2 / (4 * Q))
    (e3 : 0 < c2 → 0 < -(c1 + d1 * l) / (2 * c2) → -(c1 + d1 * l) / (2 * c2) < A →
      v ≤ (c0 + d0 * l + Q * l ^ 2) - (c1 + d1 * l) ^ 2 / (4 * c2))
    (e4 : 0 < c2 → 0 < -(c1 + d1 * u) / (2 * c2) → -(c1 + d1 * u) / (2 * c2) < A →
      v ≤ (c0 + d0 * u + Q * u ^ 2) - (c1 + d1 * u) ^ 2 / (4 * c2))
    (st : 0 < 4 * c2 * Q - d1 ^ 2 → 0 < (d1 * d0 - 2 * Q * c1) / (4 * c2 * Q - d1 ^ 2) →
      (d1 * d0 - 2 * Q * c1) / (4 * c2 * Q - d1 ^ 2) < A →
      l < (d1 * c1 - 2 * c2 * d0) / (4 * c2 * Q - d1 ^ 2) →
      (d1 * c1 - 2 * c2 * d0) / (4 * c2 * Q - d1 ^ 2) < u →
      v ≤ qd c0 c1 c2 d0 d1 Q ((d1 * d0 - 2 * Q * c1) / (4 * c2 * Q - d1 ^ 2))
        ((d1 * c1 - 2 * c2 * d0) / (4 * c2 * Q - d1 ^ 2)))
    {a D : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ A) (hD : l ≤ D) (hD1 : D ≤ u) : v ≤ qd c0 c1 c2 d0 d1 Q a D := by
  refine rect_min hA hlu ?_ ?_ ?_ ?_ ?_ ha ha1 hD hD1
  · intro D h0 h1
    refine (side_min k1 k2 e1 h0 h1).trans (le_of_eq ?_); unfold qd; ring
  · intro D h0 h1
    refine (side_min k3 k4 e2 h0 h1).trans (le_of_eq ?_); unfold qd; ring
  · intro a h0 h1
    refine (side_min (p0 := c0 + d0 * l + Q * l ^ 2) (p1 := c1 + d1 * l) (p2 := c2) (l := 0) (u := A)
      (by simpa using k1) (by linear_combination k3) e3 h0 h1).trans (le_of_eq ?_)
    unfold qd; ring
  · intro a h0 h1
    refine (side_min (p0 := c0 + d0 * u + Q * u ^ 2) (p1 := c1 + d1 * u) (p2 := c2) (l := 0) (u := A)
      (by simpa using k2) (by linear_combination k4) e4 h0 h1).trans (le_of_eq ?_)
    unfold qd; ring
  · intro a D h0 h1 h2 h3 g1 g2 _ hd
    have ea : a = (d1 * d0 - 2 * Q * c1) / (4 * c2 * Q - d1 ^ 2) := by
      rw [eq_div_iff hd.ne']; linear_combination 2 * Q * g1 - d1 * g2
    have eD : D = (d1 * c1 - 2 * c2 * d0) / (4 * c2 * Q - d1 ^ 2) := by
      rw [eq_div_iff hd.ne']; linear_combination 2 * c2 * g2 - d1 * g1
    rw [ea] at h0 h1 ⊢; rw [eD] at h2 h3 ⊢
    exact st hd h0 h1 h2 h3

end KeplerHand.Ch2C
