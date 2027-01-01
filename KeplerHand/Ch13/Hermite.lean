module

public import KeplerHand.Ch13.Base

/-! Chapter 13, "Why cubics suffice".
* `rolle4`: four applications of Rolle's theorem.
* `herm_dbl`, `herm_mid`: the interpolating cubics with double nodes `0,1` (nonnegative fourth
  derivative) and with nodes `0,1/2,1/2,1` (nonpositive fourth derivative) are lower bounds.
* `Ker`: a product `P = ∏ ℓⱼ^{-rⱼ}` of reciprocal powers of positive affine functions, `wⱼ = ℓⱼ'/ℓⱼ`;
  `quart_nonneg` is `P⁗/P = S₁⁴+6S₁²S₂+3S₂²+8S₁S₃+6S₄ ≥ 0`, by `S₃² ≤ S₂S₄`.
* `avg_dbl`, `avg_mid`: averaging the derivatives at `s' = m x z`, `0 ≤ z ≤ 1`. -/

@[expose] public section

set_option linter.style.longLine false
open Real
namespace KeplerHand.Ax

/-- `f₀' = f₁`, ..., `f₃' = f₄` on `[0,1]` -/
structure Chain (f0 f1 f2 f3 f4 : ℝ → ℝ) : Prop where
  d0 : ∀ x, 0 ≤ x → x ≤ 1 → HasDerivAt f0 (f1 x) x
  d1 : ∀ x, 0 ≤ x → x ≤ 1 → HasDerivAt f1 (f2 x) x
  d2 : ∀ x, 0 ≤ x → x ≤ 1 → HasDerivAt f2 (f3 x) x
  d3 : ∀ x, 0 ≤ x → x ≤ 1 → HasDerivAt f3 (f4 x) x

/-- subtract a quartic -/
theorem Chain.quartic {f0 f1 f2 f3 f4 : ℝ → ℝ} (h : Chain f0 f1 f2 f3 f4) (a0 a1 a2 a3 a4 : ℝ) :
    Chain (fun x => f0 x - (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4))
      (fun x => f1 x - (a1 + 2 * a2 * x + 3 * a3 * x ^ 2 + 4 * a4 * x ^ 3))
      (fun x => f2 x - (2 * a2 + 6 * a3 * x + 12 * a4 * x ^ 2))
      (fun x => f3 x - (6 * a3 + 24 * a4 * x)) (fun x => f4 x - 24 * a4) := by
  have p1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x) 1 x := fun x => hasDerivAt_id x
  constructor <;> intro x a b
  · refine ((h.d0 x a b).sub (((((p1 x).const_mul a1).const_add a0 |>.add ((hasDerivAt_pow 2 x).const_mul a2)).add
      ((hasDerivAt_pow 3 x).const_mul a3)).add ((hasDerivAt_pow 4 x).const_mul a4))).congr_deriv ?_
    push_cast; ring
  · refine ((h.d1 x a b).sub ((((p1 x).const_mul (2 * a2)).const_add a1 |>.add ((hasDerivAt_pow 2 x).const_mul (3 * a3))).add
      ((hasDerivAt_pow 3 x).const_mul (4 * a4)))).congr_deriv ?_
    push_cast; ring
  · refine ((h.d2 x a b).sub (((p1 x).const_mul (6 * a3)).const_add (2 * a2) |>.add ((hasDerivAt_pow 2 x).const_mul (12 * a4)))).congr_deriv ?_
    push_cast; ring
  · refine ((h.d3 x a b).sub (((p1 x).const_mul (24 * a4)).const_add (6 * a3))).congr_deriv ?_
    ring

theorem mul_le1 {a b : ℝ} (h : a ≤ 1) (h0 : 0 ≤ b) (h1 : b ≤ 1) : a * b ≤ 1 := by nlinarith

/-- one application of Rolle's theorem -/
theorem rolle1 {f f' : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → x ≤ 1 → HasDerivAt f (f' x) x) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (h : f a = 0) (h' : f b = 0) :
    ∃ c, a < c ∧ c < b ∧ f' c = 0 := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_zero hab
    (fun y hy => (hf y (ha.trans hy.1) (hy.2.trans hb)).continuousAt.continuousWithinAt) (h.trans h'.symm)
    (fun y hy => hf y (ha.trans hy.1.le) (hy.2.le.trans hb))
  exact ⟨c, hc.1, hc.2, e⟩

/-- the remaining three applications, from four zeros of `f₁` -/
theorem rolle4 {f0 f1 f2 f3 f4 : ℝ → ℝ} (h : Chain f0 f1 f2 f3 f4) {p0 p1 p2 p3 : ℝ}
    (h0 : 0 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h3 : p3 ≤ 1)
    (z0 : f1 p0 = 0) (z1 : f1 p1 = 0) (z2 : f1 p2 = 0) (z3 : f1 p3 = 0) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ f4 x = 0 := by
  obtain ⟨a, a1, a2, a3⟩ := rolle1 h.d1 h0 h01 (by linarith) z0 z1
  obtain ⟨b, b1, b2, b3⟩ := rolle1 h.d1 (by linarith) h12 (by linarith) z1 z2
  obtain ⟨c, c1, c2, c3⟩ := rolle1 h.d1 (by linarith) h23 h3 z2 z3
  obtain ⟨d, d1, d2, d3⟩ := rolle1 h.d2 (by linarith) (show a < b by linarith) (by linarith) a3 b3
  obtain ⟨e, e1, e2, e3⟩ := rolle1 h.d2 (by linarith) (show b < c by linarith) (by linarith) b3 c3
  obtain ⟨g, g1, g2, g3⟩ := rolle1 h.d3 (by linarith) (show d < e by linarith) (by linarith) d3 e3
  exact ⟨g, by linarith, by linarith, g3⟩

/-- double nodes `0, 1` -/
theorem herm_dbl {f0 f1 f2 f3 f4 : ℝ → ℝ} (h : Chain f0 f1 f2 f3 f4)
    (h4 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f4 x) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    axCubic (f0 0) (f0 1) (f0 1 - f0 0 - f1 0) (f1 1 - (f0 1 - f0 0)) x ≤ f0 x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [axCubic]
  rcases hx1.eq_or_lt with rfl | hx1
  · simp [axCubic]
  set L := f0 0 with hL
  set E := f0 1 with hE
  set A := f1 0 with hA
  set B := f1 1 with hB
  have hw : 0 < x ^ 2 * (1 - x) ^ 2 := mul_pos (pow_pos hx 2) (pow_pos (by linarith) 2)
  set c := (f0 x - axCubic L E (E - L - A) (B - (E - L)) x) / (x ^ 2 * (1 - x) ^ 2) with hc
  have hc' : c * (x ^ 2 * (1 - x) ^ 2) = f0 x - axCubic L E (E - L - A) (B - (E - L)) x := by
    rw [hc]; field_simp
  have q := h.quartic L A (3 * (E - L) - 2 * A - B + c) (A + B - 2 * (E - L) - 2 * c) c
  obtain ⟨a, a1, a2, a3⟩ := rolle1 q.d0 le_rfl hx hx1.le (by simp [← hL])
    (by unfold axCubic at hc'; linear_combination (-1) * hc')
  obtain ⟨b, b1, b2, b3⟩ := rolle1 q.d0 hx.le hx1 le_rfl
    (by unfold axCubic at hc'; linear_combination (-1) * hc') (by rw [← hE]; ring)
  obtain ⟨y, y1, y2, y3⟩ := rolle4 q le_rfl a1 (show a < b by linarith) b2 le_rfl
    (by rw [← hA]; ring) a3 b3 (by rw [← hB]; ring)
  have := h4 y y1 y2
  have hc0 : 0 ≤ c := by linarith
  have := mul_nonneg hc0 hw.le
  linarith

/-- nodes `0, 1/2, 1/2, 1` -/
theorem herm_mid {f0 f1 f2 f3 f4 : ℝ → ℝ} (h : Chain f0 f1 f2 f3 f4)
    (h4 : ∀ x, 0 ≤ x → x ≤ 1 → f4 x ≤ 0) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    axCubic (f0 0) (f0 1) (4 * ((f0 0 + f0 1) / 2 - f0 (1/2)) - 2 * (f0 1 - f0 0 - f1 (1/2)))
      (4 * ((f0 0 + f0 1) / 2 - f0 (1/2)) + 2 * (f0 1 - f0 0 - f1 (1/2))) x ≤ f0 x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [axCubic]
  rcases hx1.eq_or_lt with rfl | hx1
  · simp [axCubic]
  by_cases hm : x = 1/2
  · subst hm; unfold axCubic; apply le_of_eq; ring
  set L := f0 0 with hL
  set E := f0 1 with hE
  set M := f0 (1/2) with hM
  set D := f1 (1/2) with hD
  set U := 4 * ((L + E) / 2 - M) - 2 * (E - L - D) with hU
  set V := 4 * ((L + E) / 2 - M) + 2 * (E - L - D) with hV
  have hne : (x - 1/2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hm)
  have hw : x * (x - 1) * (x - 1/2) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx (by linarith)) (lt_of_le_of_ne (sq_nonneg _) hne.symm)
  set c := (f0 x - axCubic L E U V x) / (x * (x - 1) * (x - 1/2) ^ 2) with hc
  have hc' : c * (x * (x - 1) * (x - 1/2) ^ 2) = f0 x - axCubic L E U V x := by
    rw [hc]; exact div_mul_cancel₀ _ hw.ne
  have q := h.quartic L (E - L - U - c/4) (2 * U - V + 5/4 * c) (V - U - 2 * c) c
  have z0 : f0 0 - (L + (E - L - U - c/4) * 0 + (2 * U - V + 5/4 * c) * 0 ^ 2 + (V - U - 2 * c) * 0 ^ 3 + c * 0 ^ 4) = 0 := by
    rw [← hL]; ring
  have z1 : f0 1 - (L + (E - L - U - c/4) * 1 + (2 * U - V + 5/4 * c) * 1 ^ 2 + (V - U - 2 * c) * 1 ^ 3 + c * 1 ^ 4) = 0 := by
    rw [← hE]; ring
  have zm : f0 (1/2) - (L + (E - L - U - c/4) * (1/2) + (2 * U - V + 5/4 * c) * (1/2) ^ 2 + (V - U - 2 * c) * (1/2) ^ 3 + c * (1/2) ^ 4) = 0 := by
    rw [← hM, hU, hV]; ring
  have zm' : f1 (1/2) - ((E - L - U - c/4) + 2 * (2 * U - V + 5/4 * c) * (1/2) + 3 * (V - U - 2 * c) * (1/2) ^ 2 + 4 * c * (1/2) ^ 3) = 0 := by
    rw [← hD, hU, hV]; ring
  have zx : f0 x - (L + (E - L - U - c/4) * x + (2 * U - V + 5/4 * c) * x ^ 2 + (V - U - 2 * c) * x ^ 3 + c * x ^ 4) = 0 := by
    unfold axCubic at hc'; linear_combination (-1) * hc'
  have key : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ f4 y - 24 * c = 0 := by
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · obtain ⟨a, a1, a2, a3⟩ := rolle1 q.d0 le_rfl hx hx1.le z0 zx
      obtain ⟨b, b1, b2, b3⟩ := rolle1 q.d0 hx.le hlt (by norm_num) zx zm
      obtain ⟨d, d1, d2, d3⟩ := rolle1 q.d0 (by norm_num) (show (1/2:ℝ) < 1 by norm_num) le_rfl zm z1
      exact rolle4 q a1.le (show a < b by linarith) b2 d1 d2.le a3 b3 zm' d3
    · obtain ⟨a, a1, a2, a3⟩ := rolle1 q.d0 le_rfl (show (0:ℝ) < 1/2 by norm_num) (by norm_num) z0 zm
      obtain ⟨b, b1, b2, b3⟩ := rolle1 q.d0 (by norm_num) hgt hx1.le zm zx
      obtain ⟨d, d1, d2, d3⟩ := rolle1 q.d0 hx.le hx1 le_rfl zx z1
      exact rolle4 q a1.le a2 b1 (show b < d by linarith) d2.le a3 zm' b3 d3
  obtain ⟨y, y1, y2, y3⟩ := key
  have := h4 y y1 y2
  have hc0 : c ≤ 0 := by linarith
  have := mul_nonneg_of_nonpos_of_nonpos hc0 hw.le
  linarith

/-- `S₁⁴+6S₁²S₂+3S₂²+8S₁S₃+6S₄ ≥ 0` for `Sᵢ = ∑ rⱼ wⱼⁱ`, `rⱼ ≥ 0` -/
theorem quart_nonneg (r w1 w2 w3 : ℝ) (hr : 0 ≤ r) :
    let S1 := 1/2 * w1 + 1/2 * w2 + r * w3
    let S2 := 1/2 * w1^2 + 1/2 * w2^2 + r * w3^2
    let S3 := 1/2 * w1^3 + 1/2 * w2^3 + r * w3^3
    let S4 := 1/2 * w1^4 + 1/2 * w2^4 + r * w3^4
    0 ≤ S1^4 + 6 * S1^2 * S2 + 3 * S2^2 + 8 * S1 * S3 + 6 * S4 := by
  intro S1 S2 S3 S4
  have h2 : 0 ≤ S2 := by positivity
  have h4 : 0 ≤ S4 := by positivity
  -- Cauchy's inequality
  have cs : S3^2 ≤ S2 * S4 := by
    have e : S2 * S4 - S3^2 = 1/4 * (w1 * w2 * (w1 - w2))^2 + 1/2 * r * (w1 * w3 * (w1 - w3))^2
        + 1/2 * r * (w2 * w3 * (w2 - w3))^2 := by simp only [S2, S3, S4]; ring
    have : 0 ≤ S2 * S4 - S3^2 := by rw [e]; positivity
    linarith
  -- `6S₁²S₂ + 8S₁S₃ + 6S₄ ≥ 0`
  have k : 0 ≤ 6 * S1^2 * S2 + 8 * S1 * S3 + 6 * S4 := by
    rcases h2.eq_or_lt with h | h
    · have : S3 = 0 := by rw [← h] at cs; nlinarith [sq_nonneg S3]
      have k := mul_nonneg (sq_nonneg S1) h2
      rw [this]; linarith
    · have : 0 ≤ S2 * (6 * S1^2 * S2 + 8 * S1 * S3 + 6 * S4) := by
        nlinarith [sq_nonneg (S1 * S2 + S3), sq_nonneg (S1 * S2), sq_nonneg S3]
      exact nonneg_of_mul_nonneg_right this h
  have : 0 ≤ S1^4 := by positivity
  nlinarith [sq_nonneg S2]

/-- `P = ℓ₁^{-1/2} ℓ₂^{-1/2} ℓ₃^{-r}` on `[0,m]`, through `wⱼ = ℓⱼ'/ℓⱼ` -/
structure Ker (r : ℝ) (P w1 w2 w3 : ℝ → ℝ) : Prop where
  r0 : 0 ≤ r
  pos : ∀ s, 0 ≤ s → s ≤ axm → 0 < P s
  dP : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt P (-(1/2 * w1 s + 1/2 * w2 s + r * w3 s) * P s) s
  d1 : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt w1 (-(w1 s)^2) s
  d2 : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt w2 (-(w2 s)^2) s
  d3 : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt w3 (-(w3 s)^2) s

variable {r : ℝ} {P w1 w2 w3 : ℝ → ℝ}
/-- first derivative -/
noncomputable def Kd (r : ℝ) (P w1 w2 w3 : ℝ → ℝ) (s : ℝ) : ℝ := -(1/2 * w1 s + 1/2 * w2 s + r * w3 s) * P s
noncomputable def Kq (r : ℝ) (P w1 w2 w3 : ℝ → ℝ) (s : ℝ) : ℝ :=
  let S1 := 1/2 * w1 s + 1/2 * w2 s + r * w3 s
  let S2 := 1/2 * w1 s^2 + 1/2 * w2 s^2 + r * w3 s^2
  let S3 := 1/2 * w1 s^3 + 1/2 * w2 s^3 + r * w3 s^3
  let S4 := 1/2 * w1 s^4 + 1/2 * w2 s^4 + r * w3 s^4
  (S1^4 + 6 * S1^2 * S2 + 3 * S2^2 + 8 * S1 * S3 + 6 * S4) * P s

/-- the derivatives of `x ↦ P(τx)`, by `Sᵢ' = -i Sᵢ₊₁` -/
theorem Ker.chain (h : Ker r P w1 w2 w3) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ axm) (κ : ℝ) :
    ∃ f2 f3, Chain (fun x => κ * P (τ * x)) (fun x => κ * (τ * Kd r P w1 w2 w3 (τ * x))) f2 f3
      (fun x => κ * (τ^4 * Kq r P w1 w2 w3 (τ * x))) := by
  let S (i : ℕ) (x : ℝ) : ℝ := 1/2 * w1 (τ*x)^i + 1/2 * w2 (τ*x)^i + r * w3 (τ*x)^i
  have rg : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ τ * x ∧ τ * x ≤ axm := fun x a b =>
    ⟨mul_nonneg h0 a, by nlinarith⟩
  have l : ∀ x, HasDerivAt (fun x => τ * x) τ x := fun x => by simpa using (hasDerivAt_id x).const_mul τ
  have cp : ∀ (f : ℝ → ℝ) (f' x : ℝ), HasDerivAt f f' (τ * x) → HasDerivAt (fun x => f (τ * x)) (f' * τ) x :=
    fun f f' x hf => hf.comp x (l x)
  have dS : ∀ i x, 0 ≤ x → x ≤ 1 → HasDerivAt (S (i+1)) (-(i+1) * τ * S (i+2) x) x := by
    intro i x a b
    obtain ⟨u, v⟩ := rg x a b
    refine ((((cp _ _ x (h.d1 _ u v)).pow (i+1)).const_mul (1/2)).add (((cp _ _ x (h.d2 _ u v)).pow (i+1)).const_mul (1/2)) |>.add
      (((cp _ _ x (h.d3 _ u v)).pow (i+1)).const_mul r)).congr_deriv ?_
    simp only [S]; push_cast; ring
  have dP : ∀ x, 0 ≤ x → x ≤ 1 → HasDerivAt (fun x => P (τ*x)) (-(S 1 x) * P (τ*x) * τ) x := by
    intro x a b
    obtain ⟨u, v⟩ := rg x a b
    refine (cp _ _ x (h.dP _ u v)).congr_deriv ?_
    simp only [S, pow_one]
  have s1 := fun x a b => dS 0 x a b
  have s2 := fun x a b => dS 1 x a b
  have s3 := fun x a b => dS 2 x a b
  norm_num at s1 s2 s3
  refine ⟨fun x => κ * (τ^2 * ((S 1 x^2 + S 2 x) * P (τ*x))),
    fun x => κ * (-τ^3 * ((S 1 x^3 + 3 * (S 1 x * S 2 x) + 2 * S 3 x) * P (τ*x))), ?_, ?_, ?_, ?_⟩ <;> intro x a b
  · refine ((dP x a b).const_mul κ).congr_deriv ?_
    simp only [Kd, S, pow_one]; ring
  · have : (fun x => κ * (τ * Kd r P w1 w2 w3 (τ * x))) = fun x => κ * (τ * (-(S 1 x) * P (τ*x))) := by
      funext y; simp only [Kd, S, pow_one]
    rw [this]
    refine ((((s1 x a b).neg.mul (dP x a b)).const_mul τ).const_mul κ).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  · refine (((((((s1 x a b).pow 2).add (s2 x a b)).mul (dP x a b))).const_mul (τ^2)).const_mul κ).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]; push_cast; ring
  · refine (((((((s1 x a b).pow 3).add (((s1 x a b).mul (s2 x a b)).const_mul 3)).add ((s3 x a b).const_mul 2)).mul
      (dP x a b)).const_mul (-τ^3)).const_mul κ).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Kq, S]; push_cast; ring

theorem Ker.q_nonneg (h : Ker r P w1 w2 w3) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    0 ≤ Kq r P w1 w2 w3 s := mul_nonneg (quart_nonneg r _ _ _ h.r0) (h.pos s h0 h1).le

/-- averaging, double nodes. `L = f(0)`, `E = f(1)`, `f'(0) = m φ'(0)/2`, `f'(1) = φ(m) - f(1)`. -/
theorem avg_dbl (h : Ker r P w1 w2 w3) {A : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt A (κ * P s) s) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    let L := κ * P 0
    let E := (A axm - A 0) / axm
    axm * x * axCubic L E (E - L - axm * (κ * Kd r P w1 w2 w3 0) / 2) (κ * P axm - E - (E - L)) x
      ≤ A (axm * x) - A 0 := by
  intro L E
  have hm := axm_pos
  have hd : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt P (Kd r P w1 w2 w3 s) s := h.dP
  have cp : ∀ (f : ℝ → ℝ) (f' k z : ℝ), HasDerivAt f f' (k * z) → HasDerivAt (fun z => f (k * z)) (f' * k) z :=
    fun f f' k z hf => hf.comp z (by simpa using (hasDerivAt_id z).const_mul k)
  let B : ℝ → ℝ := fun z => (A (axm * z) - A 0) / axm
  have hB : ∀ z, 0 ≤ z → z ≤ 1 → HasDerivAt B (κ * P (axm * z)) z := by
    intro z a b
    refine (((cp _ _ _ z (hA (axm * z) (by positivity) (by nlinarith))).sub_const (A 0)).div_const axm).congr_deriv ?_
    field_simp
  -- the inequality at `s' = m x z`, integrated in `z`
  have key := nonneg_of_deriv (b := 1) (x := 1)
    (f := fun z => (A (axm * x * z) - A 0) - axm * x * (axCubic (z * L) (B z) (B z - z * L - axm * (κ * Kd r P w1 w2 w3 0) / 2 * z ^ 2)
      (z * (κ * P (axm * z)) - B z - (B z - z * L)) x))
    (f' := fun z => axm * x * (κ * P (axm * z * x) - axCubic (κ * P (axm * z * 0)) (κ * P (axm * z * 1))
      (κ * P (axm * z * 1) - κ * P (axm * z * 0) - κ * (axm * z * Kd r P w1 w2 w3 (axm * z * 0)))
      (κ * (axm * z * Kd r P w1 w2 w3 (axm * z * 1)) - (κ * P (axm * z * 1) - κ * P (axm * z * 0))) x))
    (fun z a b => by
      have hxz : axm * x * z ≤ axm := by nlinarith [mul_le1 hx1 a b]
      have e1 := (cp A _ (axm * x) z (hA (axm * x * z) (by positivity) hxz)).sub_const (A 0)
      have e2 := hB z a b
      have e3 := (cp P _ axm z (hd (axm * z) (by positivity) (by nlinarith))).const_mul κ
      have e4 := (hasDerivAt_id z).mul e3
      have e5 := (hasDerivAt_id z).mul_const L
      have U := (e2.sub e5).sub ((hasDerivAt_pow 2 z).const_mul (axm * (κ * Kd r P w1 w2 w3 0) / 2))
      have V := (e4.sub e2).sub (e2.sub e5)
      have C := ((e5.const_mul (1 - x)).add (e2.const_mul x)).sub (((U.const_mul (1 - x)).add (V.const_mul x)).const_mul (x * (1 - x)))
      refine (e1.sub (C.const_mul (axm * x))).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      · unfold axCubic
        simp only [L, mul_zero, mul_one, id]
        rw [show axm * x * z = axm * z * x by ring]
        push_cast; ring
      · simp only [axCubic, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply])
    (by simp [axCubic, B])
    (fun z a b => by
      obtain ⟨f2, f3, c⟩ := h.chain (τ := axm * z) (by positivity) (by nlinarith) κ
      have := herm_dbl c (fun y y0 y1 => mul_nonneg hκ (mul_nonneg (by positivity)
        (h.q_nonneg (by positivity) (by nlinarith [mul_le1 b y0 y1])))) hx hx1
      exact mul_nonneg (by positivity) (sub_nonneg.2 this)) zero_le_one le_rfl
  simp only [mul_one, one_mul, B, one_pow] at key
  linarith

/-- averaging, nodes `0,1/2,1/2,1`. `f(1/2) = M`, `f'(1/2) = 2(φ(m/2) - M)`. -/
theorem avg_mid (h : Ker r P w1 w2 w3) {A : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt A (-κ * P s) s) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    let L := -κ * P 0
    let E := (A axm - A 0) / axm
    let M := (A (axm / 2) - A 0) / (axm / 2)
    let M' := 2 * (-κ * P (axm / 2) - M)
    axm * x * axCubic L E (4 * ((L + E) / 2 - M) - 2 * (E - L - M')) (4 * ((L + E) / 2 - M) + 2 * (E - L - M')) x
      ≤ A (axm * x) - A 0 := by
  intro L E M M'
  have hm := axm_pos
  have hd : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt P (Kd r P w1 w2 w3 s) s := h.dP
  have cp : ∀ (f : ℝ → ℝ) (f' k z : ℝ), HasDerivAt f f' (k * z) → HasDerivAt (fun z => f (k * z)) (f' * k) z :=
    fun f f' k z hf => hf.comp z (by simpa using (hasDerivAt_id z).const_mul k)
  let B : ℝ → ℝ := fun z => (A (axm * z) - A 0) / axm
  let N : ℝ → ℝ := fun z => (A (axm / 2 * z) - A 0) / (axm / 2)
  have hB : ∀ z, 0 ≤ z → z ≤ 1 → HasDerivAt B (-κ * P (axm * z)) z := by
    intro z a b
    refine (((cp _ _ _ z (hA (axm * z) (by positivity) (by nlinarith))).sub_const (A 0)).div_const axm).congr_deriv ?_
    field_simp
  have hN : ∀ z, 0 ≤ z → z ≤ 1 → HasDerivAt N (-κ * P (axm / 2 * z)) z := by
    intro z a b
    refine (((cp _ _ _ z (hA (axm / 2 * z) (by positivity) (by nlinarith))).sub_const (A 0)).div_const (axm/2)).congr_deriv ?_
    field_simp
  let N' : ℝ → ℝ := fun z => 2 * (z * (-κ * P (axm / 2 * z)) - N z)
  have key := nonneg_of_deriv (b := 1) (x := 1)
    (f := fun z => (A (axm * x * z) - A 0) - axm * x * (axCubic (z * L) (B z)
      (4 * ((z * L + B z) / 2 - N z) - 2 * (B z - z * L - N' z)) (4 * ((z * L + B z) / 2 - N z) + 2 * (B z - z * L - N' z)) x))
    (f' := fun z => axm * x * (-κ * P (axm * z * x) - axCubic (-κ * P (axm * z * 0)) (-κ * P (axm * z * 1))
      (4 * ((-κ * P (axm * z * 0) + -κ * P (axm * z * 1)) / 2 - -κ * P (axm * z * (1/2)))
        - 2 * (-κ * P (axm * z * 1) - -κ * P (axm * z * 0) - -κ * (axm * z * Kd r P w1 w2 w3 (axm * z * (1/2)))))
      (4 * ((-κ * P (axm * z * 0) + -κ * P (axm * z * 1)) / 2 - -κ * P (axm * z * (1/2)))
        + 2 * (-κ * P (axm * z * 1) - -κ * P (axm * z * 0) - -κ * (axm * z * Kd r P w1 w2 w3 (axm * z * (1/2)))))  x))
    (fun z a b => by
      have hxz : axm * x * z ≤ axm := by nlinarith [mul_le1 hx1 a b]
      have e1 := (cp A _ (axm * x) z (hA (axm * x * z) (by positivity) hxz)).sub_const (A 0)
      have e2 := hB z a b
      have e3 := (cp P _ (axm/2) z (hd (axm / 2 * z) (by positivity) (by nlinarith))).const_mul (-κ)
      have e4 := (((hasDerivAt_id z).mul e3).sub (hN z a b)).const_mul 2
      have e5 := (hasDerivAt_id z).mul_const L
      have Z := (((e5.add e2).div_const 2).sub (hN z a b)).const_mul 4
      have R := ((e2.sub e5).sub e4).const_mul 2
      have C := ((e5.const_mul (1 - x)).add (e2.const_mul x)).sub ((((Z.sub R).const_mul (1 - x)).add ((Z.add R).const_mul x)).const_mul (x * (1 - x)))
      refine (e1.sub (C.const_mul (axm * x))).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      · unfold axCubic
        simp only [L, mul_zero, mul_one, id]
        rw [show axm * x * z = axm * z * x by ring, show axm / 2 * z = axm * z * (1/2) by ring]
        ring
      · simp only [axCubic, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, N'])
    (by simp [axCubic, B, N, N'])
    (fun z a b => by
      obtain ⟨f2, f3, c⟩ := h.chain (τ := axm * z) (by positivity) (by nlinarith) (-κ)
      have := herm_mid c (fun y y0 y1 => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ) (mul_nonneg (by positivity)
        (h.q_nonneg (by positivity) (by nlinarith [mul_le1 b y0 y1])))) hx hx1
      exact mul_nonneg (by positivity) (sub_nonneg.2 this)) zero_le_one le_rfl
  simp only [mul_one, one_mul, B, N, N'] at key
  exact sub_nonneg.1 key

theorem cubic_mono {L E U V L' E' U' V' x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hL : L ≤ L') (hE : E ≤ E')
    (hU : U' ≤ U) (hV : V' ≤ V) : axCubic L E U V x ≤ axCubic L' E' U' V' x := by
  have y : 0 ≤ 1 - x := by linarith
  have a := mul_le_mul_of_nonneg_left hL y
  have b := mul_le_mul_of_nonneg_left hE h0
  have c := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hU y) (mul_le_mul_of_nonneg_left hV h0)) (mul_nonneg h0 y)
  unfold axCubic; linarith

end KeplerHand.Ax
