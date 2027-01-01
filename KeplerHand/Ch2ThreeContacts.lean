module

public import KeplerHand.Contracts.Ch2Angles
public import KeplerHand.Ch2C.Beyond

/-! Chapter 2, section 4, "Putting the angles together": the bound (4) at three contacts,
from (7) (`AngleSum7`), (8) (`AngleOne8`) and table (6) (`SwitchBounds`).
`Aco`, `Bco`, `Cco` are the paper's `A_i`, `B_i`, `C*_ij`; `quad_bound` is the displayed bound for
`R`; `kap` is the table of diagonal coefficients. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

noncomputable def rho : ℝ := Real.sqrt 2 / 3
lemma rho_lo : 0.4714 < rho := by
  have : (1.4142:ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold rho; linarith
lemma rho_hi : rho < 0.47141 := by
  have : Real.sqrt 2 < 1.41423 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold rho; linarith

/-- `r_i = w_i - 1` -/
noncomputable def rr (l : Lab) : ℝ := wt l - 1
noncomputable def Aco (i j k : Lab) : ℝ := price i j k + rho * (2 * rr i - (rr i + rr j + rr k) - 1)
noncomputable def Bco (i j k : Lab) : ℝ := -0.08 + rho * sl i + 0.5 * rr i - 0.383 * (rr j + rr k)
noncomputable def Cco (i j : Lab) : ℝ :=
  0.62 - 0.88 * (rr i + rr j) - (0.88 * 0.26 + rho + 0.383 * 0.26) * (sl i + sl j)

/-- the displayed lower bound for `R` -/
lemma quad_bound (h7 : AngleSum7) (h8 : AngleOne8) (hS : SwitchBounds) {i j k : Lab}
    (hA : Allowed i j k) {a b c : ℝ} (h : Lifts a b c) :
    (Aco i j k * a + Bco i j k * a^2 + sl i / 2 * a^3)
      + (Aco j k i * b + Bco j k i * b^2 + sl j / 2 * b^3)
      + (Aco k i j * c + Bco k i j * c^2 + sl k / 2 * c^3)
      + Cco i j * (a * b) + Cco j k * (b * c) + Cco k i * (c * a) ≤
    R i j k a b c (ct b c) (ct c a) (ct a b) := by
  have e7 := h7 a b c h
  have e1 := h8 a b c h
  have hrot : ∀ {x y z : ℝ}, Lifts x y z → Lifts y z x := by
    rintro x y z ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h3, h4, h5, h6, h1, h2, by linarith⟩
  have e2 := h8 b c a (hrot h)
  have e3 := h8 c a b (hrot (hrot h))
  obtain ⟨ha, ha1, hb, hb1, hc, hc1, hs⟩ := h
  have G : ∀ {i j k : Lab}, Allowed i j k → (i ≠ F ∧ j ≠ F) ∨ (i = L ∧ j = F) ∨ (i = F ∧ j = L) := by
    intro i j k h; cases i <;> cases j <;> cases k <;> revert h <;> decide
  have rot : ∀ {i j k : Lab}, Allowed i j k → Allowed j k i := by
    intro i j k h; cases i <;> cases j <;> cases k <;> revert h <;> decide
  have c1 := Cedge_contact hS (G (rot hA)) hb hb1 hc hc1
  have c2 := Cedge_contact hS (G (rot (rot hA))) hc hc1 ha ha1
  have c3 := Cedge_contact hS (G hA) ha ha1 hb hb1
  have r0 : ∀ l, 0 ≤ rr l := by intro l; cases l <;> norm_num [rr, wt]
  have s0 : ∀ l, 0 ≤ sl l := by intro l; cases l <;> norm_num [sl]
  have hr : Real.sqrt 2 / 3 = rho := rfl
  rw [hr] at e7 e1 e2 e3
  -- weighted by `r_i + s_i u_i`
  have m1 := mul_le_mul_of_nonneg_left e1 (add_nonneg (r0 i) (mul_nonneg (s0 i) ha))
  have m2 := mul_le_mul_of_nonneg_left e2 (add_nonneg (r0 j) (mul_nonneg (s0 j) hb))
  have m3 := mul_le_mul_of_nonneg_left e3 (add_nonneg (r0 k) (mul_nonneg (s0 k) hc))
  -- the mixed cubic losses
  have cub : ∀ {s x y : ℝ}, 0 ≤ s → 0 ≤ x → x ≤ 0.26 → 0 ≤ y → y ≤ 0.26 →
      0 ≤ s * ((0.88 * 0.26 + 0.383 * 0.26) * (x * y) - 0.383 * (x * y^2) - 0.88 * (x^2 * y)) := by
    intro s x y hs hx hx1 hy hy1
    refine mul_nonneg hs ?_
    have p := mul_nonneg hx hy
    have := mul_nonneg p (sub_nonneg.2 hx1)
    have := mul_nonneg p (sub_nonneg.2 hy1)
    nlinarith
  have k1 := cub (s0 i) ha ha1 hb hb1
  have k2 := cub (s0 i) ha ha1 hc hc1
  have k3 := cub (s0 j) hb hb1 hc hc1
  have k4 := cub (s0 j) hb hb1 ha ha1
  have k5 := cub (s0 k) hc hc1 ha ha1
  have k6 := cub (s0 k) hc hc1 hb hb1
  unfold R term
  rw [c1, c2, c3]
  have w : ∀ l, wt l = 1 + rr l := by intro l; unfold rr; ring
  unfold Aco Bco Cco W
  rw [w i, w j, w k]
  linear_combination e7 + m1 + m2 + m3 + k1 + k2 + k3 + k4 + k5 + k6

/-- the table of lower bounds for the diagonal coefficients -/
noncomputable def kap : Lab → Lab → Lab → ℝ
  | L, L, L => 0.225
  | L, H, L => 0.081
  | L, L, H => 0.081
  | L, H, H => 0.130
  | L, F, L => 0.222
  | L, L, F => 0.222
  | H, L, L => 0.119
  | H, H, L => 0.248
  | H, L, H => 0.248
  | H, H, H => 0.032
  | F, L, L => 1.23
  | _, _, _ => 0

lemma Aco_pos {i j k : Lab} (h : Allowed i j k) : 0 < Aco i j k := by
  have h1 := rho_lo
  have h2 := rho_hi
  cases i <;> cases j <;> cases k <;> simp [Allowed] at h <;>
    norm_num [Aco, price, rr, wt] at h1 h2 ⊢ <;> linarith

/-- arithmetic and geometric means, on `L` -/
lemma amgm {A B g κ u : ℝ} (hu : 0 ≤ u) (hg : g^2 ≤ 0.23 * A) (hκ : κ ≤ B + 2 * g) :
    κ * u^2 ≤ A * u + B * u^2 + 0.23 * u^3 := by
  have h1 : 2 * g * u ≤ A + 0.23 * u^2 := by nlinarith [sq_nonneg (g - 0.23 * u)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_nonneg (sub_nonneg.2 hκ) (sq_nonneg u)]

/-- `u ≥ u²/.26` on the other corners -/
lemma lin_diag {A B s κ u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 0.26) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hκ : κ ≤ B + A / 0.26) : κ * u^2 ≤ A * u + B * u^2 + s / 2 * u^3 := by
  have h1 : A / 0.26 * u^2 ≤ A * u := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    nlinarith [mul_nonneg hA (mul_nonneg hu (sub_nonneg.2 hu1))]
  have : 0 ≤ s / 2 * u^3 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hκ) (sq_nonneg u)]

lemma diag {i j k : Lab} (h : Allowed i j k) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 0.26) :
    kap i j k * u^2 ≤ Aco i j k * u + Bco i j k * u^2 + sl i / 2 * u^3 := by
  have h1 := rho_lo
  have h2 := rho_hi
  have hA := Aco_pos h
  have ell : ∀ g : ℝ, i = L → g^2 ≤ 0.23 * Aco i j k → kap i j k ≤ Bco i j k + 2 * g →
      kap i j k * u^2 ≤ Aco i j k * u + Bco i j k * u^2 + sl i / 2 * u^3 := by
    rintro g rfl a1 a2
    have := amgm hu a1 a2
    have e : sl L / 2 = 0.23 := by norm_num [sl]
    rw [e]; exact this
  have oth : 0 ≤ sl i → kap i j k ≤ Bco i j k + Aco i j k / 0.26 →
      kap i j k * u^2 ≤ Aco i j k * u + Bco i j k * u^2 + sl i / 2 * u^3 :=
    fun a1 a2 => lin_diag hu hu1 hA.le a1 a2
  cases i <;> cases j <;> cases k <;> simp [Allowed] at h
  · refine ell 0.0444 rfl ?_ ?_ <;> norm_num [Aco, Bco, kap, price, rr, wt, sl] at h1 h2 ⊢ <;> linarith
  · refine ell 0.01637 rfl ?_ ?_ <;> norm_num [Aco, Bco, kap, price, rr, wt, sl] at h1 h2 ⊢ <;> linarith
  · refine ell 0.131 rfl ?_ ?_ <;> norm_num [Aco, Bco, kap, price, rr, wt, sl] at h1 h2 ⊢ <;> linarith
  · refine ell 0.01637 rfl ?_ ?_ <;> norm_num [Aco, Bco, kap, price, rr, wt, sl] at h1 h2 ⊢ <;> linarith
  · refine ell 0.0847 rfl ?_ ?_ <;> norm_num [Aco, Bco, kap, price, rr, wt, sl] at h1 h2 ⊢ <;> linarith
  · refine ell 0.131 rfl ?_ ?_ <;> norm_num [Aco, Bco, kap, price, rr, wt, sl] at h1 h2 ⊢ <;> linarith
  all_goals
    refine oth (by norm_num [sl]) ?_
    norm_num [Aco, Bco, kap, price, rr, wt, sl] at h1 h2 ⊢
    linarith

/-- the losses: only `LL` and `FL` have negative `C*` -/
noncomputable def loss : Lab → Lab → ℝ
  | L, L => 0.116 | F, L => 0.153 | L, F => 0.153 | _, _ => 0

lemma Cco_ge {i j k : Lab} (h : Allowed i j k) : -loss i j ≤ Cco i j := by
  have h1 := rho_lo
  have h2 := rho_hi
  cases i <;> cases j <;> cases k <;> simp [Allowed] at h <;>
    norm_num [Cco, loss, rr, wt, sl] at h1 h2 ⊢ <;> linarith

/-- each diagonal covers half the incident losses -/
lemma half_losses {i j k : Lab} (h : Allowed i j k) : (loss i j + loss k i) / 2 ≤ kap i j k := by
  cases i <;> cases j <;> cases k <;> simp [Allowed] at h <;> norm_num [loss, kap]

lemma loss_nonneg (i j : Lab) : 0 ≤ loss i j := by cases i <;> cases j <;> norm_num [loss]

/-- (4) at three contacts, from (6), (7) and (8). -/
theorem threeContacts_of (hS : SwitchBounds) (h7 : AngleSum7) (h8 : AngleOne8) :
    ThreeContacts := by
  intro i j k a b c hA hL
  refine le_trans ?_ (quad_bound h7 h8 hS hA hL)
  obtain ⟨ha, ha1, hb, hb1, hc, hc1, hs⟩ := hL
  have rot : ∀ {i j k : Lab}, Allowed i j k → Allowed j k i := by
    intro i j k h; cases i <;> cases j <;> cases k <;> revert h <;> decide
  have hA2 := rot hA
  have hA3 := rot hA2
  have d1 := diag hA ha ha1
  have d2 := diag hA2 hb hb1
  have d3 := diag hA3 hc hc1
  have c1 := mul_le_mul_of_nonneg_right (Cco_ge hA) (mul_nonneg ha hb)
  have c2 := mul_le_mul_of_nonneg_right (Cco_ge hA2) (mul_nonneg hb hc)
  have c3 := mul_le_mul_of_nonneg_right (Cco_ge hA3) (mul_nonneg hc ha)
  have l1 := mul_le_mul_of_nonneg_right (half_losses hA) (sq_nonneg a)
  have l2 := mul_le_mul_of_nonneg_right (half_losses hA2) (sq_nonneg b)
  have l3 := mul_le_mul_of_nonneg_right (half_losses hA3) (sq_nonneg c)
  have q1 := mul_nonneg (loss_nonneg i j) (sq_nonneg (a - b))
  have q2 := mul_nonneg (loss_nonneg j k) (sq_nonneg (b - c))
  have q3 := mul_nonneg (loss_nonneg k i) (sq_nonneg (c - a))
  linarith

end KeplerHand.Ch2C
