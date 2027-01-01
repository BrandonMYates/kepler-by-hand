module

public import KeplerHand.Ch13.Axis
public import KeplerHand.Ch13.Start

/-! Chapter 14 (`LiftTable`): chord errors in the lift, `ChordErr P C` meaning `𝓙(P) ≤ C`.
* `chord_const`: the first integral formula, with a constant bound on `P''`.
* `chord_mul`: the second integral formula, for `u P(u)`, with a bound on `P'`.
* `chord_mono`: for increasing `P''` the bound `P(0) - P(h) + h P'(h)`.
* Brackets `⟨·⟩`, the average over `sz`, are written as integration in `s` (`chord_int`).
* `f₁`: both `u`-derivatives are convex in `s`, so only `s = 0, m` are evaluated (`lift_f1_ends`).
* `f₃`: `f₃''` is minus one quarter the secant slope of `μ D^{-3/2}`, bounded by the tangent at zero. -/

@[expose] public section

set_option linter.style.longLine false
open Real
namespace KeplerHand.Ax

/-! ### Calculus -/

/-- constant bound on the second derivative -/
theorem chord_const {P P1 P2 : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt P (P1 u) u)
    (h2 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt P1 (P2 u) u)
    (hb : ∀ u, 0 ≤ u → u ≤ 0.26 → 0.0338 * P2 u ≤ C) : ChordErr P C := by
  intro l hl hl1
  have hc : ConcaveOn ℝ (Set.Icc 0 0.26) (fun u => P u - C / 0.0676 * u ^ 2) := by
    have k1 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt (fun u => P u - C / 0.0676 * u ^ 2) (P1 u - C / 0.0338 * u) u := by
      intro u a b
      refine ((h1 u a b).sub ((hasDerivAt_pow 2 u).const_mul (C / 0.0676))).congr_deriv ?_
      push_cast; ring
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
      (fun y hy => (k1 y hy.1 hy.2).continuousAt.continuousWithinAt)
      (fun y hy => ?_) ?_
    · rw [interior_Icc] at hy
      exact (k1 y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      have k2 : AntitoneOn (fun u => P1 u - C / 0.0338 * u) (Set.Ioo 0 0.26) := by
        have k3 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt (fun u => P1 u - C / 0.0338 * u) (P2 u - C / 0.0338) u := by
          intro u a b
          refine ((h2 u a b).sub ((hasDerivAt_id u).const_mul (C / 0.0338))).congr_deriv ?_
          ring
        refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
          (fun y hy => (k3 y hy.1.le hy.2.le).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
        · rw [interior_Ioo] at hy
          exact (k3 y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt
        · rw [interior_Ioo] at hy
          rw [(k3 y hy.1.le hy.2.le).deriv]
          have := hb y hy.1.le hy.2.le
          have e : C / 0.0338 * 0.0338 = C := by field_simp
          nlinarith
      exact k2.congr (fun y hy => (k1 y hy.1.le hy.2.le).deriv.symm)
  have k := hc.2 (x := 0) ⟨le_rfl, by norm_num⟩ (y := 0.26) ⟨by norm_num, le_rfl⟩ (sub_nonneg.2 hl1) hl (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at k
  rw [mul_comm l 0.26] at k
  have e : C / 0.0676 * 0.0676 = C := by field_simp
  have e2 : C / 0.0676 * 0.26 ^ 2 = C := by rw [← e]; ring_nf
  have e3 : C / 0.0676 * (0.26 * l) ^ 2 = C * l ^ 2 := by rw [mul_pow, ← mul_assoc, e2]
  rw [e3, e2] at k
  nlinarith

/-- `u P(u)` from a bound on `P'` -/
theorem chord_mul {P P1 : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt P (P1 u) u)
    (hb : ∀ u, 0 ≤ u → u ≤ 0.26 → 0.0676 * P1 u ≤ C) : ChordErr (fun u => u * P u) C := by
  intro l hl hl1
  have k := nonneg_of_deriv (f := fun v => C / 0.0676 * v + P (0.26 - v)) (f' := fun v => C / 0.0676 - P1 (0.26 - v)) (b := 0.26)
    (x := 0.26 * (1 - l))
  have k' : 0 ≤ C / 0.0676 * (0.26 * (1 - l)) + P (0.26 - 0.26 * (1 - l)) - P 0.26 := by
    have := nonneg_of_deriv (f := fun v => C / 0.0676 * v + P (0.26 - v) - P 0.26) (f' := fun v => C / 0.0676 - P1 (0.26 - v)) (b := 0.26)
      (x := 0.26 * (1 - l)) (fun v a b => by
        have hh := (h1 (0.26 - v) (by linarith) (by linarith)).comp v ((hasDerivAt_id v).const_sub 0.26)
        refine ((((hasDerivAt_id v).const_mul (C / 0.0676)).add hh).sub_const (P 0.26)).congr_deriv ?_
        ring) (by simp) (fun v a b => by
        have := hb (0.26 - v) (by linarith) (by linarith)
        have e : C / 0.0676 * 0.0676 = C := by field_simp
        nlinarith) (by nlinarith) (by nlinarith)
    exact this
  have e : C / 0.0676 * 0.0676 = C := by field_simp
  rw [show 0.26 - 0.26 * (1 - l) = 0.26 * l by ring] at k'
  have k2 := mul_nonneg hl k'
  have e3 : l * (C / 0.0676 * (0.26 * (1 - l)) + P (0.26 * l) - P 0.26) * 0.26
      = l * (1 - l) * (C / 0.0676 * 0.0676) + 0.26 * l * (P (0.26 * l) - P 0.26) := by ring
  rw [e] at e3
  have k3 := mul_nonneg k2 (show (0:ℝ) ≤ 0.26 by norm_num)
  rw [e3] at k3
  simp only [zero_mul, mul_zero, zero_add]
  linarith

/-- a double node at the right end, for increasing second derivative -/
theorem chord_mono {P P1 P2 : ℝ → ℝ}
    (h1 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt P (P1 u) u)
    (h2 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt P1 (P2 u) u)
    (hm : MonotoneOn P2 (Set.Icc 0 0.26)) : ChordErr P (P 0 - P 0.26 + 0.26 * P1 0.26) := by
  intro l hl hl1
  set C := P 0 - P 0.26 + 0.26 * P1 0.26 with hC
  -- `g` vanishes at `0` and doubly at `.26`
  let g : ℝ → ℝ := fun u => P u - (P 0.26 + P1 0.26 * (u - 0.26) + C / 0.0676 * (u - 0.26) ^ 2)
  let g1 : ℝ → ℝ := fun u => P1 u - (P1 0.26 + 2 * (C / 0.0676) * (u - 0.26))
  have hg : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt g (g1 u) u := by
    intro u a b
    have q : HasDerivAt (fun u : ℝ => u - 0.26) 1 u := (hasDerivAt_id u).sub_const _
    refine ((h1 u a b).sub (((q.const_mul (P1 0.26)).const_add (P 0.26)).add ((q.pow 2).const_mul (C / 0.0676)))).congr_deriv ?_
    simp only [g1]; push_cast; ring
  have hg1 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt g1 (P2 u - 2 * (C / 0.0676)) u := by
    intro u a b
    have q : HasDerivAt (fun u : ℝ => u - 0.26) 1 u := (hasDerivAt_id u).sub_const _
    refine ((h2 u a b).sub ((q.const_mul (2 * (C / 0.0676))).const_add (P1 0.26))).congr_deriv ?_
    ring
  have hconv : ConvexOn ℝ (Set.Icc 0 0.26) g1 := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun y hy => (hg1 y hy.1 hy.2).continuousAt.continuousWithinAt) (fun y hy => ?_) ?_
    · rw [interior_Icc] at hy
      exact (hg1 y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro a ha b hb hab
      rw [(hg1 a ha.1.le ha.2.le).deriv, (hg1 b hb.1.le hb.2.le).deriv]
      have := hm ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hab
      linarith
  have e : C / 0.0676 * 0.0676 = C := by field_simp
  have g0 : g 0 = 0 := by
    simp only [g]
    have : C / 0.0676 * (0 - 0.26) ^ 2 = C := by rw [← e]; ring_nf
    rw [this, hC]; ring
  have gh : g 0.26 = 0 := by simp [g]
  have g1h : g1 0.26 = 0 := by simp [g1]
  have key : ∀ u, 0 ≤ u → u ≤ 0.26 → 0 ≤ g u := by
    intro u a b
    by_contra hn
    push Not at hn
    have a' : 0 < u := lt_of_le_of_ne a (fun h => by rw [← h, g0] at hn; exact lt_irrefl _ hn)
    have b' : u < 0.26 := lt_of_le_of_ne b (fun h => by rw [h, gh] at hn; exact lt_irrefl _ hn)
    obtain ⟨p, hp, hp'⟩ := exists_hasDerivAt_eq_slope g g1 a'
      (fun y hy => (hg y hy.1 (hy.2.trans b)).continuousAt.continuousWithinAt)
      (fun y hy => hg y hy.1.le (hy.2.le.trans b))
    obtain ⟨q, hq, hq'⟩ := exists_hasDerivAt_eq_slope g g1 b'
      (fun y hy => (hg y (a.trans hy.1) hy.2).continuousAt.continuousWithinAt)
      (fun y hy => hg y (a.trans hy.1.le) hy.2.le)
    have n1 : g1 p < 0 := by rw [hp', g0]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have n2 : 0 < g1 q := by rw [hq', gh]; exact div_pos (by linarith) (by linarith)
    have hpq : p < q := hp.2.trans hq.1
    have hph : 0 < 0.26 - p := by linarith [hq.2]
    have m1 : p ∈ Set.Icc (0:ℝ) 0.26 := ⟨hp.1.le, by linarith⟩
    have m2 : (0.26:ℝ) ∈ Set.Icc (0:ℝ) 0.26 := ⟨by norm_num, le_rfl⟩
    have c1 : 0 ≤ (0.26 - q) / (0.26 - p) := div_nonneg (by linarith [hq.2]) hph.le
    have c2 : 0 ≤ (q - p) / (0.26 - p) := div_nonneg (by linarith) hph.le
    have c := hconv.2 m1 m2 c1 c2 (by field_simp; ring)
    simp only [smul_eq_mul, g1h, mul_zero, add_zero] at c
    rw [show (0.26 - q) / (0.26 - p) * p + (q - p) / (0.26 - p) * 0.26 = q by field_simp; ring] at c
    have : (0.26 - q) / (0.26 - p) * g1 p ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith [hq.2]) hph.le) n1.le
    linarith
  have k := key (0.26 * l) (by positivity) (by nlinarith)
  simp only [g] at k
  have e1 : C / 0.0676 * (0.26 * l - 0.26) ^ 2 = C * (1 - l) ^ 2 := by
    calc _ = C / 0.0676 * 0.0676 * (1 - l) ^ 2 := by ring
      _ = _ := by rw [e]
  rw [e1] at k
  have e2 : P1 0.26 * (0.26 * l - 0.26) = -(1 - l) * (C - P 0 + P 0.26) := by rw [hC]; ring
  rw [e2] at k
  nlinarith

/-- integration along the axis -/
theorem chord_int {A p : ℝ → ℝ → ℝ} {Ψ ψ : ℝ → ℝ}
    (hA : ∀ u, 0 ≤ u → u ≤ 0.26 → ∀ x, 0 ≤ x → x ≤ axm → HasDerivAt (A u) (p u x) x)
    (hΨ : ∀ x, 0 ≤ x → x ≤ axm → HasDerivAt Ψ (ψ x) x) (h0 : Ψ 0 = 0)
    (h : ∀ x, 0 ≤ x → x ≤ axm → ChordErr (fun u => p u x) (ψ x)) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ axm) :
    ChordErr (fun u => A u x - A u 0) (Ψ x) := by
  intro l hl hl1
  have hu0 : 0 ≤ 0.26 * l := by positivity
  have hu1 : 0.26 * l ≤ 0.26 := by nlinarith
  have := nonneg_of_deriv (b := axm)
    (f := fun x => l * (1 - l) * Ψ x - ((1 - l) * (A 0 x - A 0 0) + l * (A 0.26 x - A 0.26 0) - (A (0.26 * l) x - A (0.26 * l) 0)))
    (fun y a b => ((hΨ y a b).const_mul (l * (1 - l))).sub
      (((((hA 0 le_rfl (by norm_num) y a b).sub_const (A 0 0)).const_mul (1 - l)).add
        (((hA 0.26 (by norm_num) le_rfl y a b).sub_const (A 0.26 0)).const_mul l)).sub
        ((hA (0.26 * l) hu0 hu1 y a b).sub_const (A (0.26 * l) 0))))
    (by simp [h0]) (fun y a b => by have := h y a b l hl hl1; linarith) hx hx1
  simp only at this ⊢
  linarith

theorem _root_.KeplerHand.ChordErr.mono {P : ℝ → ℝ} {C C' : ℝ} (h : ChordErr P C) (hC : C ≤ C') : ChordErr P C' := by
  intro l hl hl1
  have := mul_le_mul_of_nonneg_left hC (mul_nonneg hl (sub_nonneg.2 hl1))
  linarith [h l hl hl1]

/-! ### Derivatives in the lift at a fixed dot `t` -/

/-- the range of `t` and `u` -/
structure Rg (t u : ℝ) : Prop where
  t0 : -0.207 ≤ t
  t1 : t ≤ 11/27
  u0 : 0 ≤ u
  u1 : u ≤ 0.26

/-- `1/√D` as a function of `u` -/
noncomputable def j (t u : ℝ) : ℝ := iv t ((1 + u) / 2)
noncomputable def mu (t u : ℝ) : ℝ := (1 + u) / 2 - 11/27 * t

variable {t u : ℝ}
theorem Rg.W (h : Rg t u) : 0.28 ≤ W t ((1+u)/2) :=
  W_lb h.t0 h.t1 (by linarith [h.u0]) (by linarith [h.u1])
theorem Rg.Wp (h : Rg t u) : 0 < Ax.W t ((1+u)/2) := lt_of_lt_of_le (by norm_num) h.W
theorem Rg.j_pos (h : Rg t u) : 0 < j t u := iv_pos h.Wp
theorem Rg.j_sq (h : Rg t u) : j t u ^ 2 * Ax.W t ((1+u)/2) = 1 := iv_sq h.Wp
theorem Rg.mu_lb (h : Rg t u) : 0.33 ≤ mu t u := by
  unfold mu; linarith [h.u0, h.t1]
theorem Rg.q (h : Rg t u) : 0 < 1 - t ^ 2 := by nlinarith [h.t0, h.t1]
theorem W_mu (t u : ℝ) : Ax.W t ((1+u)/2) + mu t u ^ 2 = (1 - t^2) * (1 - (11/27)^2) := by
  rw [W_eq]; unfold mu; ring

theorem dmu (t u : ℝ) : HasDerivAt (mu t) (1/2) u := by
  unfold mu
  exact (((hasDerivAt_id u).const_add 1).div_const 2).sub_const _

theorem dj (h : Rg t u) : HasDerivAt (j t) (1/2 * mu t u * j t u ^ 3) u := by
  have hW : HasDerivAt (fun u => Ax.W t ((1+u)/2)) (-mu t u) u := by
    have q : HasDerivAt (fun u : ℝ => (1+u)/2) (1/2) u := ((hasDerivAt_id u).const_add 1).div_const 2
    have := (((q.pow 2).const_sub 1).mul_const (1 - (11/27:ℝ)^2)).sub (((q.const_mul (11/27)).const_sub t).pow 2)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => W_eq t _)).congr_deriv ?_
    unfold mu; push_cast; ring
  have hs := sqrt_pos.2 h.Wp
  refine ((hW.sqrt h.Wp.ne').inv hs.ne').congr_deriv ?_
  unfold j iv
  field_simp

/-- `j³` -/
theorem dj3 (h : Rg t u) : HasDerivAt (fun u => j t u ^ 3) (3/2 * mu t u * j t u ^ 5) u := by
  refine ((dj h).pow 3).congr_deriv ?_
  push_cast; ring

theorem dj' (h : Rg t u) : HasDerivAt (fun u => 1/2 * mu t u * j t u ^ 3)
    (1/4 * j t u ^ 3 + 3/4 * mu t u ^ 2 * j t u ^ 5) u := by
  refine (((dmu t u).const_mul (1/2)).mul (dj3 h)).congr_deriv ?_
  ring

theorem Rg.mono {v : ℝ} (h : Rg t u) (h' : Rg t v) (huv : u ≤ v) : j t u ≤ j t v := by
  unfold j iv
  refine inv_anti₀ (sqrt_pos.2 h'.Wp) (sqrt_le_sqrt ?_)
  have a := h.mu_lb
  have b : mu t u ≤ mu t v := by unfold mu; linarith
  have e1 := W_mu t u
  have e2 := W_mu t v
  nlinarith

/-- integrand of `s f₂` -/
theorem dp2 (h : Rg t u) : HasDerivAt (fun u => -mu t u * j t u / (1 - t^2))
    (-(1 - (11/27)^2)/2 * j t u ^ 3) u := by
  refine (((dmu t u).neg.mul (dj h)).div_const (1 - t^2)).congr_deriv ?_
  rw [div_eq_iff h.q.ne']
  have e := h.j_sq
  have e2 := W_mu t u
  simp only [Pi.neg_apply]
  linear_combination (1/2 * j t u) * e - (1/2 * j t u ^ 3) * e2

theorem dp2' (h : Rg t u) : HasDerivAt (fun u => -(1 - (11/27:ℝ)^2)/2 * j t u ^ 3)
    (-(1 - (11/27)^2)*(3/4) * (mu t u * j t u ^ 5)) u := by
  refine ((dj3 h).const_mul (-(1 - (11/27:ℝ)^2)/2)).congr_deriv ?_
  ring

/-- integrand of `s f₃` -/
theorem dp3 (h : Rg t u) : HasDerivAt (fun u => -(11/27 - (1+u)/2*t) * j t u / (1 - t^2))
    (1/2 * ((t - 11/27*((1+u)/2)) * j t u ^ 3)) u := by
  have q : HasDerivAt (fun u : ℝ => (1+u)/2) (1/2) u := ((hasDerivAt_id u).const_add 1).div_const 2
  refine ((((q.mul_const t).const_sub (11/27)).neg.mul (dj h)).div_const (1 - t^2)).congr_deriv ?_
  rw [div_eq_iff h.q.ne']
  have e := h.j_sq
  rw [W_eq] at e
  unfold mu
  simp only [Pi.neg_apply]
  linear_combination (-(t/2) * j t u) * e

theorem dp3' (h : Rg t u) : HasDerivAt (fun u => 1/2 * ((t - 11/27*((1+u)/2)) * j t u ^ 3))
    (1/4 * (3 * mu t u * (t - 11/27*((1+u)/2)) * j t u ^ 5 - 11/27 * j t u ^ 3)) u := by
  have q : HasDerivAt (fun u : ℝ => (1+u)/2) (1/2) u := ((hasDerivAt_id u).const_add 1).div_const 2
  refine ((((q.const_mul (11/27)).const_sub t).mul (dj3 h)).const_mul (1/2)).congr_deriv ?_
  ring

/-! ### Numerical bounds -/

theorem Rg.W_ub (h : Rg t u) : Ax.W t ((1+u)/2) ≤ 0.626 := by
  rw [W_eq]; nlinarith [sq_nonneg (t - 11/27*((1+u)/2)), h.u0]
/-- `j ≥ 1.263` -/
theorem Rg.j_lb (h : Rg t u) : 1.263 ≤ j t u := by
  by_contra hn
  push Not at hn
  have a := h.j_pos
  have e := h.j_sq
  have : j t u ^ 2 < 1.263 ^ 2 := by nlinarith
  nlinarith [h.W_ub, h.Wp]

theorem chord_f2 (h0 : -0.207 ≤ t) (h1 : t ≤ 11/27) :
    ChordErr (fun u => -mu t u * j t u / (1 - t^2)) (-0.020) := by
  refine chord_const (fun u a b => dp2 ⟨h0, h1, a, b⟩) (fun u a b => dp2' ⟨h0, h1, a, b⟩) (fun u a b => ?_)
  have h : Rg t u := ⟨h0, h1, a, b⟩
  have k : (1.263:ℝ) ^ 5 ≤ j t u ^ 5 := pow_le_pow_left₀ (by norm_num) h.j_lb 5
  have := mul_le_mul h.mu_lb k (by norm_num) (by linarith [h.mu_lb])
  norm_num at this ⊢
  linarith

theorem chord_uf2 (h0 : -0.207 ≤ t) (h1 : t ≤ 11/27) :
    ChordErr (fun u => u * (-mu t u * j t u / (1 - t^2))) (-0.050) := by
  refine chord_mul (fun u a b => dp2 ⟨h0, h1, a, b⟩) (fun u a b => ?_)
  have h : Rg t u := ⟨h0, h1, a, b⟩
  have k : (1.263:ℝ) ^ 3 ≤ j t u ^ 3 := pow_le_pow_left₀ (by norm_num) h.j_lb 3
  norm_num at k ⊢
  linarith

theorem Rg.j_ub (h : Rg t u) (hw : 0.48 ≤ Ax.W t ((1+u)/2)) : j t u ≤ 1.444 := by
  by_contra hn
  push Not at hn
  have e := h.j_sq
  have : 1.444 ^ 2 < j t u ^ 2 := by nlinarith
  nlinarith

theorem chord_f1 (h0 : -0.207 ≤ t) (h1 : t ≤ 11/27) :
    ChordErr (j t) (j t 0 - j t 0.26 + 0.26 * (1/2 * mu t 0.26 * j t 0.26 ^ 3)) := by
  refine chord_mono (fun u a b => dj ⟨h0, h1, a, b⟩) (fun u a b => dj' ⟨h0, h1, a, b⟩) ?_
  intro u hu v hv huv
  have h : Rg t u := ⟨h0, h1, hu.1, hu.2⟩
  have h' : Rg t v := ⟨h0, h1, hv.1, hv.2⟩
  have a := h.mono h' huv
  have b : mu t u ≤ mu t v := by unfold mu; linarith
  have c := h.mu_lb
  have d := h.j_pos
  have hc : 0 ≤ mu t u := by linarith
  have hc' := hc.trans b
  simp only
  gcongr

theorem chord_uf1 (h0 : -0.207 ≤ t) (h1 : t ≤ 11/27) :
    ChordErr (fun u => u * j t u) (0.0676 * (1/2 * mu t 0.26 * j t 0.26 ^ 3)) := by
  refine chord_mul (fun u a b => dj ⟨h0, h1, a, b⟩) (fun u a b => ?_)
  have h : Rg t u := ⟨h0, h1, a, b⟩
  have h' : Rg t 0.26 := ⟨h0, h1, by norm_num, le_rfl⟩
  have a' := h.mono h' b
  have b' : mu t u ≤ mu t 0.26 := by unfold mu; linarith
  have c := h.mu_lb
  have d := h.j_pos
  have hc : 0 ≤ mu t u := by linarith
  have hc' := hc.trans b'
  gcongr

theorem _root_.KeplerHand.ChordErr.smul {P : ℝ → ℝ} {C : ℝ} (h : ChordErr P C) {k : ℝ} (hk : 0 ≤ k) :
    ChordErr (fun u => k * P u) (k * C) := by
  intro l hl hl1
  have := mul_le_mul_of_nonneg_left (h l hl hl1) hk
  simp only; linarith
theorem _root_.KeplerHand.ChordErr.congr' {P Q : ℝ → ℝ} {C : ℝ} (h : ChordErr P C) (e : ∀ u, P u = Q u) : ChordErr Q C := by
  rwa [← funext e]

/-! ### Convexity in `s` -/

theorem dii {T s : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (fun s => iv (11/27 - s) T) (-(11/27 - s - 11/27*T) * iv (11/27 - s) T ^ 3) s := by
  obtain ⟨a, b⟩ := s_t h0 h1
  have hW := lt_of_lt_of_le (show (0:ℝ) < 0.28 by norm_num) (W_lb a b hT hT1)
  have hs := sqrt_pos.2 hW
  have dW : HasDerivAt (fun s => W (11/27 - s) T) (2 * (11/27 - s - 11/27*T)) s := by
    have := (((ds s).sub_const (11/27*T)).pow 2).const_sub ((1 - T^2) * (1 - (11/27)^2))
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => W_eq _ T)).congr_deriv ?_
    push_cast; ring
  refine ((dW.sqrt hW.ne').inv hs.ne').congr_deriv ?_
  unfold iv
  field_simp

/-- `μ` and `d` on the axis -/
noncomputable def ms (T s : ℝ) : ℝ := T - 11/27*(11/27 - s)
noncomputable def dd (T s : ℝ) : ℝ := 11/27 - s - 11/27*T
noncomputable def is (T s : ℝ) : ℝ := iv (11/27 - s) T

theorem dms (T s : ℝ) : HasDerivAt (ms T) (11/27) s :=
  (((ds s).const_mul (11/27)).const_sub T).congr_deriv (by ring)
theorem ddd (T s : ℝ) : HasDerivAt (dd T) (-1) s := (ds s).sub_const _

section
variable {T s : ℝ}
theorem dis (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (is T) (-dd T s * is T s ^ 3) s := dii hT hT1 h0 h1
theorem is_pos (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) : 0 < is T s := by
  obtain ⟨a, b⟩ := s_t h0 h1
  exact iv_pos (lt_of_lt_of_le (by norm_num) (W_lb a b hT hT1))
/-- `D < 1` -/
theorem is_one (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) : 1 ≤ is T s ^ 2 := by
  obtain ⟨a, b⟩ := s_t h0 h1
  have hW := lt_of_lt_of_le (show (0:ℝ) < 0.28 by norm_num) (W_lb a b hT hT1)
  have e : is T s ^ 2 * W (11/27 - s) T = 1 := iv_sq hW
  have : W (11/27 - s) T ≤ 1 := by rw [W_eq]; nlinarith [sq_nonneg (11/27 - s - 11/27*T)]
  nlinarith [sq_nonneg (is T s)]
theorem ms_lb (hT : 0.5 ≤ T) (h0 : 0 ≤ s) : 0.33 ≤ ms T s := by unfold ms; linarith
/-- `d ≤ K/2` -/
theorem dd_ub (hT : 0.5 ≤ T) (h0 : 0 ≤ s) : dd T s ≤ 11/54 := by unfold dd; linarith

/-- `μ D^{-3/2}` and its first derivative -/
noncomputable def aF (T s : ℝ) : ℝ := ms T s * is T s ^ 3
noncomputable def aF' (T s : ℝ) : ℝ := 11/27 * is T s ^ 3 - 3 * ms T s * dd T s * is T s ^ 5
/-- `¼D^{-3/2} + ¾μ²D^{-5/2}` and its first derivative -/
noncomputable def cF (T s : ℝ) : ℝ := 1/4 * is T s ^ 3 + 3/4 * ms T s ^ 2 * is T s ^ 5
noncomputable def cF' (T s : ℝ) : ℝ := -3/4 * dd T s * is T s ^ 5
  + 3/4 * (2 * (11/27) * ms T s * is T s ^ 5 - 5 * ms T s ^ 2 * dd T s * is T s ^ 7)

theorem daF (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (aF T) (aF' T s) s := by
  refine ((dms T s).mul ((dis hT hT1 h0 h1).pow 3)).congr_deriv ?_
  unfold aF'; simp only [Pi.pow_apply]; push_cast; ring
theorem daF' (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (aF' T) (3 * is T s ^ 5 * (ms T s - 2 * (11/27) * dd T s + 5 * ms T s * dd T s ^ 2 * is T s ^ 2)) s := by
  have i := dis hT hT1 h0 h1
  refine (((i.pow 3).const_mul (11/27)).sub ((((dms T s).const_mul 3).mul (ddd T s)).mul (i.pow 5))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring
theorem dcF (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (cF T) (cF' T s) s := by
  have i := dis hT hT1 h0 h1
  refine (((i.pow 3).const_mul (1/4)).add ((((dms T s).pow 2).const_mul (3/4)).mul (i.pow 5))).congr_deriv ?_
  unfold cF'; simp only [Pi.pow_apply]; push_cast; ring
theorem dcF' (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (cF' T) (1/4 * (3 * is T s ^ 5 + 15 * dd T s ^ 2 * is T s ^ 7)
      + 3/4 * (2 * is T s ^ 5 * ((11/27)^2 - 10 * (11/27) * (ms T s * dd T s * is T s ^ 2)
        + 5/2 * ms T s ^ 2 * is T s ^ 2 + 35/2 * (ms T s * dd T s * is T s ^ 2) ^ 2))) s := by
  have i := dis hT hT1 h0 h1
  refine ((((ddd T s).const_mul (-3/4)).mul (i.pow 5)).add
    (((((dms T s).const_mul (2 * (11/27))).mul (i.pow 5)).sub
      (((((dms T s).pow 2).const_mul 5).mul (ddd T s)).mul (i.pow 7))).const_mul (3/4))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring

/-- convexity in `s` of `μ D^{-3/2}`: `μ - 2Kd + 5μd²/D > 0` -/
theorem aF2_nonneg (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    0 ≤ 3 * is T s ^ 5 * (ms T s - 2 * (11/27) * dd T s + 5 * ms T s * dd T s ^ 2 * is T s ^ 2) := by
  have i := is_pos hT hT1 h0 h1
  have m := ms_lb hT h0
  have d := dd_ub hT h0
  have : 0 ≤ 5 * ms T s * dd T s ^ 2 * is T s ^ 2 := by
    have : 0 ≤ ms T s := by linarith
    positivity
  exact mul_nonneg (by positivity) (by linarith)
/-- convexity in `s` of `¼D^{-3/2} + ¾μ²D^{-5/2}`, by completing the square -/
theorem cF2_nonneg (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    0 ≤ 1/4 * (3 * is T s ^ 5 + 15 * dd T s ^ 2 * is T s ^ 7)
      + 3/4 * (2 * is T s ^ 5 * ((11/27)^2 - 10 * (11/27) * (ms T s * dd T s * is T s ^ 2)
        + 5/2 * ms T s ^ 2 * is T s ^ 2 + 35/2 * (ms T s * dd T s * is T s ^ 2) ^ 2)) := by
  have i := is_pos hT hT1 h0 h1
  have m := ms_lb hT h0
  have o := is_one hT hT1 h0 h1
  have k : 0.33 ^ 2 ≤ ms T s ^ 2 * is T s ^ 2 := by nlinarith [sq_nonneg (ms T s)]
  have : 0 ≤ (11/27)^2 - 10 * (11/27) * (ms T s * dd T s * is T s ^ 2)
        + 5/2 * ms T s ^ 2 * is T s ^ 2 + 35/2 * (ms T s * dd T s * is T s ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (ms T s * dd T s * is T s ^ 2 - 2/7 * (11/27))]
  positivity
end

theorem convex_of {f f' f'' : ℝ → ℝ} (h1 : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt f (f' s) s)
    (h2 : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt f' (f'' s) s) (h : ∀ s, 0 ≤ s → s ≤ axm → 0 ≤ f'' s) :
    ConvexOn ℝ (Set.Icc 0 axm) f := by
  have mo : MonotoneOn f' (Set.Icc 0 axm) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (h2 y hy.1 hy.2).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Icc] at hy
      exact (h2 y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hy
      rw [(h2 y hy.1.le hy.2.le).deriv]; exact h y hy.1.le hy.2.le
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun y hy => (h1 y hy.1 hy.2).continuousAt.continuousWithinAt) (fun y hy => ?_) ?_
  · rw [interior_Icc] at hy
    exact (h1 y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(h1 a ha.1.le ha.2.le).deriv, (h1 b hb.1.le hb.2.le).deriv]
    exact mo ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hab

theorem aF_convex {T : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) : ConvexOn ℝ (Set.Icc 0 axm) (aF T) :=
  convex_of (fun _ a b => daF hT hT1 a b) (fun _ a b => daF' hT hT1 a b) (fun _ a b => aF2_nonneg hT hT1 a b)
theorem cF_convex {T : ℝ} (hT : 0.5 ≤ T) (hT1 : T ≤ 0.63) : ConvexOn ℝ (Set.Icc 0 axm) (cF T) :=
  convex_of (fun _ a b => dcF hT hT1 a b) (fun _ a b => dcF' hT hT1 a b) (fun _ a b => cF2_nonneg hT hT1 a b)

/-- `P(0) - P(h) + h P'(h) ≥ 0` if `P'' ≥ 0` -/
theorem right_tangent {g g1 g2 : ℝ → ℝ} (h1 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt g (g1 u) u)
    (h2 : ∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt g1 (g2 u) u) (h : ∀ u, 0 ≤ u → u ≤ 0.26 → 0 ≤ g2 u) :
    0 ≤ g 0 - g 0.26 + 0.26 * g1 0.26 := by
  have r : ∀ v : ℝ, HasDerivAt (fun v : ℝ => 0.26 - v) (-1) v := fun v => by
    simpa using (hasDerivAt_id v).const_sub (0.26:ℝ)
  have mo : ∀ v, 0 ≤ v → v ≤ 0.26 → 0 ≤ g1 0.26 - g1 (0.26 - v) := fun v a b =>
    nonneg_of_deriv (b := 0.26) (f := fun v => g1 0.26 - g1 (0.26 - v)) (f' := fun v => g2 (0.26 - v))
      (fun v a b => (((h2 (0.26 - v) (by linarith) (by linarith)).comp v (r v)).const_sub (g1 0.26)).congr_deriv (by ring))
      (by simp) (fun v a b => h _ (by linarith) (by linarith)) a b
  have := nonneg_of_deriv (b := 0.26) (x := 0.26) (f := fun v => g (0.26 - v) - g 0.26 + v * g1 0.26)
    (f' := fun v => g1 0.26 - g1 (0.26 - v))
    (fun v a b => ((((h1 (0.26 - v) (by linarith) (by linarith)).comp v (r v)).sub_const (g 0.26)).add
      ((hasDerivAt_id v).mul_const (g1 0.26))).congr_deriv (by ring))
    (by simp) mo (by norm_num) le_rfl
  simpa using this

/-- the bound at `λ = 1` for the integrand `D^{-1/2}` of `s f₁`, as a function of `s` -/
noncomputable def psi1 (s : ℝ) : ℝ := j (11/27 - s) 0 - j (11/27 - s) 0.26 + 0.26 * (1/2 * mu (11/27 - s) 0.26 * j (11/27 - s) 0.26 ^ 3)
noncomputable def psi2 (s : ℝ) : ℝ := 0.0676 * (1/2 * mu (11/27 - s) 0.26 * j (11/27 - s) 0.26 ^ 3)

theorem rg {s u : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) (a : 0 ≤ u) (b : u ≤ 0.26) : Rg (11/27 - s) u :=
  ⟨(s_t h0 h1).1, (s_t h0 h1).2, a, b⟩

theorem psi1_convex : ConvexOn ℝ (Set.Icc 0 axm) psi1 := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro s hs r hr p q hp hq hpq
  have hc := (convex_Icc (0:ℝ) axm) hs hr hp hq hpq
  simp only [smul_eq_mul] at hc ⊢
  set v := p * s + q * r
  have := right_tangent
    (g := fun u => p * j (11/27 - s) u + q * j (11/27 - r) u - j (11/27 - v) u)
    (fun u a b => (((dj (rg hs.1 hs.2 a b)).const_mul p).add ((dj (rg hr.1 hr.2 a b)).const_mul q)).sub (dj (rg hc.1 hc.2 a b)))
    (fun u a b => (((dj' (rg hs.1 hs.2 a b)).const_mul p).add ((dj' (rg hr.1 hr.2 a b)).const_mul q)).sub (dj' (rg hc.1 hc.2 a b)))
    (fun u a b => by
      have := (cF_convex (T := (1+u)/2) (by linarith) (by linarith)).2 hs hr hp hq hpq
      simp only [smul_eq_mul] at this
      exact sub_nonneg.2 this)
  unfold psi1
  linarith
theorem psi2_convex : ConvexOn ℝ (Set.Icc 0 axm) psi2 := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro s hs r hr p q hp hq hpq
  have := (aF_convex (T := (1+0.26)/2) (by norm_num) (by norm_num)).2 hs hr hp hq hpq
  simp only [smul_eq_mul] at this ⊢
  have e : ∀ s, psi2 s = 0.0338 * aF ((1+0.26)/2) s := fun s => by
    unfold psi2 aF ms is mu j; ring
  rw [e, e, e]
  linarith

/-- the average over `[0,s]` of a convex function is at most the larger of its values for `s = 0, m` -/
theorem convex_avg {Ψ ψ : ℝ → ℝ} {B : ℝ} (hc : ConvexOn ℝ (Set.Icc 0 axm) ψ)
    (hΨ : ∀ x, 0 ≤ x → x ≤ axm → HasDerivAt Ψ (ψ x) x) (h0 : Ψ 0 = 0) (hB : ψ 0 ≤ B) (hB1 : Ψ axm ≤ axm * B)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ axm) : Ψ s ≤ s * B := by
  by_contra hn
  push Not at hn
  have s0 : 0 < s := lt_of_le_of_ne hs (fun h => by rw [← h, h0] at hn; simp at hn)
  have s1 : s < axm := lt_of_le_of_ne hs1 (fun h => by rw [h] at hn; linarith)
  have dg : ∀ x, 0 ≤ x → x ≤ axm → HasDerivAt (fun x => Ψ x - x * B) (ψ x - B) x := fun x a b =>
    ((hΨ x a b).sub ((hasDerivAt_id x).mul_const B)).congr_deriv (by ring)
  obtain ⟨p, hp, hp'⟩ := exists_hasDerivAt_eq_slope _ _ s0
    (fun y hy => (dg y hy.1 (hy.2.trans hs1)).continuousAt.continuousWithinAt)
    (fun y hy => dg y hy.1.le (hy.2.le.trans hs1))
  obtain ⟨q, hq, hq'⟩ := exists_hasDerivAt_eq_slope _ _ s1
    (fun y hy => (dg y (hs.trans hy.1) hy.2).continuousAt.continuousWithinAt)
    (fun y hy => dg y (hs.trans hy.1.le) hy.2.le)
  have n1 : 0 < ψ p - B := by rw [hp', h0]; exact div_pos (by linarith) (by linarith)
  have n2 : ψ q - B < 0 := by rw [hq']; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hq0 : 0 < q := hp.1.trans (hp.2.trans hq.1)
  have hpq : p < q := hp.2.trans hq.1
  have m1 : (0:ℝ) ∈ Set.Icc (0:ℝ) axm := ⟨le_rfl, axm_pos.le⟩
  have m2 : q ∈ Set.Icc (0:ℝ) axm := ⟨hq0.le, hq.2.le⟩
  have w1 : 0 ≤ (q - p)/q := div_nonneg (by linarith) hq0.le
  have w2 : 0 ≤ p/q := div_nonneg hp.1.le hq0.le
  have c := hc.2 m1 m2 w1 w2 (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at c
  rw [div_mul_cancel₀ p hq0.ne'] at c
  have w3 : (q - p)/q + p/q = 1 := by field_simp; ring
  have i1 := mul_le_mul_of_nonneg_left hB w1
  have i2 := mul_le_mul_of_nonneg_left n2.le w2
  have i3 : ((q - p)/q + p/q) * B = B := by rw [w3, one_mul]
  linarith

/-! ### The increments -/

theorem dlin (B x : ℝ) : HasDerivAt (fun x => x * B) B x :=
  ((hasDerivAt_id x).mul_const B).congr_deriv (one_mul B)

theorem inc_f2 (hd : AngDeriv) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ axm) :
    ChordErr (fun u => axA2 u s - axA2 u 0) (s * (-0.020)) :=
  chord_int (A := fun u s => axA2 u s) (Ψ := fun s => s * (-0.020))
    (fun _ a b _ c d => (dsA hd (by linarith) (by linarith) c d).2.1) (fun y _ _ => dlin _ y) (by simp)
    (fun _ a b => chord_f2 (s_t a b).1 (s_t a b).2) hs hs1
theorem inc_uf2 (hd : AngDeriv) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ axm) :
    ChordErr (fun u => u * axA2 u s - u * axA2 u 0) (s * (-0.050)) :=
  chord_int (A := fun u s => u * axA2 u s) (Ψ := fun s => s * (-0.050))
    (fun u a b _ c d => ((dsA hd (by linarith) (by linarith) c d).2.1).const_mul u) (fun y _ _ => dlin _ y) (by simp)
    (fun _ a b => chord_uf2 (s_t a b).1 (s_t a b).2) hs hs1

/-- `∂α₁/∂u` at `u = h`, by the cosine rule -/
noncomputable def G (s : ℝ) : ℝ := 1/2 * ((11/27 - (11/27 - s)*(63/100)) * iv (11/27 - s) (63/100) / (1 - (63/100)^2))
theorem dG {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt G (1/2 * mu (11/27 - s) 0.26 * j (11/27 - s) 0.26 ^ 3) s := by
  obtain ⟨a, b⟩ := s_t h0 h1
  have hW := lt_of_lt_of_le (show (0:ℝ) < 0.28 by norm_num) (W_lb a b (T := 63/100) (by norm_num) (by norm_num))
  have e := iv_sq hW
  rw [W_eq] at e
  refine (((((ds s).mul_const (63/100)).const_sub (11/27)).mul (dii (T := 63/100) (by norm_num) (by norm_num) h0 h1)).div_const
    (1 - (63/100:ℝ)^2) |>.const_mul (1/2)).congr_deriv ?_
  unfold j mu
  rw [Th]
  linear_combination (-(1/2) * (63/100) / (1 - (63/100)^2) * iv (11/27 - s) (63/100)) * e
noncomputable def Psi1 (s : ℝ) : ℝ := (axA1 0 s - axA1 0 0) - (axA1 0.26 s - axA1 0.26 0) + 0.26 * (G s - G 0)
noncomputable def Psi2 (s : ℝ) : ℝ := 0.0676 * (G s - G 0)

theorem dPsi1 (hd : AngDeriv) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) : HasDerivAt Psi1 (psi1 s) s :=
  (((dsA hd (T := (1+0)/2) (by norm_num) (by norm_num) h0 h1).1.sub_const _).sub
    ((dsA hd (T := (1+0.26)/2) (by norm_num) (by norm_num) h0 h1).1.sub_const _)).add
    (((dG h0 h1).sub_const _).const_mul 0.26)
theorem dPsi2 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) : HasDerivAt Psi2 (psi2 s) s :=
  ((dG h0 h1).sub_const _).const_mul 0.0676

/-- the two printed pairs of upper bounds at `s = 0` and `s = m`, in millionths -/
theorem lift_f1_ends : psi1 0 ≤ 0.046812 ∧ psi2 0 ≤ 0.047122 ∧
    Psi1 axm ≤ axm * 0.079618 ∧ Psi2 axm ≤ axm * 0.071572 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [psi1, psi2, Psi1, Psi2, G, mu, j, iv, W, axA1, axm] <;> num_bound (prec := 80)

theorem inc_f1 (hd : AngDeriv) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ axm) :
    ChordErr (fun u => axA1 u s - axA1 u 0) (s * 0.080) := by
  have z : Psi1 0 = 0 := by simp [Psi1]
  refine (chord_int (A := fun u s => axA1 u s) (Ψ := Psi1)
    (fun _ a b _ c d => (dsA hd (by linarith) (by linarith) c d).1) (fun y a b => dPsi1 hd a b) z
    (fun y a b => chord_f1 (s_t a b).1 (s_t a b).2) hs hs1).mono ?_
  have := axm_pos
  exact convex_avg psi1_convex (fun _ a b => dPsi1 hd a b) z (lift_f1_ends.1.trans (by norm_num))
    (lift_f1_ends.2.2.1.trans (by linarith)) hs hs1
theorem inc_uf1 (hd : AngDeriv) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ axm) :
    ChordErr (fun u => u * axA1 u s - u * axA1 u 0) (s * 0.072) := by
  have z : Psi2 0 = 0 := by simp [Psi2]
  refine (chord_int (A := fun u s => u * axA1 u s) (Ψ := Psi2)
    (fun u a b _ c d => ((dsA hd (by linarith) (by linarith) c d).1).const_mul u) (fun y a b => dPsi2 a b) z
    (fun y a b => chord_uf1 (s_t a b).1 (s_t a b).2) hs hs1).mono ?_
  have := axm_pos
  exact convex_avg psi2_convex (fun _ a b => dPsi2 a b) z (lift_f1_ends.2.1.trans (by norm_num))
    (lift_f1_ends.2.2.2.trans (by linarith)) hs hs1

/-! ### The starting angles -/

theorem Rg.K (a : 0 ≤ u) (b : u ≤ 0.26) : Rg (11/27) u := ⟨by norm_num, le_rfl, a, b⟩
theorem W0 (a : 0 ≤ u) (b : u ≤ 0.26) : 0.48 ≤ W (11/27) ((1+u)/2) ∧ W (11/27) ((1+u)/2) ≤ 0.585 := by
  rw [W_eq]; constructor <;> nlinarith

theorem db1 (hd : AngDeriv) (a : 0 ≤ u) (b : u ≤ 0.26) :
    HasDerivAt (fun u => axA1 u 0) (11/54 * (j (11/27) u / (1 + (1+u)/2))) u := by
  have q : HasDerivAt (fun u : ℝ => (1+u)/2) (1/2) u := ((hasDerivAt_id u).const_add 1).div_const 2
  have T := tri (t := 11/27) (T := (1+u)/2) (by norm_num) le_rfl (by linarith) (by linarith)
  unfold axA1
  simp only [sub_zero]
  refine (hd _ _ _ _ _ _ u (hasDerivAt_const u (11/27)) (hasDerivAt_const u (11/27)) q T).congr_deriv ?_
  unfold j iv W
  have h1 : (1:ℝ) - ((1+u)/2)^2 ≠ 0 := by nlinarith
  have h2 : (1:ℝ) + (1+u)/2 ≠ 0 := by linarith
  have h3 : √(gramD (11/27) (11/27) ((1+u)/2)) ≠ 0 := (sqrt_pos.2 T.pos).ne'
  have h4 : (1:ℝ) - (1+u)/2 ≠ 0 := by linarith
  have h5 : (1:ℝ) - ((1+u)/2)^2 = (1 - (1+u)/2) * (1 + (1+u)/2) := by ring
  rw [h5]
  generalize (1+u)/2 = T at *
  field_simp
  ring
theorem db1' (a : 0 ≤ u) (b : u ≤ 0.26) :
    HasDerivAt (fun u => 11/54 * (j (11/27) u / (1 + (1+u)/2)))
      (11/108 * (j (11/27) u / (1 + (1+u)/2)) * (mu (11/27) u * j (11/27) u ^ 2 - 1 / (1 + (1+u)/2))) u := by
  have q : HasDerivAt (fun u : ℝ => 1 + (1+u)/2) (1/2) u := (((hasDerivAt_id u).const_add 1).div_const 2).const_add 1
  have h2 : (1:ℝ) + (1+u)/2 ≠ 0 := by linarith
  refine (((dj (Rg.K a b)).div q h2).const_mul (11/54)).congr_deriv ?_
  field_simp
  ring
/-- `∂α₃/∂T = -D^{-1/2}` -/
theorem db3s (hd : AngDeriv) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) (a : 0 ≤ u) (b : u ≤ 0.26) :
    HasDerivAt (fun u => axA3 u s) (-(1/2) * j (11/27 - s) u) u := by
  have q : HasDerivAt (fun u : ℝ => (1+u)/2) (1/2) u := ((hasDerivAt_id u).const_add 1).div_const 2
  have T := tri (t := 11/27 - s) (T := (1+u)/2) (s_t h0 h1).1 (s_t h0 h1).2 (by linarith) (by linarith)
  unfold axA3
  refine (hd _ _ _ _ _ _ u q (hasDerivAt_const u (11/27 - s)) (hasDerivAt_const u (11/27)) T.rot.rot).congr_deriv ?_
  rw [gramD_rot, gramD_rot]
  unfold j iv W
  simp [div_eq_mul_inv]
theorem db3 (hd : AngDeriv) (a : 0 ≤ u) (b : u ≤ 0.26) :
    HasDerivAt (fun u => axA3 u 0) (-(1/2) * j (11/27) u) u := by
  have := db3s hd (s := 0) le_rfl axm_pos.le a b
  rwa [sub_zero] at this

theorem jK (a : 0 ≤ u) (b : u ≤ 0.26) : 0 < j (11/27) u ∧ j (11/27) u ≤ 1.444 ∧
    0 < j (11/27) u / (1 + (1+u)/2) ∧ j (11/27) u / (1 + (1+u)/2) ≤ 0.963 := by
  have h := (Rg.K a b).j_ub (W0 a b).1
  have h0 := (Rg.K a b).j_pos
  refine ⟨h0, h, div_pos h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]; linarith

theorem chord_b1 (hd : AngDeriv) : ChordErr (fun u => axA1 u 0) 0.002 := by
  refine chord_const (fun u a b => db1 hd a b) (fun u a b => db1' a b) (fun u a b => ?_)
  obtain ⟨h0, h1, h2, h3⟩ := jK a b
  have k1 : mu (11/27) u * j (11/27) u ^ 2 ≤ 0.97 := by
    have e : mu (11/27) u ≤ 0.4641 := by unfold mu; linarith
    have e' := (Rg.K a b).mu_lb
    have : j (11/27) u ^ 2 ≤ 1.444^2 := by gcongr
    calc _ ≤ 0.4641 * 1.444^2 := mul_le_mul e this (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  have k2 : 0.6 ≤ 1 / (1 + (1+u)/2) := by rw [le_div_iff₀ (by linarith)]; linarith
  have := mul_le_mul_of_nonneg_left (show mu (11/27) u * j (11/27) u ^ 2 - 1 / (1 + (1+u)/2) ≤ 0.37 by linarith) h2.le
  nlinarith
theorem chord_ub1 (hd : AngDeriv) : ChordErr (fun u => u * axA1 u 0) 0.014 := by
  refine chord_mul (fun u a b => db1 hd a b) (fun u a b => ?_)
  have := (jK a b).2.2.2
  linarith
theorem chord_b3 (hd : AngDeriv) : ChordErr (fun u => axA3 u 0) (-0.006) := by
  refine chord_const (fun u a b => db3 hd a b)
    (fun u a b => (dj (Rg.K a b)).const_mul (-(1/2))) (fun u a b => ?_)
  have h := Rg.K a b
  have e := h.j_sq
  have hj := h.j_pos
  have k : 1.307 ≤ j (11/27) u := by
    by_contra hn
    push Not at hn
    have : j (11/27) u ^ 2 < 1.307 ^ 2 := by nlinarith
    nlinarith [(W0 a b).2, h.Wp]
  have k3 : (1.307:ℝ)^3 ≤ j (11/27) u ^ 3 := by gcongr
  have m : 0.334 ≤ mu (11/27) u := by unfold mu; linarith
  have := mul_le_mul m k3 (by norm_num) (by linarith)
  norm_num at this ⊢
  linarith

/-- `f₃'' = -¼ (secant slope of μD^{-3/2} from 0 to s)`, bounded by the tangent at zero -/
theorem inc_f3 (hd : AngDeriv) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ axm) :
    ChordErr (fun u => axA3 u s - axA3 u 0) (s * 0.002) := by
  have h00 : (0:ℝ) ≤ axm := axm_pos.le
  refine chord_const (P1 := fun u => -(1/2) * j (11/27 - s) u - -(1/2) * j (11/27 - 0) u)
    (P2 := fun u => -(1/4) * (aF ((1+u)/2) s - aF ((1+u)/2) 0))
    (fun u a b => (db3s hd hs hs1 a b).sub (db3s hd le_rfl h00 a b))
    (fun u a b => (((dj (rg hs hs1 a b)).const_mul (-(1/2))).sub ((dj (rg le_rfl h00 a b)).const_mul (-(1/2)))).congr_deriv
      (by unfold aF ms is mu j; ring)) (fun u a b => ?_)
  have hT : (0.5:ℝ) ≤ (1+u)/2 := by linarith
  have hT1 : (1+u)/2 ≤ (0.63:ℝ) := by linarith
  -- the tangent at zero
  have mo : ∀ r, 0 ≤ r → r ≤ axm → 0 ≤ aF' ((1+u)/2) r - aF' ((1+u)/2) 0 := fun r c d =>
    nonneg_of_deriv (b := axm) (f := fun r => aF' ((1+u)/2) r - aF' ((1+u)/2) 0)
      (fun r c d => (daF' hT hT1 c d).sub_const _) (by simp) (fun r c d => aF2_nonneg hT hT1 c d) c d
  have tg := nonneg_of_deriv (b := axm) (f := fun r => aF ((1+u)/2) r - aF ((1+u)/2) 0 - r * aF' ((1+u)/2) 0)
    (fun r c d => ((daF hT hT1 c d).sub_const _).sub (dlin _ r)) (by simp) mo hs hs1
  -- its slope is `-K(1-T)(2T-1-K²) D₀^{-5/2}`
  have hj : is ((1+u)/2) 0 = j (11/27) u := by unfold is j; rw [sub_zero]
  have h := Rg.K a b
  have sl : aF' ((1+u)/2) 0 = -(11/27 * (1 - (1+u)/2) * (2*((1+u)/2) - 1 - (11/27)^2)) * j (11/27) u ^ 5 := by
    have e := h.j_sq
    rw [W_eq] at e
    unfold aF' ms dd
    rw [hj]
    linear_combination (-(11/27) * j (11/27) u ^ 3) * e
  have j5 : j (11/27) u ^ 5 ≤ 1.444 ^ 5 := pow_le_pow_left₀ (jK a b).1.le (jK a b).2.1 5
  have j0 : 0 < j (11/27) u ^ 5 := pow_pos (jK a b).1 5
  have bd : 11/27 * (1 - (1+u)/2) * (2*((1+u)/2) - 1 - (11/27)^2) ≤ 0.02 := by nlinarith
  have k : -aF' ((1+u)/2) 0 ≤ 0.13 := by
    rw [sl]
    have := mul_le_mul bd j5 j0.le (by norm_num)
    norm_num at this ⊢
    linarith
  have := mul_le_mul_of_nonneg_left k hs
  linarith

/-! ### The edge -/

noncomputable def e (u : ℝ) : ℝ := (√(1 - u))⁻¹
theorem e_pos (b : u ≤ 0.26) : 0 < e u := inv_pos.2 (sqrt_pos.2 (by linarith))
theorem e_sq (b : u ≤ 0.26) : e u ^ 2 * (1 - u) = 1 := by
  have h : 0 < 1 - u := by linarith
  unfold e; rw [inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']
theorem dsq (b : u ≤ 0.26) : HasDerivAt (fun u => √(1 - u)) (-(1/2) * e u) u := by
  have h : 0 < 1 - u := by linarith
  refine (((hasDerivAt_id u).const_sub 1).sqrt h.ne').congr_deriv ?_
  unfold e; simp only [id]; field_simp
theorem de (b : u ≤ 0.26) : HasDerivAt e (1/2 * e u ^ 3) u := by
  have h : 0 < 1 - u := by linarith
  have hs := sqrt_pos.2 h
  refine ((dsq b).inv hs.ne').congr_deriv ?_
  unfold e; field_simp
theorem de' (b : u ≤ 0.26) : HasDerivAt (fun u => 1/2 * e u ^ 3) (3/4 * e u ^ 5) u := by
  refine (((de b).pow 3).const_mul (1/2)).congr_deriv ?_
  push_cast; ring
theorem e_mono {v : ℝ} (huv : u ≤ v) (hv : v ≤ 0.26) : e u ≤ e v := by
  unfold e
  exact inv_anti₀ (sqrt_pos.2 (by linarith)) (sqrt_le_sqrt (by linarith))
theorem e_h : 1.16247 ≤ e 0.26 ∧ e 0.26 ≤ 1.16248 := by
  have a := e_pos (u := 0.26) le_rfl
  have b := e_sq (u := 0.26) le_rfl
  norm_num at b
  constructor
  · by_contra hn
    push Not at hn
    nlinarith
  · by_contra hn
    push Not at hn
    nlinarith

theorem chord_e1 : ChordErr e 0.0418 := by
  refine (chord_mono (fun u _ b => de b) (fun u _ b => de' b) ?_).mono ?_
  · intro u hu v hv huv
    have := e_mono huv hv.2
    have := e_pos hu.2
    simp only; gcongr
  · have e0 : e 0 = 1 := by simp [e]
    have k : e 0.26 ^ 3 ≤ 1.16248 ^ 3 := pow_le_pow_left₀ (e_pos le_rfl).le e_h.2 3
    rw [e0]
    norm_num at k ⊢
    have := e_h.1
    norm_num at this
    linarith
theorem chord_e2 : ChordErr (fun u => -(1/2) * √(1 - u)) 0.0057 := by
  refine (chord_mono (P1 := fun u => 1/4 * e u) (P2 := fun u => 1/4 * (1/2 * e u ^ 3))
    (fun u _ b => ((dsq b).const_mul (-(1/2))).congr_deriv (by ring))
    (fun u _ b => (de b).const_mul (1/4)) ?_).mono ?_
  · intro u hu v hv huv
    have := e_mono huv hv.2
    have := e_pos hu.2
    simp only; gcongr
  · unfold e; num_bound

/-- the error is `s(a₀+a₁s)/√(c(c+s))` with `a₀, a₁ > 0`, so substitute `s = m` -/
theorem chord_edge {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) : ChordErr (fun u => axE u s) (s * 0.024) := by
  have hm := axm_pos
  have hc : 0 < 16/27 * (16/27 + s) := by positivity
  have hc1 : 0 < 16/27 * (16/27 + axm) := by positivity
  set Q := √(16/27 * (16/27 + s)) with hQ
  have hQ0 : 0 < Q := sqrt_pos.2 hc
  have hr : s / Q ≤ axm / √(16/27 * (16/27 + axm)) := by
    rw [div_le_div_iff₀ hQ0 (sqrt_pos.2 hc1)]
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, sq_sqrt hc1.le, hQ, sq_sqrt hc.le]
    have p1 : 0 ≤ (axm - s) * (axm + s) := mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ s * axm * (axm - s) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  intro l hl hl1
  have a := chord_e1 l hl hl1
  have b := chord_e2 l hl hl1
  have form : ∀ u, u ≤ 0.26 → axE u s = s * (s / Q) * (s * e u + -(1/2) * √(1 - u)) := by
    intro u hu
    have hu' : 0 < 1 - u := by linarith
    have hs := sqrt_pos.2 hu'
    have : √(2 * ((1 - u) / 2) * (16 / 27) * (16 / 27 + s)) = √(1 - u) * Q := by
      rw [hQ, ← sqrt_mul hu'.le]; congr 1; ring
    unfold axE e
    rw [this]
    have hsq : √(1 - u) ^ 2 = 1 - u := sq_sqrt hu'.le
    field_simp
    rw [hsq]; ring
  simp only
  rw [form 0 (by norm_num), form 0.26 le_rfl, form (0.26 * l) (by nlinarith)]
  have hll : 0 ≤ l * (1 - l) := mul_nonneg hl (by linarith)
  have k1 := mul_le_mul_of_nonneg_left a h0
  have k2 : s * ((1 - l) * e 0 + l * e 0.26 - e (0.26 * l)) +
      ((1 - l) * (-(1/2) * √(1 - 0)) + l * (-(1/2) * √(1 - 0.26)) - -(1/2) * √(1 - 0.26 * l))
      ≤ l * (1 - l) * (s * 0.0418 + 0.0057) := by linarith
  have k3 : s / Q * (s * 0.0418 + 0.0057) ≤ 0.024 := by
    have e1 : axm / √(16/27 * (16/27 + axm)) * (axm * 0.0418 + 0.0057) ≤ 0.024 := by unfold axm; num_bound
    refine le_trans (mul_le_mul hr (by linarith) (by positivity) (by positivity)) e1
  have k4 := mul_le_mul_of_nonneg_left k3 h0
  have k5 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ s * (s / Q) by positivity)
  have k6 := mul_le_mul_of_nonneg_left k4 hll
  linarith

theorem liftTable (hd : AngDeriv) : LiftTable := by
  refine ⟨chord_b1 hd, ?_, chord_b3 hd, chord_ub1 hd, ?_, fun s a b => inc_f1 hd a b, fun s a b => inc_f2 hd a b,
    fun s a b => inc_f3 hd a b, fun s a b => chord_edge a b, fun s a b => ?_, fun s a b => ?_⟩
  · exact (chord_b1 hd).congr' (fun u => (axA2_zero u).symm)
  · exact (chord_ub1 hd).congr' (fun u => by rw [axA2_zero u])
  · exact (inc_uf1 hd a b).congr' (fun u => by ring)
  · exact (inc_uf2 hd a b).congr' (fun u => by ring)

end KeplerHand.Ax
