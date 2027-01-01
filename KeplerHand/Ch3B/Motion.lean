module

public import KeplerHand.Ch3B.Geo

/-! Chapter 3, free side: the motion of the free dot, (S5) and (S6). -/

@[expose] public section

open Real
namespace KeplerHand.Supported

theorem const_of_deriv_zero {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (h : ∀ x ∈ Set.Icc p q, HasDerivAt f 0 x) : f p = f q := by
  apply le_antisymm
  · exact le_of_deriv_nonneg (f' := fun _ => 0) hpq h (fun _ _ => le_rfl)
  · have := le_of_deriv_nonneg (f := fun x => -f x) (f' := fun _ => 0) hpq
      (fun x hx => by simpa using (h x hx).fun_neg) (fun _ _ => le_rfl)
    linarith

theorem Ar_neg (r s : ℝ) : Ar r (-s) = Ar r s := by
  unfold Ar
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := s) (f := Ig r)
  have e : ∀ x, Ig r (-x) = - Ig r x := by intro x; unfold Ig; simp [neg_div]
  simp only [e, intervalIntegral.integral_neg, neg_zero] at h
  have h1 := intervalIntegral.integral_symm (μ := MeasureTheory.volume) (f := Ig r) 0 (-s)
  linarith

/-- the parameter `r = √(H/(2W))` -/
noncomputable def rr (X Y : ℝ) : ℝ := √((1 - X) * (1 - Y) / (2 * (X + Y)))

section
variable {a b c X Y t : ℝ}

theorem Two.W0 (h : Two a b c X Y) : 0 < X + Y := by linarith [h.v0]

theorem rho_eq (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) :
    rr X Y * sin (sgnAng t X Y) = (t - (X + Y - 1)) / (2 * √((X + Y) * (1 + t))) := by
  have hW := h.W0
  have hH := h.H0
  have h1 : 0 < 1 + t := by linarith [ht.lo₁]
  rw [(T.sinSgn t X Y ht).1]
  have e : √(2 * (1 + t) * (1 - X) * (1 - Y)) = rr X Y * (2 * √((X + Y) * (1 + t))) := by
    rw [show (2:ℝ) * √((X + Y) * (1 + t)) = √(4 * ((X + Y) * (1 + t))) by
      rw [sqrt_mul (by norm_num) ((X + Y) * (1 + t)), show (4:ℝ) = 2 ^ 2 by norm_num,
        sqrt_sq (by norm_num)]]
    unfold rr
    rw [← sqrt_mul (by positivity)]
    congr 1; field_simp; ring
  have hr : 0 < rr X Y := by unfold rr; positivity
  rw [e]; unfold rdot
  field_simp
  ring

theorem rho_facts (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) :
    √(1 + (rr X Y * sin (sgnAng t X Y)) ^ 2) = (1 + t + X + Y) / (2 * √((X + Y) * (1 + t))) ∧
    Ig (rr X Y) (sgnAng t X Y) = (t - (X + Y - 1)) / (1 + t + X + Y) ∧
    (1 + t) / (X + Y) = 1 + 2 * (rr X Y * sin (sgnAng t X Y)) ^ 2
      + 2 * (rr X Y * sin (sgnAng t X Y)) * √(1 + (rr X Y * sin (sgnAng t X Y)) ^ 2) := by
  have hW := h.W0
  have h1 : 0 < 1 + t := by linarith [ht.lo₁]
  have hS : 0 < √((X + Y) * (1 + t)) := by positivity
  have hS2 : √((X + Y) * (1 + t)) ^ 2 = (X + Y) * (1 + t) := sq_sqrt (by positivity)
  have h2 : 0 < 1 + t + X + Y := by linarith
  rw [rho_eq T h ht]
  obtain ⟨S, hS'⟩ : ∃ S, √((X + Y) * (1 + t)) = S := ⟨_, rfl⟩
  rw [hS'] at hS hS2 ⊢
  have e1 : √(1 + ((t - (X + Y - 1)) / (2 * S)) ^ 2) = (1 + t + X + Y) / (2 * S) := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    rw [hS2]; ring
  refine ⟨e1, ?_, ?_⟩
  · unfold Ig; rw [rho_eq T h ht, hS']; rw [e1]; field_simp
  · rw [e1]; field_simp; rw [hS2]; ring

/-- `L = -b - A(b)` as long as the segment stays in the range of the angles. -/
theorem L_eq (T : TrigLib) (h : Two a b c X Y) (hv : TriDots (X + Y - 1) X Y)
    (hs : ∀ τ ∈ Set.uIcc (X + Y - 1) t, TriDots τ X Y) :
    ang t X Y - ang (X + Y - 1) X Y = -sgnAng t X Y - Ar (rr X Y) (sgnAng t X Y) := by
  have b0 : sgnAng (X + Y - 1) X Y = 0 := by
    rw [T.sgnArctan _ _ _ hv]; unfold rdot; ring_nf; simp
  have hd : ∀ τ, TriDots τ X Y → HasDerivAt
      (fun τ => ang τ X Y + sgnAng τ X Y + Ar (rr X Y) (sgnAng τ X Y)) 0 τ := by
    intro τ hτ
    have d1 := T.angDeriv₁ τ X Y hτ
    have d2 := T.sgnDeriv (fun x => x) (fun _ => X) (fun _ => Y) 1 0 0 τ (hasDerivAt_id τ)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) hτ
    have d3 := (Ar_deriv (rr X Y) (sgnAng τ X Y)).comp τ d2
    refine ((d1.add d2).add d3).congr_deriv ?_
    rw [(rho_facts T h hτ).2.1]
    have hF : 0 < √(gramD τ X Y) := sqrt_pos.2 hτ.pos
    have h1 : 0 < 1 + τ := by linarith [hτ.lo₁]
    have h2 : 0 < 1 + τ + X + Y := by linarith [h.W0]
    field_simp
    ring
  have key : ang (X + Y - 1) X Y + sgnAng (X + Y - 1) X Y + Ar (rr X Y) (sgnAng (X + Y - 1) X Y)
      = ang t X Y + sgnAng t X Y + Ar (rr X Y) (sgnAng t X Y) := by
    rcases le_total (X + Y - 1) t with hle | hle
    · exact const_of_deriv_zero hle (fun x hx => hd x (hs x (by rwa [Set.uIcc_of_le hle])))
    · exact (const_of_deriv_zero hle (fun x hx => hd x (hs x (by rwa [Set.uIcc_of_ge hle])))).symm
  rw [b0, Ar_zero] at key
  linarith

theorem tri_v (h : Two a b c X Y) : TriDots (X + Y - 1) X Y :=
  tri_of h (by linarith [h.v0]) (by linarith [h.v1])
    (by have := gram_above h le_rfl (by linarith [h.v1]); linarith)

theorem tri_above (h : Two a b c X Y) (h2 : t ≤ 0.63) :
    ∀ τ ∈ Set.Icc (X + Y - 1) t, TriDots τ X Y := fun τ hτ =>
  tri_of h (by linarith [h.v0, hτ.1]) (hτ.2.trans h2)
    (by have := gram_above h hτ.1 (hτ.2.trans h2); linarith)

theorem tri_below (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht : TriDots t X Y) :
    ∀ τ ∈ Set.Icc t (X + Y - 1), TriDots τ X Y := fun τ hτ =>
  tri_of h (by linarith [ht.lo₁, hτ.1]) (by linarith [h.v1, hτ.2]) (by
    have hp := ht.pos
    rw [gram_eq] at hp ⊢
    have hH := h.H0
    have e1 : 2 * (1 + t) * ((1 - X) * (1 - Y)) ≤ 2 * (1 + τ) * ((1 - X) * (1 - Y)) := by
      gcongr; exact hτ.1
    have e2 : (τ - (X + Y - 1)) ^ 2 ≤ (t - (X + Y - 1)) ^ 2 := by nlinarith [hτ.1, hτ.2]
    linarith)

/-! ### `F₀` -/
theorem F0_sq (X Y : ℝ) : gramD (X + Y - 1) X Y = 2 * (X + Y) * ((1 - X) * (1 - Y)) := by
  unfold gramD; ring
theorem F0_bounds (h : Two a b c X Y) :
    0.707 - 0.61 * (X + Y - 1) ≤ √(gramD (X + Y - 1) X Y) ∧ √(gramD (X + Y - 1) X Y) ≤ 0.7072 := by
  have h0 := h.v0; have h1 := h.v1
  have d1 := h.d2
  have d3 : ((b + c) / 2) ^ 2 ≤ (X + Y - 1) ^ 2 := by
    have := h.vy; have := h.h₂; have := h.h₃; gcongr
  have d4 : ((b + c) / 2) ^ 2 ≤ (0.26 - (X + Y - 1)) ^ 2 := by
    have := h.yv; have := h.h₂; have := h.h₃; gcongr
  have e : gramD (X + Y - 1) X Y = (1 + (X + Y - 1)) * ((1 - (X + Y - 1)) ^ 2 - (Y - X) ^ 2) / 2 := by
    unfold gramD; ring
  rw [e]
  have a1 := d1.trans d3
  have a2 := d1.trans d4
  have a0 := sq_nonneg (Y - X)
  generalize X + Y - 1 = v at *
  generalize (Y - X) ^ 2 = d at *
  constructor
  · apply le_sqrt_of_sq_le
    have m1 : (1 + v) * d ≤ (1 + v) * (0.26 * v * 0.5) := by
      gcongr
      rcases le_total v 0.13 with hv | hv <;> nlinarith
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  · rw [sqrt_le_left (by norm_num)]
    nlinarith [mul_nonneg h0 a0, mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

/-- `t - v + F₀ L = H (1 - cos L) + F₀ (L - sin L)`, the cosine rule. -/
theorem cos_rule (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) :
    t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * (ang t X Y - ang (X + Y - 1) X Y)
      = (1 - X) * (1 - Y) * (1 - cos (ang t X Y - ang (X + Y - 1) X Y))
        + √(gramD (X + Y - 1) X Y) * ((ang t X Y - ang (X + Y - 1) X Y)
            - sin (ang t X Y - ang (X + Y - 1) X Y)) := by
  have hv := tri_v h
  have hx : 0 < √(1 - X ^ 2) := sqrt_pos.2 (by nlinarith [h.X0, h.X1])
  have hy : 0 < √(1 - Y ^ 2) := sqrt_pos.2 (by nlinarith [h.Y0, h.Y1])
  have c1 := T.cosAng t X Y ht
  have c0 := T.cosAng _ X Y hv
  have s0 := T.sinAng _ X Y hv
  have e : ang t X Y = ang (X + Y - 1) X Y + (ang t X Y - ang (X + Y - 1) X Y) := by ring
  generalize ang t X Y - ang (X + Y - 1) X Y = L at *
  rw [e, cos_add, c0, s0] at c1
  field_simp at c1
  linear_combination -c1

theorem Two.r2 (h : Two a b c X Y) :
    0 < rr X Y ∧ rr X Y ^ 2 = (1 - X) * (1 - Y) / (2 * (X + Y)) ∧ rr X Y ^ 2 ≤ 1 / 8 ∧
    √(gramD (X + Y - 1) X Y) = 2 * (X + Y) * rr X Y := by
  have hW := h.W0
  have hH := h.H0
  have hr : 0 < rr X Y := by unfold rr; positivity
  have hr2 : rr X Y ^ 2 = (1 - X) * (1 - Y) / (2 * (X + Y)) := by unfold rr; exact sq_sqrt (by positivity)
  refine ⟨hr, hr2, ?_, ?_⟩
  · rw [hr2, div_le_iff₀ (by positivity)]
    have := @Two.H3 X Y; have := h.v0; have := h.v1; nlinarith
  · rw [sqrt_eq_iff_mul_self_eq (by rw [F0_sq]; positivity) (by positivity), F0_sq]
    have : 2 * (X + Y) * rr X Y * (2 * (X + Y) * rr X Y) = 4 * (X + Y) ^ 2 * rr X Y ^ 2 := by ring
    rw [this, hr2]; field_simp; ring

/-- (S7) -/
theorem S7 (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) :
    (t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * (ang t X Y - ang (X + Y - 1) X Y))
        / √(gramD (X + Y - 1) X Y)
      = rr X Y * (1 - cos (ang t X Y - ang (X + Y - 1) X Y))
        + (ang t X Y - ang (X + Y - 1) X Y) - sin (ang t X Y - ang (X + Y - 1) X Y) := by
  obtain ⟨hr, hr2, -, hF⟩ := h.r2
  have hW := h.W0
  rw [cos_rule T h ht, hF]
  have e : (1 - X) * (1 - Y) = 2 * (X + Y) * rr X Y ^ 2 := by rw [hr2]; field_simp
  rw [e]; field_simp; ring

/-- `sin² b` -/
theorem sin_sq (T : TrigLib) (ht : TriDots t X Y) :
    sin (sgnAng t X Y) ^ 2 * (2 * (1 + t) * ((1 - X) * (1 - Y))) = (t - (X + Y - 1)) ^ 2 := by
  have hp : 0 < 2 * (1 + t) * (1 - X) * (1 - Y) := by
    have := ht.lo₁; have := ht.hi₂; have := ht.hi₃
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 1 - X := by linarith
    have h3 : 0 < 1 - Y := by linarith
    positivity
  rw [(T.sinSgn t X Y ht).1, div_pow, sq_sqrt hp.le]
  rw [show 2 * (1 + t) * ((1 - X) * (1 - Y)) = 2 * (1 + t) * (1 - X) * (1 - Y) by ring,
    div_mul_cancel₀ _ hp.ne']
  unfold rdot; ring

theorem le_of_sin_sq {s κ : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ π / 2) (hκ : 0 ≤ κ) (hk : κ ≤ 1)
    (h : sin s ^ 2 < (κ - κ ^ 3 / 6) ^ 2) : s ≤ κ := by
  by_contra hlt; push Not at hlt
  have h2 : sin κ ≤ sin s := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 hlt.le
  have h3 := sin_ge_sub_cube hκ
  have h4 : 0 ≤ κ - κ ^ 3 / 6 := by nlinarith [mul_nonneg hκ (sq_nonneg κ)]
  have : (κ - κ ^ 3 / 6) ^ 2 ≤ sin s ^ 2 := by gcongr; linarith
  linarith
end
end KeplerHand.Supported

/-! The same names under `KeplerHand.Ch3B`, as Chapter 8 calls them. -/
namespace KeplerHand.Ch3B
export KeplerHand.Supported (TrigLib Two two_of_lifts contact_free_le gram_eq le_of_deriv_nonneg
  tri_of tri_v tri_above tri_below)
end KeplerHand.Ch3B
