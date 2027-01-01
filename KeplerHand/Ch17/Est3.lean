module

public import KeplerHand.Ch17.Sec3

/-! Chapter 17, Section 3 of `PureLift.tex`: signs of the derivatives of the angles and the
bounds on the chord and on ray `A`. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set

variable {l X Y : ℝ}

/-! ### Elementary bounds on `A, B, C, J` -/

theorem Jf_pos (h : Dom l X Y) : 0 < Jf l X Y :=
  div_pos (by linarith [h.l1]) (by linarith [t1_pos h])
theorem Cf_pos (h : Dom l X Y) : 0 < Cf l X Y :=
  div_pos (by nlinarith [h.l0, h.X1]) (by linarith [pp_pos h])

/-- `C - J = λ (Y - X t)/(1 - t²) ≥ 0` -/
theorem CJ_nonneg (h : Dom l X Y) : Jf l X Y ≤ Cf l X Y := by
  have p := pp_pos h; have q := t1_pos h
  have e : Cf l X Y - Jf l X Y = l * (Y - X * tl l X Y) / (pp l X Y * (1 + tl l X Y)) := by
    unfold Cf Jf; rw [pp_eq] at *; field_simp; unfold tl; ring
  have : 0 ≤ Y - X * tl l X Y := by nlinarith [t_hi h, h.X0, h.X1, h.Y0]
  have := div_nonneg (mul_nonneg h.l0 this) (mul_pos p q).le
  linarith

/-- `λ/(1+t) - λ/p < .25` -/
theorem ratio_lt (h : Dom l X Y) : l / (1 + tl l X Y) - l / pp l X Y < 25 / 100 := by
  have p := pp_pos h; have q := t1_pos h
  have h1 := t_lo h; have h2 := t_hi h; have h3 := h.l0; have h4 := h.l1
  rw [div_sub_div _ _ q.ne' p.ne', div_lt_iff₀ (mul_pos q p)]
  rw [pp_eq] at *
  rcases le_total 0 (tl l X Y) with ht | ht
  · nlinarith [mul_nonneg h3 ht]
  · nlinarith [mul_nonneg (sub_nonneg.2 h4) (neg_nonneg.2 ht)]

/-- `J/(1+t) ≤ 1/(2(1+K))` by `1 + t ≥ 1 + K - λ` -/
theorem J_ratio (h : Dom l X Y) : Jf l X Y / (1 + tl l X Y) ≤ 1 / (2 * (38 / 27)) := by
  have q := t1_pos h
  unfold Jf; rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 := t_lo h
  have : (38 / 27 - l) ^ 2 ≤ (1 + tl l X Y) ^ 2 := pow_le_pow_left₀ (by linarith [h.l1]) h1 2
  nlinarith [sq_nonneg l]

theorem A_num (h : Dom l X Y) : 1 / 2 - 11 / 27 + l / 2 ≤ X - 11 / 27 + l * (1 - X) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h.X0) (by linarith [h.l1] : 0 ≤ 1 - l)]
theorem B_num (h : Dom l X Y) : 1 / 2 + 11 / 27 - 5 / 2 * l ≤ X + 11 / 27 - l * (3 - X) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h.X0) (by linarith [h.l0] : 0 ≤ 1 + l)]

theorem A_ov (h : Dom l X Y) : 2 * (1 / 2 - 11 / 27) + l ≤ Af l X Y / (1 - Y) := by
  have a := A_num h; have hl := h.l0
  have y : 0 < 1 - Y := by linarith [h.Y1]
  unfold Af; rw [div_div, le_div_iff₀ (by positivity)]
  have : (1 - Y) ^ 2 ≤ 1 / 4 := by nlinarith [h.Y0, h.Y1]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * (1 / 2 - 11 / 27) + l) (sub_nonneg.2 this)]
theorem B_ov (h : Dom l X Y) : 17 / 100 - 556 / 1000 * l ≤ Bf l X Y / (1 + Y) := by
  have b := B_num h; have hl := h.l0
  have y : 0 < 1 + Y := by linarith [h.Y0]
  have h1 : 9 / 4 ≤ (1 + Y) ^ 2 := by nlinarith [h.Y0]
  have h2 : (1 + Y) ^ 2 ≤ (163 / 100) ^ 2 := by nlinarith [h.Y0, h.Y1]
  unfold Bf; rw [div_div, le_div_iff₀ (by positivity)]
  rcases le_total 0 (17 / 100 - 556 / 1000 * l) with k | k
  · nlinarith [mul_nonneg k (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg (neg_nonneg.2 k) (sub_nonneg.2 h1)]

/-- for `Y ≤ X` -/
theorem C_le_half (h : Dom l X Y) (hY : Y ≤ X) : Cf l X Y ≤ 1 / 2 := by
  unfold Cf; rw [div_le_iff₀ (by linarith [pp_pos h])]
  unfold pp; nlinarith [mul_nonneg h.l0 (sub_nonneg.2 hY)]
/-- on `X = .5` -/
theorem line_p (h : Dom l (1 / 2) Y) : 592 / 1000 + 87 / 100 * l ≤ pp l (1 / 2) Y := by
  unfold pp; nlinarith [mul_nonneg h.l0 (sub_nonneg.2 h.Y1)]
theorem line_C (h : Dom l (1 / 2) Y) : Cf l (1 / 2) Y ≤ 54 / 100 := by
  have a : Cf l (1 / 2) Y ≤ (16 / 27 + l) / (2 * (16 / 27 + 87 / 100 * l)) := by
    unfold Cf; apply div_le_div₀ (by linarith [h.l0]) (by linarith) (by linarith [h.l0])
    unfold pp; nlinarith [mul_nonneg h.l0 (sub_nonneg.2 h.Y1)]
  refine a.trans ?_
  rw [div_le_iff₀ (by linarith [h.l0])]; linarith [h.l1]

/-- `N' ≤ -.355 - .088 λ + .54 λ/(.592 + .74 λ)` -/
theorem N1_le (h : Dom l X Y) (hC : Cf l X Y ≤ 54 / 100) :
    N1 l X Y ≤ -(355 / 1000) - 88 / 1000 * l + 54 / 100 * l / (592 / 1000 + 74 / 100 * l) := by
  have a := A_ov h; have b := B_ov h; have hl := h.l0
  have j := mul_le_mul_of_nonneg_left (J_ratio h) hl
  have p := pp_pos h
  have c1 : l * Cf l X Y / pp l X Y ≤ 54 / 100 * l / (592 / 1000 + 74 / 100 * l) := by
    apply div_le_div₀ (by positivity) _ (by positivity) (p_lo h)
    nlinarith
  have e : N1 l X Y = -(Af l X Y / (1 - Y)) - Bf l X Y / (1 + Y) + l * Cf l X Y / pp l X Y
      + l * (Jf l X Y / (1 + tl l X Y)) := by unfold N1; ring
  rw [e]; norm_num at *; linarith
theorem N1_le' (h : Dom l X Y) (hC : Cf l X Y ≤ 54 / 100) :
    N1 l X Y < 0 ∧ N1 l X Y ≤ -(355 / 1000) + 83 / 100 * l := by
  have k := N1_le h hC
  have hl := h.l0; have hl1 := h.l1
  have q : 0 < 592 / 1000 + 74 / 100 * l := by linarith
  have k1 : 54 / 100 * l / (592 / 1000 + 74 / 100 * l) < 355 / 1000 + 88 / 1000 * l := by
    rw [div_lt_iff₀ q]; nlinarith [mul_nonneg hl (sub_nonneg.2 hl1)]
  have k2 : 54 / 100 * l / (592 / 1000 + 74 / 100 * l) ≤ (54 / 100 * l) / (592 / 1000) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  constructor
  · linarith
  · refine k.trans ?_
    have : 54 / 100 * l / (592 / 1000) = 54 / 100 / (592 / 1000) * l := by ring
    rw [this] at k2; norm_num at k2 ⊢; linarith

/-! ### `N` at `Y = .5` as a function of `X`, and the bound for positive `N` -/

theorem tl_dX (l X Y : ℝ) : HasDerivAt (fun X => tl l X Y) l X := by
  refine HasDerivAt.congr_deriv (f := fun X => tl l X Y)
    ((((hasDerivAt_id X).const_sub 2).sub_const Y |>.const_mul l).const_sub (11 / 27)) ?_
  ring
/-- `N_X = (λ - Y)/(1 - Y²) + λ ((C - 1)/p + J/(1+t))` -/
theorem N_dX (h : Dom l X Y) : HasDerivAt (fun X => Nf l X Y)
    ((l - Y) / (1 - Y ^ 2) + l * ((Cf l X Y - 1) / pp l X Y + Jf l X Y / (1 + tl l X Y))) X := by
  have p := (pp_pos h).ne'; have q := (t1_pos h).ne'
  have a : 1 - Y ≠ 0 := by linarith [h.Y1]
  have b : 1 + Y ≠ 0 := by linarith [h.Y0]
  have c : 1 - Y ^ 2 ≠ 0 := by have := mul_ne_zero a b; intro h; apply this; linarith
  have x := hasDerivAt_id X
  have dA : HasDerivAt (fun X => Af l X Y) ((1 - l) / (2 * (1 - Y))) X :=
    (((x.sub_const (11 / 27)).add ((x.const_sub 1).const_mul l)).div_const _).congr_deriv (by ring)
  have dB : HasDerivAt (fun X => Bf l X Y) ((1 + l) / (2 * (1 + Y))) X :=
    (((x.add_const (11 / 27)).sub ((x.const_sub 3).const_mul l)).div_const _).congr_deriv (by ring)
  have dp : HasDerivAt (fun X => pp l X Y) (-l) X := by
    have := (tl_dX l X Y).const_sub 1
    simpa only [← pp_eq] using this
  have dC : HasDerivAt (fun X => Cf l X Y) (l * (Cf l X Y - 1) / pp l X Y) X := by
    refine HasDerivAt.congr_deriv (f := fun X => Cf l X Y)
      ((((x.const_sub 1).const_mul (2 * l)).const_add (16 / 27)).div (dp.const_mul 2)
        (mul_ne_zero two_ne_zero p)) ?_
    unfold Cf; simp; field_simp; ring
  have dJ : HasDerivAt (fun X => Jf l X Y) (-(l * Jf l X Y / (1 + tl l X Y))) X := by
    refine HasDerivAt.congr_deriv (f := fun X => Jf l X Y)
      ((hasDerivAt_const X (38 / 27 - 2 * l)).div (((tl_dX l X Y).const_add 1).const_mul 2)
        (mul_ne_zero two_ne_zero q)) ?_
    unfold Jf; field_simp; ring
  refine (((dA.neg.add dB).add dC).sub dJ).congr_deriv ?_
  have : -((1 - l) / (2 * (1 - Y))) + (1 + l) / (2 * (1 + Y)) = (l - Y) / (1 - Y ^ 2) := by
    rw [eq_div_iff c]; field_simp; ring
  rw [this]; ring

/-- `N` at `X = Y = .5` -/
theorem N_base_eq {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) : Nf l (1 / 2) (1 / 2) =
    -(1 / 2) + 11 / 27 + (1 / 2 + 11 / 27) / 3 - 4 * l / 3 + l / (2 * (38 / 27 - l)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = 38 / 27 - m := ⟨38 / 27 - l, by ring⟩
  have h2 : m ≠ 0 := by intro h; linarith
  have h1 : 2 - m ≠ 0 := by intro h; linarith
  unfold Nf Af Bf Cf Jf pp tl
  rw [show 1 + (11 / 27 - (38 / 27 - m) * (2 - 1 / 2 - 1 / 2)) = m by ring,
    show 16 / 27 + (38 / 27 - m) * (2 - 1 / 2 - 1 / 2) = 2 - m by ring,
    show 38 / 27 - (38 / 27 - m) = m by ring]
  field_simp; ring
/-- at `X = Y = .5`, `N` decreases in `λ`: its derivative is `-4/3 + (1+K)/(2(1+K-λ)²) < 0` -/
theorem N_base_anti : StrictAntiOn (fun l => Nf l (1 / 2) (1 / 2)) (Icc 0 (3 / 5)) := by
  have d : ∀ x ∈ Icc (0 : ℝ) (3 / 5), HasDerivAt
      (fun l : ℝ => -(1 / 2) + 11 / 27 + (1 / 2 + 11 / 27) / 3 - 4 * l / 3 + l / (2 * (38 / 27 - l)))
      (-(4 / 3) + (38 / 27) / (2 * (38 / 27 - x) ^ 2)) x := by
    intro x hx
    have m : 38 / 27 - x ≠ 0 := by have := hx.2; intro h; linarith
    refine ((((hasDerivAt_id x).const_mul 4).div_const 3).const_sub _ |>.add
      ((hasDerivAt_id x).div (((hasDerivAt_id x).const_sub (38 / 27)).const_mul 2)
        (mul_ne_zero two_ne_zero m))).congr_deriv ?_
    simp only [id]; field_simp; ring
  have a := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) (3 / 5))
    (fun x hx => (d x hx).continuousAt.continuousWithinAt) (fun x hx => by
      have hx := interior_subset hx
      rw [(d x hx).deriv]
      have m : 38 / 27 - 3 / 5 ≤ 38 / 27 - x := by linarith [hx.2]
      have : (38 / 27) / (2 * (38 / 27 - x) ^ 2) < 4 / 3 := by
        rw [div_lt_iff₀ (by have : 0 < 38 / 27 - x := by linarith
                            positivity)]
        nlinarith
      linarith)
  intro x hx y hy h
  simp only [N_base_eq hx.1 hx.2, N_base_eq hy.1 hy.2]
  exact a hx hy h
/-- negative at `.25`, below `-.18` at `.5` -/
theorem N_base_vals : Nf (1 / 4) (1 / 2) (1 / 2) < 0 ∧ Nf (1 / 2) (1 / 2) (1 / 2) < -(18 / 100) := by
  rw [N_base_eq (by norm_num) (by norm_num), N_base_eq (by norm_num) (by norm_num)]
  constructor <;> norm_num

/-- the two regions: `Y ≤ X` and the line `X = .5` -/
theorem N_facts (h : Dom l X Y) (hr : Y ≤ X ∨ X = 1 / 2) :
    (0 < Nf l X Y → l < 1 / 4) ∧ (l ≤ 1 / 2 → Nf l X Y ≤ Nf l (1 / 2) (1 / 2)) ∧
    (l ≤ 1 / 4 → Nf l X Y ≤ 21 / 100 - 9 / 10 * l) := by
  have hl := h.l0; have hl1 := h.l1
  -- first decrease `Y` to `.5`, where `N' < 0`
  have s1 : Nf l X Y ≤ Nf l X (1 / 2) := by
    refine anti_of (fun y hy => Nf_dY ⟨hl, hl1, h.X0, h.X1, hy.1, hy.2.trans h.Y1⟩) (fun y hy => ?_) h.Y0
    have d : Dom l X y := ⟨hl, hl1, h.X0, h.X1, hy.1, hy.2.trans h.Y1⟩
    refine (N1_le' d ?_).1.le
    rcases hr with hr | rfl
    · linarith [C_le_half d (hy.2.trans hr)]
    · exact line_C d
  -- then decrease `X` to `.5`
  have dX : ∀ x ∈ Icc (1 / 2) X, Dom l x (1 / 2) := fun x hx =>
    ⟨hl, hl1, hx.1, hx.2.trans h.X1, le_rfl, by norm_num⟩
  have paren : ∀ x ∈ Icc (1 / 2) X,
      l * ((Cf l x (1 / 2) - 1) / pp l x (1 / 2) + Jf l x (1 / 2) / (1 + tl l x (1 / 2))) ≤ 0 := by
    intro x hx
    have d := dX x hx
    refine mul_nonpos_of_nonneg_of_nonpos hl ?_
    have c := C_le_half d hx.1
    have j := J_ratio d
    have p := p_hi d
    have p0 := pp_pos d
    generalize Cf l x (1 / 2) = c1 at *
    generalize pp l x (1 / 2) = p1 at *
    generalize Jf l x (1 / 2) / (1 + tl l x (1 / 2)) = j1 at *
    have : (c1 - 1) / p1 ≤ -(46 / 100) / (1193 / 1000) := by
      rw [div_le_div_iff₀ p0 (by norm_num)]; linarith
    norm_num at this j ⊢; linarith
  have s2 : l ≤ 1 / 2 → Nf l X (1 / 2) ≤ Nf l (1 / 2) (1 / 2) := by
    intro h2
    exact anti_of (g := fun x => Nf l x (1 / 2))
      (g' := fun x => (l - 1 / 2) / (1 - (1 / 2 : ℝ) ^ 2)
        + l * ((Cf l x (1 / 2) - 1) / pp l x (1 / 2) + Jf l x (1 / 2) / (1 + tl l x (1 / 2))))
      (a := 1 / 2) (b := X) (fun x hx => N_dX (dX x hx)) (fun x hx => by
        have := paren x hx
        have : (l - 1 / 2) / (1 - (1 / 2 : ℝ) ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
        linarith) h.X0
  -- `N_X ≤ .134` always
  have s3 : Nf l X (1 / 2) - 134 / 1000 * X ≤ Nf l (1 / 2) (1 / 2) - 134 / 1000 * (1 / 2) := by
    have key := anti_of (g := fun x => Nf l x (1 / 2) - 134 / 1000 * x)
      (g' := fun x => (l - 1 / 2) / (1 - (1 / 2 : ℝ) ^ 2)
        + l * ((Cf l x (1 / 2) - 1) / pp l x (1 / 2) + Jf l x (1 / 2) / (1 + tl l x (1 / 2))) - 134 / 1000)
      (a := 1 / 2) (b := X)
      (fun x hx => ((N_dX (dX x hx)).sub ((hasDerivAt_id x).const_mul (134 / 1000))).congr_deriv (by ring))
      (fun x hx => by
        have := paren x hx
        have : (l - 1 / 2) / (1 - (1 / 2 : ℝ) ^ 2) ≤ 134 / 1000 := by
          rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
        linarith) h.X0
    exact key
  have b := (N_base_eq hl hl1).le
  have hneg : 1 / 4 ≤ l → Nf l X Y ≤ 0 := by
    intro h4
    obtain ⟨v1, v2⟩ := N_base_vals
    rcases le_total l (1 / 2) with h2 | h2
    · have := N_base_anti.antitoneOn (a := 1 / 4) (b := l) ⟨by norm_num, by norm_num⟩ ⟨hl, hl1⟩ h4
      have := s2 h2
      linarith
    · have := N_base_anti.antitoneOn (a := 1 / 2) (b := l) ⟨by norm_num, by norm_num⟩ ⟨hl, hl1⟩ h2
      have := h.X1
      linarith
  refine ⟨fun hp => ?_, fun h2 => s1.trans (s2 h2), fun h4 => ?_⟩
  · by_contra hc
    exact absurd (hneg (not_lt.1 hc)) (not_le.2 hp)
  · have : l / (2 * (38 / 27 - l)) ≤ 1 / (2 * (38 / 27 - 1 / 4)) * l := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left hl (by norm_num) (by linarith)
    have := s2 (by linarith)
    norm_num at *; linarith

theorem N_le (h : Dom l X Y) (hr : Y ≤ X ∨ X = 1 / 2) : Nf l X Y ≤ 21 / 100 := by
  rcases le_or_gt (Nf l X Y) 0 with k | k
  · linarith
  · have := (N_facts h hr).2.2 ((N_facts h hr).1 k).le; linarith [h.l0]

/-! ### The signs -/

/-- `α₂'' < 0` on the two regions, from `N' + H N < 0` -/
theorem al2_2 (h : Dom l X Y) (hr : Y ≤ X ∨ X = 1 / 2) : N1 l X Y + Hf l X Y * Nf l X Y < 0 := by
  have hC : Cf l X Y ≤ 54 / 100 := by
    rcases hr with hr | rfl
    · linarith [C_le_half h hr]
    · exact line_C h
  obtain ⟨n0, n1⟩ := N1_le' h hC
  have H0 := H_gt h
  rcases le_or_gt (Nf l X Y) 0 with k | k
  · nlinarith
  · have hl := (N_facts h hr).1 k
    have k2 := (N_facts h hr).2.2 hl.le
    have H1 : Hf l X Y < 135 / 100 := by
      rcases hr with hr | rfl
      · exact H_lt' h hr hl.le
      · linarith [line_H' h hl.le]
    have := mul_le_mul_of_nonneg_right H1.le k.le
    linarith [h.l0]

/-- `(Z (C+J))' > 0`, so `α₃'' < 0` -/
theorem al3_2 (h : Dom l X Y) : 0 < CJ1 l X Y + Hf l X Y * (Cf l X Y + Jf l X Y) := by
  have j := Jf_pos h; have c := CJ_nonneg h; have r := ratio_lt h; have H0 := H_gt h
  have p := pp_pos h; have q := t1_pos h
  have e : CJ1 l X Y = Cf l X Y * (l / pp l X Y) - Jf l X Y * (l / (1 + tl l X Y)) := by
    unfold CJ1; ring
  have a : 0 ≤ l / pp l X Y := div_nonneg h.l0 p.le
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 c) (add_nonneg a (by linarith : 0 ≤ Hf l X Y)),
    mul_pos j (by linarith : 0 < 2 * Hf l X Y + l / pp l X Y - l / (1 + tl l X Y))]

/-- for a reciprocal `U` with `u = U'/U`: `2u² + 2Hu + 3H² + β > 0` -/
theorem recip_pos (h : Dom l X Y) (u : ℝ) :
    0 < 2 * u ^ 2 + 2 * Hf l X Y * u + 3 * Hf l X Y ^ 2 + be l X Y := by
  have := be_pos h; nlinarith [sq_nonneg (u + Hf l X Y), sq_nonneg u, sq_nonneg (Hf l X Y)]
/-- `(Z (C+J))'' > 0`, so `α₃''' < 0` -/
theorem al3_3 (h : Dom l X Y) : 0 < CJ2 l X Y + 2 * Hf l X Y * CJ1 l X Y
    + (3 * Hf l X Y ^ 2 + be l X Y) * (Cf l X Y + Jf l X Y) := by
  have e : CJ2 l X Y + 2 * Hf l X Y * CJ1 l X Y + (3 * Hf l X Y ^ 2 + be l X Y) * (Cf l X Y + Jf l X Y) =
      Cf l X Y * (2 * (l / pp l X Y) ^ 2 + 2 * Hf l X Y * (l / pp l X Y) + 3 * Hf l X Y ^ 2 + be l X Y) +
      Jf l X Y * (2 * (-(l / (1 + tl l X Y))) ^ 2 + 2 * Hf l X Y * (-(l / (1 + tl l X Y)))
        + 3 * Hf l X Y ^ 2 + be l X Y) := by
    unfold CJ2 CJ1
    generalize 1 + tl l X Y = q
    generalize pp l X Y = p
    ring
  rw [e]
  exact add_pos (mul_pos (Cf_pos h) (recip_pos h _)) (mul_pos (Jf_pos h) (recip_pos h _))

/-! On `X = .5`. -/

/-- the combined estimate, by monotonicity in `Y` -/
theorem line_comb (h : Dom l (1 / 2) Y) (hl : l ≤ 1 / 4) :
    2 * (1 / 2 - 11 / 27) + l + (1 / 2 + 11 / 27 - 5 / 2 * l) / (9 / 2) ≤
      Af l (1 / 2) Y / (1 - Y) + Bf l (1 / 2) Y / (1 + Y) := by
  have d : ∀ y ∈ Icc (1 / 2) Y, Dom l (1 / 2) y := fun y hy =>
    ⟨h.l0, h.l1, h.X0, h.X1, hy.1, hy.2.trans h.Y1⟩
  have := mono_of (g := fun Y => Af l (1 / 2) Y / (1 - Y) + Bf l (1 / 2) Y / (1 + Y))
    (fun y hy => (ovA_dY (d y hy)).add (ovB_dY (d y hy))) (fun y hy => ?_) h.Y0
  · refine le_trans (le_of_eq ?_) this
    unfold Af Bf; ring
  · have hd := d y hy
    have y0 := hd.Y0; have y1 := hd.Y1; have l0 := hd.l0
    have a : 8 * (1 / 2 - 11 / 27 + l / 2) ≤ 2 * Af l (1 / 2) y / (1 - y) ^ 2 := by
      have q : 0 < 1 - y := by linarith
      have q3 : (1 - y) ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ q.le (by linarith) 3
      have e : 2 * Af l (1 / 2) y / (1 - y) ^ 2 = (1 / 2 - 11 / 27 + l / 2) / (1 - y) ^ 3 := by
        unfold Af; field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - 11 / 27 + l / 2) (sub_nonneg.2 q3)]
    have b : 2 * Bf l (1 / 2) y / (1 + y) ^ 2 ≤ (1 / 2 + 11 / 27) / (3 / 2) ^ 3 := by
      have q : 0 < 1 + y := by linarith
      have e : 2 * Bf l (1 / 2) y / (1 + y) ^ 2 = (1 / 2 + 11 / 27 - 5 / 2 * l) / (1 + y) ^ 3 := by
        unfold Bf; field_simp; ring
      rw [e]
      exact div_le_div₀ (by norm_num) (by linarith) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
    norm_num at a b ⊢; linarith

/-- `N' ≤ -.386 + .83 λ` for `λ ≤ .25` -/
theorem line_N1 (h : Dom l (1 / 2) Y) (hl : l ≤ 1 / 4) :
    N1 l (1 / 2) Y ≤ -(386 / 1000) + 83 / 100 * l := by
  have a := line_comb h hl; have l0 := h.l0
  have j := mul_le_mul_of_nonneg_left (J_ratio h) l0
  have p := pp_pos h
  have c1 : l * Cf l (1 / 2) Y / pp l (1 / 2) Y ≤ 54 / 100 * l / (592 / 1000) := by
    apply div_le_div₀ (by positivity) _ (by norm_num) (by linarith [p_lo h])
    nlinarith [line_C h]
  have e : N1 l (1 / 2) Y = -(Af l (1 / 2) Y / (1 - Y) + Bf l (1 / 2) Y / (1 + Y))
      + l * Cf l (1 / 2) Y / pp l (1 / 2) Y + l * (Jf l (1 / 2) Y / (1 + tl l (1 / 2) Y)) := by
    unfold N1; ring
  rw [e]; norm_num at *; linarith

/-- `N'' ≤ -8(.5-K) - 4λ + (.5+K)/1.5³ + 1.08 λ²/(.592 + .87 λ)² < -.47` -/
theorem line_N2 (h : Dom l (1 / 2) Y) : N2' l (1 / 2) Y ≤
      -(8 * (1 / 2 - 11 / 27)) - 4 * l + (1 / 2 + 11 / 27) / (3 / 2) ^ 3
        + 108 / 100 * l ^ 2 / (592 / 1000 + 87 / 100 * l) ^ 2 ∧
    -(8 * (1 / 2 - 11 / 27)) - 4 * l + (1 / 2 + 11 / 27) / (3 / 2) ^ 3
        + 108 / 100 * l ^ 2 / (592 / 1000 + 87 / 100 * l) ^ 2 < -(47 / 100) := by
  have y0 := h.Y0; have y1 := h.Y1; have l0 := h.l0; have l1 := h.l1
  constructor
  · have a : 8 * (1 / 2 - 11 / 27 + l / 2) ≤ 2 * Af l (1 / 2) Y / (1 - Y) ^ 2 := by
      have q : 0 < 1 - Y := by linarith
      have q3 : (1 - Y) ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ q.le (by linarith) 3
      have e : 2 * Af l (1 / 2) Y / (1 - Y) ^ 2 = (1 / 2 - 11 / 27 + l / 2) / (1 - Y) ^ 3 := by
        unfold Af; field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - 11 / 27 + l / 2) (sub_nonneg.2 q3)]
    have b : 2 * Bf l (1 / 2) Y / (1 + Y) ^ 2 ≤ (1 / 2 + 11 / 27) / (3 / 2) ^ 3 := by
      have e : 2 * Bf l (1 / 2) Y / (1 + Y) ^ 2 = (1 / 2 + 11 / 27 - 5 / 2 * l) / (1 + Y) ^ 3 := by
        have q : 0 < 1 + Y := by linarith
        unfold Bf; field_simp; ring
      rw [e]
      exact div_le_div₀ (by norm_num) (by linarith) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
    have c : 2 * l ^ 2 * Cf l (1 / 2) Y / pp l (1 / 2) Y ^ 2 ≤
        108 / 100 * l ^ 2 / (592 / 1000 + 87 / 100 * l) ^ 2 := by
      apply div_le_div₀ (by positivity) _ (by positivity)
        (pow_le_pow_left₀ (by positivity) (line_p h) 2)
      nlinarith [mul_le_mul_of_nonneg_left (line_C h) (sq_nonneg l)]
    have j : 0 ≤ 2 * l ^ 2 * Jf l (1 / 2) Y / (1 + tl l (1 / 2) Y) ^ 2 := by
      have := Jf_pos h; positivity
    unfold N2'; linarith
  · have : 108 / 100 * l ^ 2 / (592 / 1000 + 87 / 100 * l) ^ 2 ≤ 4 * l := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg l0 (sub_nonneg.2 l1), mul_nonneg l0 l0, mul_nonneg (mul_nonneg l0 l0) l0]
    norm_num at *; linarith

/-- `α₂''' < 0` on `X = .5` -/
theorem line_al2_3 (h : Dom l (1 / 2) Y) : N2' l (1 / 2) Y + 2 * Hf l (1 / 2) Y * N1 l (1 / 2) Y
    + (3 * Hf l (1 / 2) Y ^ 2 + be l (1 / 2) Y) * Nf l (1 / 2) Y < 0 := by
  have n2 := (line_N2 h).1.trans_lt (line_N2 h).2
  have H0 := H_gt h
  have b := be_pos h
  obtain ⟨n0, n1⟩ := N1_le' h (line_C h)
  rcases le_or_gt (Nf l (1 / 2) Y) 0 with k | k
  · have k1 : 2 * Hf l (1 / 2) Y * N1 l (1 / 2) Y < 0 := by nlinarith
    have k2 : (3 * Hf l (1 / 2) Y ^ 2 + be l (1 / 2) Y) * Nf l (1 / 2) Y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) k
    linarith
  · have hl := (N_facts h (Or.inr rfl)).1 k
    have k2 := (N_facts h (Or.inr rfl)).2.2 hl.le
    have l0 := h.l0
    have H1 := line_H' h hl.le
    have m1 := line_N1 h hl.le
    have hb : be l (1 / 2) Y ≤ 1 / (436 / 1000) := by
      unfold be
      exact div_le_div₀ (by norm_num) (by nlinarith) (by norm_num) (line_D' h hl.le).le
    have q1 : 3 * Hf l (1 / 2) Y * Nf l (1 / 2) Y + 2 * N1 l (1 / 2) Y < -(41 / 1000) := by
      nlinarith [mul_le_mul_of_nonneg_right H1.le k.le]
    have q2 : Hf l (1 / 2) Y * (3 * Hf l (1 / 2) Y * Nf l (1 / 2) Y + 2 * N1 l (1 / 2) Y) <
        -(35 / 100 * (41 / 1000)) := by nlinarith
    have q3 : be l (1 / 2) Y * Nf l (1 / 2) Y ≤ 1 / (436 / 1000) * (21 / 100) :=
      mul_le_mul hb (by linarith) k.le (by norm_num)
    have e : 2 * Hf l (1 / 2) Y * N1 l (1 / 2) Y + (3 * Hf l (1 / 2) Y ^ 2 + be l (1 / 2) Y) * Nf l (1 / 2) Y
        = Hf l (1 / 2) Y * (3 * Hf l (1 / 2) Y * Nf l (1 / 2) Y + 2 * N1 l (1 / 2) Y)
          + be l (1 / 2) Y * Nf l (1 / 2) Y := by ring
    have : N2' l (1 / 2) Y + (2 * Hf l (1 / 2) Y * N1 l (1 / 2) Y
        + (3 * Hf l (1 / 2) Y ^ 2 + be l (1 / 2) Y) * Nf l (1 / 2) Y) < 0 := by
      rw [e]; norm_num at *; linarith
    linarith

/-! ### `S` and `S'` on the square: maxima at `X = Y = .63` -/

theorem A_lo (h : Dom l X Y) : 1 / 2 - 11 / 27 + l / 2 ≤ Af l X Y := by
  have := A_num h; have := h.l0
  unfold Af; rw [le_div_iff₀ (by linarith [h.Y1])]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - 11 / 27 + l / 2) (sub_nonneg.2 h.Y0)]
theorem B_lo (h : Dom l X Y) : min 0 ((1 / 2 + 11 / 27 - 5 / 2 * l) / 3) ≤ Bf l X Y := by
  have b := B_num h
  have q : 0 < 2 * (1 + Y) := by linarith [h.Y0]
  unfold Bf
  rcases le_total 0 (X + 11 / 27 - l * (3 - X)) with k | k
  · exact (min_le_left _ _).trans (div_nonneg k q.le)
  · refine (min_le_right _ _).trans ?_
    rw [le_div_iff₀ q]; nlinarith [h.Y0]
theorem S_pos (h : Dom l X Y) : 0 < Sf l X Y := by
  have a := A_lo h; have b := B_lo h; have := h.l0; have := h.l1
  unfold Sf
  rcases min_choice 0 ((1 / 2 + 11 / 27 - 5 / 2 * l) / 3) with k | k <;> rw [k] at b <;> linarith
theorem S2_pos (h : Dom l X Y) : 0 < S2 l X Y := by
  have a := A_lo h; have b := B_lo h; have l0 := h.l0; have l1 := h.l1
  have y0 := h.Y0; have y1 := h.Y1
  have q : 0 < 1 - Y := by linarith
  have a2 : 8 * Af l X Y ≤ 2 * Af l X Y / (1 - Y) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 - Y) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ Af l X Y) (sub_nonneg.2 this)]
  have b2 : min 0 ((1 / 2 + 11 / 27 - 5 / 2 * l) / 3) ≤ 2 * Bf l X Y / (1 + Y) ^ 2 := by
    rcases le_total 0 (Bf l X Y) with k | k
    · exact (min_le_left _ _).trans (by positivity)
    · refine b.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have : 2 ≤ (1 + Y) ^ 2 := by nlinarith
      nlinarith
  unfold S2
  rcases min_choice 0 ((1 / 2 + 11 / 27 - 5 / 2 * l) / 3) with k | k <;> rw [k] at b2 <;> linarith

theorem S1_monoX (h : Dom l X Y) : S1 l X Y ≤ S1 l (63 / 100) Y := by
  have y0 := h.Y0; have y1 := h.Y1
  have q : 0 < 1 - Y := by linarith
  have r : 0 < 1 + Y := by linarith
  -- slope in `X`
  have k : (1 + l) / (1 + Y) ^ 2 ≤ (1 - l) / (1 - Y) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have l0 := h.l0; have l1 := h.l1
    have a : (1 - Y) ^ 2 ≤ 1 / 4 := by nlinarith
    have b : 9 / 4 ≤ (1 + Y) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + l) (sub_nonneg.2 a),
      mul_nonneg (by linarith : 0 ≤ 1 - l) (sub_nonneg.2 b)]
  have e : S1 l (63 / 100) Y - S1 l X Y =
      (63 / 100 - X) / 2 * ((1 - l) / (1 - Y) ^ 2 - (1 + l) / (1 + Y) ^ 2) := by
    unfold S1 Af Bf; field_simp; ring
  have := mul_nonneg (by linarith [h.X1] : 0 ≤ (63 / 100 - X) / 2) (sub_nonneg.2 k)
  linarith
theorem S_monoX (h : Dom l X Y) : Sf l X Y ≤ Sf l (63 / 100) Y := by
  have q : 0 < 1 - Y := by linarith [h.Y1]
  have r : 0 < 1 + Y := by linarith [h.Y0]
  have e : Sf l (63 / 100) Y - Sf l X Y =
      (63 / 100 - X) / 2 * ((1 - l) / (1 - Y) + (1 + l) / (1 + Y)) := by
    unfold Sf Af Bf; field_simp; ring
  have := mul_nonneg (by linarith [h.X1] : 0 ≤ (63 / 100 - X) / 2)
    (add_nonneg (div_nonneg (by linarith [h.l1]) q.le) (div_nonneg (by linarith [h.l0]) r.le) :
      0 ≤ (1 - l) / (1 - Y) + (1 + l) / (1 + Y))
  linarith
theorem S1_pos_edge (h : Dom l (63 / 100) Y) : 0 < S1 l (63 / 100) Y := by
  have y0 := h.Y0; have y1 := h.Y1; have l0 := h.l0; have l1 := h.l1
  have a := A_ov h
  have b : Bf l (63 / 100) Y / (1 + Y) ≤ (63 / 100 + 11 / 27) / (9 / 2) := by
    unfold Bf; rw [div_div]
    exact div_le_div₀ (by norm_num) (by nlinarith) (by norm_num) (by nlinarith)
  have a' : 2 * (63 / 100 - 11 / 27) ≤ Af l (63 / 100) Y / (1 - Y) := by
    unfold Af; rw [div_div, le_div_iff₀ (by nlinarith)]
    have : (1 - Y) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  unfold S1; norm_num at *; linarith

theorem S1_le (h : Dom l X Y) : S1 l X Y ≤ S1 l (63 / 100) (63 / 100) := by
  refine (S1_monoX h).trans (mono_of (fun y hy => S1_dY ⟨h.l0, h.l1, by norm_num, le_rfl, h.Y0.trans hy.1, hy.2⟩)
    (fun y hy => (S2_pos ⟨h.l0, h.l1, by norm_num, le_rfl, h.Y0.trans hy.1, hy.2⟩).le) h.Y1)
theorem S_le (h : Dom l X Y) : Sf l X Y ≤ Sf l (63 / 100) (63 / 100) := by
  refine (S_monoX h).trans (mono_of (fun y hy => Sf_dY ⟨h.l0, h.l1, by norm_num, le_rfl, h.Y0.trans hy.1, hy.2⟩)
    (fun y hy => (S1_pos_edge ⟨h.l0, h.l1, by norm_num, le_rfl, h.Y0.trans hy.1, hy.2⟩).le) h.Y1)

/-- `S² ≤ 1.2² D` and `S' + 2.24 S < 2.8` at the corner -/
theorem corner_S (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) :
    Sf l (63 / 100) (63 / 100) ^ 2 ≤ (12 / 10) ^ 2 * Dd l (63 / 100) (63 / 100) ∧
    S1 l (63 / 100) (63 / 100) + 224 / 100 * Sf l (63 / 100) (63 / 100) < 28 / 10 := by
  constructor
  · unfold Sf Af Bf Dd gramD tl; norm_num
    nlinarith [mul_nonneg hl (sub_nonneg.2 hl')]
  · unfold S1 Sf Af Bf; norm_num; linarith

theorem Z_sq (h : Dom l X Y) : Zf l X Y ^ 2 * Dd l X Y = 1 := by
  have hD := Dd_pos h
  unfold Zf; rw [inv_pow, sq_sqrt hD.le, inv_mul_cancel₀ hD.ne']
/-- `Z a ≤ b` when `a² ≤ b² D` -/
theorem Z_mul_le {a b : ℝ} (h : Dom l X Y) (hb : 0 ≤ b) (hab : a ^ 2 ≤ b ^ 2 * Dd l X Y) :
    Zf l X Y * a ≤ b := by
  refine le_of_sq_le_sq ?_ hb
  have z := Z_sq h
  have : (Zf l X Y * a) ^ 2 ≤ Zf l X Y ^ 2 * (b ^ 2 * Dd l X Y) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hab (sq_nonneg _)
  calc _ ≤ _ := this
    _ = b ^ 2 * (Zf l X Y ^ 2 * Dd l X Y) := by ring
    _ = b ^ 2 := by rw [z, mul_one]
theorem Z_lt (h : Dom l X Y) : Zf l X Y ≤ 24 / 10 := by
  have := Z_mul_le (a := 1) (b := 24 / 10) h (by norm_num) (by linarith [Dd_gt h])
  simpa using this

/-- `α₁' ≤ 1.2` -/
theorem al1_1_le (h : Dom l X Y) : Zf l X Y * Sf l X Y ≤ 12 / 10 := by
  refine Z_mul_le h (by norm_num) ?_
  have d : Dom l (63 / 100) (63 / 100) := ⟨h.l0, h.l1, by norm_num, le_rfl, by norm_num, le_rfl⟩
  have d1 : Dom l X (63 / 100) := ⟨h.l0, h.l1, h.X0, h.X1, by norm_num, le_rfl⟩
  have a := pow_le_pow_left₀ (S_pos h).le (S_le h) 2
  have b := (corner_S h.l0 h.l1).1
  have c := (Dd_antiX d1 d h.X1).trans (Dd_antiY h d1 h.Y1)
  linarith [mul_le_mul_of_nonneg_left c (by norm_num : (0 : ℝ) ≤ (12 / 10) ^ 2)]
/-- `α₁'' ≤ 2.4 (2.8)` for `Y ≤ X`, so `.13² α₁''/2 ≤ .06` -/
theorem al1_2_le (h : Dom l X Y) (hY : Y ≤ X) :
    Zf l X Y * (S1 l X Y + Hf l X Y * Sf l X Y) ≤ 24 / 10 * (28 / 10) := by
  have a : S1 l X Y + Hf l X Y * Sf l X Y ≤ 28 / 10 := by
    have := mul_le_mul_of_nonneg_right (H_lt h hY).le (S_pos h).le
    linarith [S1_le h, S_le h, (corner_S h.l0 h.l1).2]
  have z := Zf_pos h
  nlinarith [Z_lt h, mul_le_mul_of_nonneg_left a z.le]
/-- `α₂' ≤ 2.4 (.21) < .51` -/
theorem al2_1_le (h : Dom l X Y) (hY : Y ≤ X) : Zf l X Y * Nf l X Y ≤ 51 / 100 := by
  have z := Zf_pos h
  nlinarith [Z_lt h, mul_le_mul_of_nonneg_left (N_le h (Or.inl hY)) z.le]

/-- `n = 1 - λ/(2m)`, `m = 1 + K - λ` -/
noncomputable def nn (l : ℝ) : ℝ := 1 - l / (2 * (38 / 27 - l))
theorem CJ_le_n (h : Dom l X Y) (hY : Y ≤ X) : Cf l X Y + Jf l X Y ≤ nn l := by
  have c := C_le_half h hY
  have m : 0 < 38 / 27 - l := by linarith [h.l1]
  have j : Jf l X Y ≤ (38 / 27 - 2 * l) / (2 * (38 / 27 - l)) :=
    div_le_div_of_nonneg_left (by linarith [h.l1]) (by positivity) (by linarith [t_lo h])
  have e : (38 / 27 - 2 * l) / (2 * (38 / 27 - l)) = 1 / 2 - l / (2 * (38 / 27 - l)) := by
    obtain ⟨m', rfl⟩ : ∃ m', l = 38 / 27 - m' := ⟨38 / 27 - l, by ring⟩
    rw [sub_sub_cancel] at m ⊢; have := m.ne'; field_simp; ring
  unfold nn; linarith

/-- `n/m ≤ 9/(8(1+K))` -/
theorem nm_le (hl' : l ≤ 3 / 5) : nn l / (38 / 27 - l) ≤ 9 / (8 * (38 / 27)) := by
  have m : 0 < 38 / 27 - l := by linarith
  have e : nn l / (38 / 27 - l) = (3 * (38 / 27 - l) - 38 / 27) / (2 * (38 / 27 - l) ^ 2) := by
    obtain ⟨m', rfl⟩ : ∃ m', l = 38 / 27 - m' := ⟨38 / 27 - l, by ring⟩
    unfold nn; rw [sub_sub_cancel] at m ⊢; have := m.ne'; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (3 * (38 / 27 - l) - 2 * (38 / 27))]

/-- the corner test `1.75² D - n² > 0`: endpoints and concavity in `λ` -/
theorem corner_n (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) :
    nn l ^ 2 ≤ (175 / 100) ^ 2 * Dd l (63 / 100) (63 / 100) := by
  -- derivatives of `n`: `n' = -(1+K)/(2m²)`, `n'' = 2n'/m`
  have dn : ∀ x ∈ Icc (0 : ℝ) (3 / 5), HasDerivAt nn (-(38 / 27) / (2 * (38 / 27 - x) ^ 2)) x := by
    intro x hx
    have m : 38 / 27 - x ≠ 0 := by have := hx.2; intro h; linarith
    refine HasDerivAt.congr_deriv (f := nn) (((hasDerivAt_id x).div
      (((hasDerivAt_id x).const_sub (38 / 27)).const_mul 2) (mul_ne_zero two_ne_zero m)).const_sub 1) ?_
    obtain ⟨m', rfl⟩ : ∃ m', x = 38 / 27 - m' := ⟨38 / 27 - x, by ring⟩
    simp only [id_eq, sub_sub_cancel] at m ⊢
    field_simp; ring
  have dn' : ∀ x ∈ Icc (0 : ℝ) (3 / 5), HasDerivAt (fun x => -(38 / 27) / (2 * (38 / 27 - x) ^ 2))
      (2 * (-(38 / 27) / (2 * (38 / 27 - x) ^ 2)) / (38 / 27 - x)) x := by
    intro x hx
    have m : 38 / 27 - x ≠ 0 := by have := hx.2; intro h; linarith
    have d := (hasDerivAt_const x (-(38 / 27) : ℝ)).div
      ((((hasDerivAt_id x).const_sub (38 / 27 : ℝ)).pow 2).const_mul (2 : ℝ))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 m))
    refine HasDerivAt.congr_deriv (f := fun x => -(38 / 27) / (2 * (38 / 27 - x) ^ 2)) d ?_
    obtain ⟨m', rfl⟩ : ∃ m', x = 38 / 27 - m' := ⟨38 / 27 - x, by ring⟩
    simp only [Pi.pow_apply, id_eq, sub_sub_cancel] at m ⊢
    push_cast; field_simp; ring
  have conc : ConcaveOn ℝ (Icc (0 : ℝ) (3 / 5))
      (fun x => (175 / 100) ^ 2 * Dd x (63 / 100) (63 / 100) - nn x ^ 2) := by
    have dD : ∀ x, HasDerivAt (fun x => Dd x (63 / 100) (63 / 100))
        (-(2 * (74 / 100) * (63 / 100) ^ 2) + 2 * (74 / 100) * (11 / 27 - 74 / 100 * x)) x := by
      intro x
      have t : HasDerivAt (fun x => tl x (63 / 100) (63 / 100)) (-(74 / 100)) x := by
        refine HasDerivAt.congr_deriv (f := fun x => tl x (63 / 100) (63 / 100))
          (((hasDerivAt_id x).mul_const _).const_sub (11 / 27)) ?_
        norm_num
      refine HasDerivAt.congr_deriv (f := fun x => Dd x (63 / 100) (63 / 100))
        (((((((t.const_mul 2).mul_const (63 / 100)).mul_const (63 / 100)).const_add 1).sub
          (t.pow 2)).sub_const ((63 / 100) ^ 2)).sub_const ((63 / 100) ^ 2)) ?_
      simp only [tl]; norm_num; ring
    have dD' : ∀ x : ℝ, HasDerivAt (fun x => -(2 * (74 / 100) * (63 / 100 : ℝ) ^ 2)
        + 2 * (74 / 100) * (11 / 27 - 74 / 100 * x)) (-2 * (74 / 100) ^ 2) x := by
      intro x
      refine (((((hasDerivAt_id x).const_mul (74 / 100)).const_sub (11 / 27)).const_mul
        (2 * (74 / 100))).const_add _).congr_deriv ?_
      norm_num
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := fun x => (175 / 100) ^ 2 * (-(2 * (74 / 100) * (63 / 100) ^ 2)
        + 2 * (74 / 100) * (11 / 27 - 74 / 100 * x))
        - 2 * nn x * (-(38 / 27) / (2 * (38 / 27 - x) ^ 2)))
      (f'' := fun x => (175 / 100) ^ 2 * (-2 * (74 / 100) ^ 2)
        - (2 * (-(38 / 27) / (2 * (38 / 27 - x) ^ 2)) ^ 2
          + 2 * nn x * (2 * (-(38 / 27) / (2 * (38 / 27 - x) ^ 2)) / (38 / 27 - x)))) ?_ ?_ ?_ ?_
    · exact fun x hx => (((dD x).const_mul _).sub ((dn x hx).pow 2)).continuousAt.continuousWithinAt
    · intro x hx
      exact ((((dD x).const_mul _).sub ((dn x (interior_subset hx)).pow 2)).congr_deriv
        (by simp)).hasDerivWithinAt
    · intro x hx
      have hx := interior_subset hx
      exact ((((dD' x).const_mul _).sub (((dn x hx).const_mul 2).mul (dn' x hx))).congr_deriv
        (by ring)).hasDerivWithinAt
    · intro x hx
      have hx := interior_subset hx
      have m : 0 < 38 / 27 - x := by have := hx.2; linarith
      have k := nm_le hx.2
      have k0 : 0 ≤ nn x / (38 / 27 - x) := by
        refine div_nonneg ?_ m.le
        unfold nn; rw [sub_nonneg, div_le_one (by positivity)]; have := hx.2; linarith
      have k8 : nn x / (38 / 27 - x) ≤ 8 / 10 := k.trans (by norm_num)
      -- `(n²)'' = 2 (n' + n/m)² - 2 (n/m)² ≥ -2 (.8)²`
      have e : ∀ u v w : ℝ, 2 * u ^ 2 + 2 * v * (2 * u / w) =
          2 * (u + v / w) ^ 2 - 2 * (v / w) ^ 2 := by intro u v w; ring
      rw [e]
      have := pow_le_pow_left₀ k0 k8 2
      nlinarith [sq_nonneg (-(38 / 27) / (2 * (38 / 27 - x) ^ 2) + nn x / (38 / 27 - x))]
  -- the endpoints
  have ex : (1 - l / (3 / 5)) • (0 : ℝ) + (l / (3 / 5)) • (3 / 5 : ℝ) = l := by
    rw [smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ (by norm_num)]; ring
  have h01 : 0 ≤ 1 - l / (3 / 5) := by rw [sub_nonneg, div_le_one (by norm_num)]; exact hl'
  have h02 : 0 ≤ l / (3 / 5) := by positivity
  have := conc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 5) by constructor <;> norm_num)
    (show (3 / 5 : ℝ) ∈ Icc (0 : ℝ) (3 / 5) by constructor <;> norm_num) h01 h02 (by ring)
  rw [ex] at this
  have a : 0 ≤ (175 / 100) ^ 2 * Dd 0 (63 / 100) (63 / 100) - nn 0 ^ 2 := by
    unfold Dd gramD tl nn; norm_num
  have b : 0 ≤ (175 / 100) ^ 2 * Dd (3 / 5) (63 / 100) (63 / 100) - nn (3 / 5) ^ 2 := by
    unfold Dd gramD tl nn; norm_num
  have := add_nonneg (mul_nonneg h01 a) (mul_nonneg h02 b)
  simp only [smul_eq_mul] at *
  linarith

/-- `-α₃' ≤ 1.75` for `Y ≤ X` -/
theorem al3_1_le (h : Dom l X Y) (hY : Y ≤ X) : Zf l X Y * (Cf l X Y + Jf l X Y) ≤ 175 / 100 := by
  refine Z_mul_le h (by norm_num) ?_
  have d : Dom l (63 / 100) (63 / 100) := ⟨h.l0, h.l1, by norm_num, le_rfl, by norm_num, le_rfl⟩
  have d1 : Dom l X (63 / 100) := ⟨h.l0, h.l1, h.X0, h.X1, by norm_num, le_rfl⟩
  have a := pow_le_pow_left₀ (add_pos (Cf_pos h) (Jf_pos h)).le (CJ_le_n h hY) 2
  have c := (Dd_antiX d1 d h.X1).trans (Dd_antiY h d1 h.Y1)
  linarith [corner_n h.l0 h.l1, mul_le_mul_of_nonneg_left c (by norm_num : (0 : ℝ) ≤ (175 / 100) ^ 2)]

/-! ### Ray `A`: the line `X = .5` -/

theorem line_A (h : Dom l (1 / 2) Y) : Af l (1 / 2) Y < 531 / 1000 := by
  unfold Af; rw [div_lt_iff₀ (by linarith [h.Y1])]; linarith [h.Y1, h.l1]
theorem line_B (h : Dom l (1 / 2) Y) :
    -(198 / 1000) < Bf l (1 / 2) Y ∧ Bf l (1 / 2) Y < 303 / 1000 := by
  have q : 0 < 2 * (1 + Y) := by linarith [h.Y0]
  unfold Bf; rw [lt_div_iff₀ q, div_lt_iff₀ q]
  constructor <;> linarith [h.Y0, h.l0, h.l1]

/-- `S < .41`: convexity in `Y`, affinity in `λ` -/
theorem line_S (h : Dom l (1 / 2) Y) : Sf l (1 / 2) Y < 41 / 100 := by
  have d : ∀ y ∈ Icc (1 / 2 : ℝ) (63 / 100), Dom l (1 / 2) y := fun y hy =>
    ⟨h.l0, h.l1, le_rfl, by norm_num, hy.1, hy.2⟩
  have conv : ConvexOn ℝ (Icc (1 / 2 : ℝ) (63 / 100)) (fun y => Sf l (1 / 2) y) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun y hy => (Sf_dY (d y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (Sf_dY (d y (interior_subset hy))).hasDerivWithinAt)
      (fun y hy => (S1_dY (d y (interior_subset hy))).hasDerivWithinAt)
      (fun y hy => (S2_pos (d y (interior_subset hy))).le)
  have hY : Y ∈ segment ℝ (1 / 2 : ℝ) (63 / 100) := by
    rw [segment_eq_Icc (by norm_num)]; exact ⟨h.Y0, h.Y1⟩
  refine (conv.le_on_segment (by constructor <;> norm_num) (by constructor <;> norm_num) hY).trans_lt ?_
  have l0 := h.l0; have l1 := h.l1
  apply max_lt <;> unfold Sf Af Bf <;> norm_num <;> linarith
theorem line_S1 (h : Dom l (1 / 2) Y) : S1 l (1 / 2) Y < 157 / 100 := by
  have a := line_A h; have b := (line_B h).1; have y0 := h.Y0; have y1 := h.Y1
  have a1 : Af l (1 / 2) Y / (1 - Y) ≤ (531 / 1000) / (37 / 100) :=
    div_le_div₀ (by norm_num) a.le (by norm_num) (by linarith)
  have b1 : -(198 / 1000) / (3 / 2) ≤ Bf l (1 / 2) Y / (1 + Y) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  unfold S1; norm_num at *; linarith
theorem line_S2 (h : Dom l (1 / 2) Y) : S2 l (1 / 2) Y < 804 / 100 := by
  have a := line_A h; have b := (line_B h).2; have y0 := h.Y0; have y1 := h.Y1
  have a1 : 2 * Af l (1 / 2) Y / (1 - Y) ^ 2 ≤ 2 * (531 / 1000) / (37 / 100) ^ 2 :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
  have b1 : 2 * Bf l (1 / 2) Y / (1 + Y) ^ 2 ≤ 2 * (303 / 1000) / (3 / 2) ^ 2 :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
  unfold S2; norm_num at *; linarith

/-- `α₁'' < 4.4`, `α₁''' < 36` with the sharper bounds for `H, D` -/
theorem line_al1 (h : Dom l (1 / 2) Y) :
    Zf l (1 / 2) Y * (S1 l (1 / 2) Y + Hf l (1 / 2) Y * Sf l (1 / 2) Y) < 44 / 10 ∧
    Zf l (1 / 2) Y * (S2 l (1 / 2) Y + 2 * Hf l (1 / 2) Y * S1 l (1 / 2) Y
      + (3 * Hf l (1 / 2) Y ^ 2 + be l (1 / 2) Y) * Sf l (1 / 2) Y) < 36 := by
  have s0 := S_pos h; have s := line_S h; have s1 := line_S1 h; have s2 := line_S2 h
  have H0 := H_gt h; have z := Zf_pos h; have l0 := h.l0; have b0 := be_pos h
  -- common reduction
  have red : ∀ ζ η b : ℝ, Zf l (1 / 2) Y ≤ ζ → Hf l (1 / 2) Y ≤ η → be l (1 / 2) Y ≤ b →
      Zf l (1 / 2) Y * (S1 l (1 / 2) Y + Hf l (1 / 2) Y * Sf l (1 / 2) Y) ≤
        ζ * (157 / 100 + η * (41 / 100)) ∧
      Zf l (1 / 2) Y * (S2 l (1 / 2) Y + 2 * Hf l (1 / 2) Y * S1 l (1 / 2) Y
        + (3 * Hf l (1 / 2) Y ^ 2 + be l (1 / 2) Y) * Sf l (1 / 2) Y) ≤
        ζ * (804 / 100 + 2 * η * (157 / 100) + (3 * η ^ 2 + b) * (41 / 100)) := by
    intro ζ η b hz hH hb
    have η0 : 0 < η := by linarith
    have a1 : Hf l (1 / 2) Y * Sf l (1 / 2) Y ≤ η * (41 / 100) := mul_le_mul hH s.le s0.le η0.le
    have a2 : Hf l (1 / 2) Y * S1 l (1 / 2) Y ≤ η * (157 / 100) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ Hf l (1 / 2) Y) (sub_nonneg.2 s1.le)]
    have a3 : (3 * Hf l (1 / 2) Y ^ 2 + be l (1 / 2) Y) * Sf l (1 / 2) Y ≤ (3 * η ^ 2 + b) * (41 / 100) :=
      mul_le_mul (by nlinarith) s.le s0.le (by nlinarith)
    have ζ0 : 0 < ζ := z.trans_le hz
    have b1 : 0 < b := b0.trans_le hb
    constructor
    · refine (mul_le_mul_of_nonneg_left (add_le_add s1.le a1) z.le).trans
        (mul_le_mul_of_nonneg_right hz (by positivity))
    · refine (mul_le_mul_of_nonneg_left (add_le_add (b := 804 / 100 + 2 * η * (157 / 100))
        (by linarith) a3) z.le).trans (mul_le_mul_of_nonneg_right hz (by positivity))
  rcases le_total l (1 / 4) with hl | hl
  · have hD := line_D' h hl
    obtain ⟨r1, r2⟩ := red (152 / 100) (116 / 100) (1 / (436 / 1000))
      (by simpa using Z_mul_le (a := 1) (b := 152 / 100) h (by norm_num) (by linarith))
      (line_H' h hl).le
      (div_le_div₀ (by norm_num) (by nlinarith) (by norm_num) hD.le)
    exact ⟨r1.trans_lt (by norm_num), r2.trans_lt (by norm_num)⟩
  · have hD := line_D h
    obtain ⟨r1, r2⟩ := red (194 / 100) (165 / 100) (1 / (267 / 1000))
      (by simpa using Z_mul_le (a := 1) (b := 194 / 100) h (by norm_num) (by linarith))
      (line_H h).le
      (div_le_div₀ (by norm_num) (by nlinarith [h.l1]) (by norm_num) hD.le)
    exact ⟨r1.trans_lt (by norm_num), r2.trans_lt (by norm_num)⟩

end KeplerHand.Ch17
