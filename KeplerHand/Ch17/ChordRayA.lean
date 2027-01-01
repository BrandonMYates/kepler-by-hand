module

public import KeplerHand.Ch17.Est3

/-! Chapter 17, end of Section 3 of `PureLift.tex`: from the estimates of `Est3.lean` to the chord
constant `M` (`chordF`) and the constant `E_A` on ray `A` (`rayA_F`), with the paper's numbers:
`α₁' ≤ 1.2`, `.13² α₁''/2 ≤ .06`, `α₂' ≤ .51`, `-α₃' ≤ 1.75` on the chord, and `α₁'' < 4.4`,
`α₁''' < 36`, `α₂'', α₃'', α₂''', α₃''' ≤ 0` on ray `A` (`X` and `Y` interchanged, so `X = .5`).
Also `gramLower` (`D > .175`), `longDetPos` and `angle3Anti`. No generated checks are used. -/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KeplerHand.Ch17
open Real Set Long

/-! values of the tables -/
theorem n3 (n : Fin 3) : n = 0 ∨ n = 1 ∨ n = 2 := by fin_cases n <;> simp
theorem lf00 (a b : ℝ) : lf 0 0 a b = 0 := rfl
theorem lf01 (a b : ℝ) : lf 0 1 a b = b := rfl
theorem lf02 (a b : ℝ) : lf 0 2 a b = a + b := rfl
theorem lf10 (a b : ℝ) : lf 1 0 a b = a + b := rfl
theorem lf11 (a b : ℝ) : lf 1 1 a b = 0 := rfl
theorem lf12 (a b : ℝ) : lf 1 2 a b = 0 := rfl
theorem lf20 (a b : ℝ) : lf 2 0 a b = b := rfl
theorem lf21 (a b : ℝ) : lf 2 1 a b = 0 := rfl
theorem lf22 (a b : ℝ) : lf 2 2 a b = a := rfl
theorem errM0 (w s : Fin 3 → ℝ) : errM w s 0 = 0.06 * w 0 + 0.02 * s 1 := rfl
theorem errM1 (w s : Fin 3 → ℝ) : errM w s 1 = 0.06 * w 0 + 0.0156 * s 0 := rfl
theorem errM2 (w s : Fin 3 → ℝ) : errM w s 2 = 0.06 * w 0 + 0.06 * (s 0 + s 2) := rfl
theorem ent00 (f : ℝ) : ent 0 0 f = dev 0 0 0 f := rfl
theorem ent10 (f : ℝ) : ent 1 0 f = dev 0 1 0 f := rfl
theorem ent20 (f : ℝ) : ent 2 0 f = dev 0 0 1 f := rfl
theorem ent30 (f : ℝ) : ent 3 0 f = dev 0 0 0 f + mixInc 0 0.065 0 0 f := rfl
theorem ent40 (f : ℝ) : ent 4 0 f = dev 0 0 0 f + mixInc 0 0.13 0 0 f := rfl
theorem ent01 (f : ℝ) : ent 0 1 f = dev 1 0 0 f := rfl
theorem ent11 (f : ℝ) : ent 1 1 f = dev 1 1 0 f := rfl
theorem ent21 (f : ℝ) : ent 2 1 f = dev 1 0 1 f := rfl
theorem ent31 (f : ℝ) : ent 3 1 f = dev 1 0 0 f + mixInc 1 0.065 1.5 0 f := rfl
theorem ent41 (f : ℝ) : ent 4 1 f = dev 1 0 0 f + mixInc 1 0.13 0.5 0.5 f := rfl
theorem ent02 (f : ℝ) : ent 0 2 f = dev 2 0 0 f := rfl
theorem ent12 (f : ℝ) : ent 1 2 f = dev 2 1 0 f := rfl
theorem ent22 (f : ℝ) : ent 2 2 f = dev 2 0 1 f := rfl
theorem ent32 (f : ℝ) : ent 3 2 f = dev 2 0 0 f + mixInc 1 0.065 (-0.5) 1 f := rfl
theorem ent42 (f : ℝ) : ent 4 2 f = dev 2 0 0 f + mixInc 1 0.13 0.5 0.5 f := rfl
theorem entW0 (w s : Fin 3 → ℝ) (n : Fin 3) (f : ℝ) : entW w s n 0 f =
    ∑ i, (w i * ent 0 i f + s i * 0.26 * (0)) := rfl
theorem entW1 (w s : Fin 3 → ℝ) (n : Fin 3) (f : ℝ) : entW w s n 1 f =
    ∑ i, (w i * ent 1 i f + s i * 0.26 * (lf n i 1 0 * ent 1 i f)) := rfl
theorem entW2 (w s : Fin 3 → ℝ) (n : Fin 3) (f : ℝ) : entW w s n 2 f =
    ∑ i, (w i * ent 2 i f + s i * 0.26 * (lf n i 0 1 * ent 2 i f)) := rfl
theorem entW3 (w s : Fin 3 → ℝ) (n : Fin 3) (f : ℝ) : entW w s n 3 f =
    ∑ i, (w i * ent 3 i f + s i * 0.26 * (lf n i 1 0 / 2 * ent 0 i f)) := rfl
theorem entW4 (w s : Fin 3 → ℝ) (n : Fin 3) (f : ℝ) : entW w s n 4 f =
    ∑ i, (w i * ent 4 i f + s i * 0.26 * (lf n i 0 1 / 2 * ent 0 i f)) := rfl

theorem aff_d {g : ℝ → ℝ} {g' x : ℝ} (a b : ℝ) (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => (a + b * y) * g y) (b * g x + (a + b * x) * g') x := by
  refine HasDerivAt.congr_deriv (f := fun y => (a + b * y) * g y)
    ((((hasDerivAt_id x).const_mul b).const_add a).mul h) ?_
  simp

theorem aff_d1 {g g1 : ℝ → ℝ} {g2 x : ℝ} (a b : ℝ) (h : HasDerivAt g (g1 x) x)
    (h1 : HasDerivAt g1 g2 x) :
    HasDerivAt (fun y => b * g y + (a + b * y) * g1 y) (2 * b * g1 x + (a + b * x) * g2) x := by
  refine HasDerivAt.congr_deriv (f := fun y => b * g y + (a + b * y) * g1 y)
    ((h.const_mul b).add (aff_d a b h1)) ?_
  ring

theorem aff_d2 {g1 g2 : ℝ → ℝ} {g3 x : ℝ} (a b : ℝ) (h : HasDerivAt g1 (g2 x) x)
    (h1 : HasDerivAt g2 g3 x) :
    HasDerivAt (fun y => 2 * b * g1 y + (a + b * y) * g2 y)
      (3 * b * g2 x + (a + b * x) * g3) x := by
  refine HasDerivAt.congr_deriv (f := fun y => 2 * b * g1 y + (a + b * y) * g2 y)
    ((h.const_mul (2 * b)).add (aff_d a b h1)) ?_
  ring

/-- third derivative at most `6 c` on the ray -/
theorem er_const {g g1 g2 g3 : ℝ → ℝ} {c : ℝ}
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 x) x)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g2 (g3 x) x)
    (h3 : ∀ x ∈ Icc (0 : ℝ) 1, g3 x ≤ 6 * c) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -(c * (x ^ 2 * (1 - x))) ≤ Er g (g1 0) x := by
  have := er_ge h0 h1 h2 (Q := p4 0 0 0 c 0) (fun x _ => p4_deriv _ _ _ _ _ x)
    (fun x _ => p4_deriv _ _ _ _ _ x) (fun x _ => p4_deriv _ _ _ _ _ x)
    (fun x hx => (h3 x hx).trans (by simp only [p4]; apply le_of_eq; ring)) hx
  refine le_trans (le_of_eq ?_) this
  simp only [Er, p4]; ring

/-! ### The paths -/

/-- the moving short dot -/
noncomputable def pX (x : ℝ) : ℝ := 1 / 2 + 13 / 100 * x
/-- the long dot on ray `A` and on the chord at fixed `X` -/
noncomputable def ta (l x : ℝ) : ℝ := tl l (1 / 2) (pX x)
noncomputable def ct (l X x : ℝ) : ℝ := tl l X (pX x)
/-- the long dot on ray `B`, for `Rays` -/
noncomputable def bt (l x : ℝ) : ℝ := 11 / 27 - l * (1 - 13 / 50 * x)

theorem pX_d (x : ℝ) : HasDerivAt pX (13 / 100) x := by
  refine HasDerivAt.congr_deriv (f := pX) (((hasDerivAt_id x).const_mul (13 / 100)).const_add (1 / 2)) ?_
  ring
theorem bt_d (l x : ℝ) : HasDerivAt (bt l) (l * (13 / 50)) x := by
  refine HasDerivAt.congr_deriv (f := bt l) (((((hasDerivAt_id x).const_mul (13 / 50)).const_sub 1).const_mul l).const_sub (11 / 27)) ?_
  ring
theorem comp_pX {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' (pX x)) :
    HasDerivAt (fun x => g (pX x)) (13 / 100 * g') x :=
  (HasDerivAt.comp x h (pX_d x)).congr_deriv (mul_comm _ _)

/-! ### The chord -/

/-- first and second derivatives of the three angles on a chord, with the bounds of the text -/
theorem chord_facts {l s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) :
    ∃ a1 a2 b1 b2 c1 c2 : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) s,
      (HasDerivAt (fun y => ang (ct l (1 / 2 + 13 / 100 * s) y) (1 / 2 + 13 / 100 * s) (pX y))
        (a1 x) x ∧ HasDerivAt a1 (a2 x) x ∧ a1 x ≤ 156 / 1000 ∧ a2 x ≤ 12 / 100) ∧
      (HasDerivAt (fun y => ang (1 / 2 + 13 / 100 * s) (pX y) (ct l (1 / 2 + 13 / 100 * s) y))
        (b1 x) x ∧ HasDerivAt b1 (b2 x) x ∧ b1 x ≤ 663 / 10000 ∧ b2 x ≤ 0) ∧
      (HasDerivAt (fun y => ang (pX y) (ct l (1 / 2 + 13 / 100 * s) y) (1 / 2 + 13 / 100 * s))
        (c1 x) x ∧ HasDerivAt c1 (c2 x) x ∧ -(2275 / 10000) ≤ c1 x ∧ c2 x ≤ 0) := by
  set X : ℝ := 1 / 2 + 13 / 100 * s with hX
  have dom : ∀ x ∈ Icc (0 : ℝ) s, Dom l X (pX x) ∧ pX x ≤ X := fun x hx => by
    have h0 := hx.1; have h1 := hx.2
    have e : pX x = 1 / 2 + 13 / 100 * x := rfl
    exact ⟨⟨hl, hl', by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
  refine ⟨fun x => 13 / 100 * (Zf l X (pX x) * Sf l X (pX x)),
    fun x => 13 / 100 * (13 / 100 * (Zf l X (pX x) * (S1 l X (pX x) + Hf l X (pX x) * Sf l X (pX x)))),
    fun x => 13 / 100 * (Zf l X (pX x) * Nf l X (pX x)),
    fun x => 13 / 100 * (13 / 100 * (Zf l X (pX x) * (N1 l X (pX x) + Hf l X (pX x) * Nf l X (pX x)))),
    fun x => 13 / 100 * (Zf l X (pX x) * -(Cf l X (pX x) + Jf l X (pX x))),
    fun x => 13 / 100 * (13 / 100 * (Zf l X (pX x) * (-CJ1 l X (pX x)
      + Hf l X (pX x) * -(Cf l X (pX x) + Jf l X (pX x))))), fun x hx => ?_⟩
  obtain ⟨d, hY⟩ := dom x hx
  have z := Zf_pos d
  refine ⟨⟨comp_pX (g := fun Y => ang (tl l X Y) X Y) (al1_dY d),
      (comp_pX (g := fun Y => Zf l X Y * Sf l X Y) (ZU1 d (Sf_dY d))).const_mul (13 / 100), ?_, ?_⟩,
    ⟨comp_pX (g := fun Y => ang X Y (tl l X Y)) (al2_dY d),
      (comp_pX (g := fun Y => Zf l X Y * Nf l X Y) (ZU1 d (Nf_dY d))).const_mul (13 / 100), ?_, ?_⟩,
    ⟨comp_pX (g := fun Y => ang Y (tl l X Y) X) (al3_dY d),
      (comp_pX (g := fun Y => Zf l X Y * -(Cf l X Y + Jf l X Y)) (ZU1 d (CJ_dY d).neg)).const_mul
        (13 / 100), ?_, ?_⟩⟩
  · have := al1_1_le d; linarith
  · have := al1_2_le d hY; linarith
  · have := al2_1_le d hY; linarith
  · have := mul_neg_of_pos_of_neg z (al2_2 d (Or.inl hY)); linarith
  · have := al3_1_le d hY; linarith
  · have := mul_pos z (al3_2 d); linarith

theorem lt_c (f a b s : ℝ) (h : a + b = s) :
    lt a b f = ct (3 / 5 * f) (1 / 2 + 13 / 100 * s) b := by
  subst h; simp only [lt, ct, tl, pX]; ring
theorem lX_c (a b s : ℝ) (h : a + b = s) : lX a b = 1 / 2 + 13 / 100 * s := by
  subst h; simp only [lX]; ring
theorem lY_c (b : ℝ) : lY b = pX b := by simp only [lY, pX]; ring

/-- the score at a point -/
noncomputable def Fd (w s : Fin 3 → ℝ) (n : Fin 3) (f a b : ℝ) : ℝ :=
  ∑ i, (w i + s i * 0.26 * lf n i a b) * dev i a b f

theorem chordF {w s : Fin 3 → ℝ} (n : Fin 3) {a b f : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 < a + b) (h1 : a + b ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    a / (a + b) * Fd w s n f (a + b) 0 + b / (a + b) * Fd w s n f 0 (a + b)
      - errM w s n * (a * b) ≤ Fd w s n f a b := by
  obtain ⟨a1, a2, b1, b2, c1, c2, H⟩ := chord_facts h0 h1 (l := 3 / 5 * f) (by linarith) (by linarith)
  set S := a + b with hS
  -- affine weights on the chord
  obtain ⟨A0, B0, A1, B1, A2, B2, hAB, hM⟩ : ∃ A0 B0 A1 B1 A2 B2 : ℝ,
      (∀ y, Fd w s n f (S - y) y =
        (A0 + B0 * y) * (ang (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) (1 / 2 + 13 / 100 * S) (pX y) - Astar) +
        (A1 + B1 * y) * (ang (1 / 2 + 13 / 100 * S) (pX y) (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) - Astar) +
        (A2 + B2 * y) * (ang (pX y) (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) (1 / 2 + 13 / 100 * S) - Astar)) ∧
      ∀ y ∈ Icc (0 : ℝ) S, ∀ p1 p2 q1 q2 r1 r2 : ℝ, p1 ≤ 156 / 1000 → p2 ≤ 12 / 100 →
        q1 ≤ 663 / 10000 → q2 ≤ 0 → -(2275 / 10000) ≤ r1 → r2 ≤ 0 →
        2 * B0 * p1 + (A0 + B0 * y) * p2 + (2 * B1 * q1 + (A1 + B1 * y) * q2) +
          (2 * B2 * r1 + (A2 + B2 * y) * r2) ≤ 2 * errM w s n := by
    have e : ∀ y, dev 0 (S - y) y f = ang (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) (1 / 2 + 13 / 100 * S) (pX y) - Astar ∧
        dev 1 (S - y) y f = ang (1 / 2 + 13 / 100 * S) (pX y) (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) - Astar ∧
        dev 2 (S - y) y f = ang (pX y) (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) (1 / 2 + 13 / 100 * S) - Astar := by
      intro y
      rw [← lt_c f (S - y) y S (by ring), ← lX_c (S - y) y S (by ring), ← lY_c]
      exact ⟨rfl, rfl, rfl⟩
    have w0 := hw 0; have w1 := hw 1; have w2 := hw 2
    have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
    have hS0 := h0.le
    obtain rfl | rfl | rfl := n3 n
    · refine ⟨w 0, 0, w 1, 13 / 50 * s 1, w 2 + 13 / 50 * s 2 * S, 0, fun y => ?_, ?_⟩
      · simp only [Fd, Fin.sum_univ_three, (e y).1, (e y).2.1, (e y).2.2]
        simp only [lf00, lf01, lf02, lf10, lf11, lf12, lf20, lf21, lf22]; ring
      · intro y ⟨y0, y1⟩ p1 p2 q1 q2 r1 r2 hp1 hp2 hq1 hq2 hr1 hr2
        have k1 := mul_le_mul_of_nonneg_left hp2 w0
        have k2 := mul_le_mul_of_nonneg_left hq1 s1
        have k3 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ w 1 + 13 / 50 * s 1 * y) hq2
        have k4 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ w 2 + 13 / 50 * s 2 * S) hr2
        simp only [errM0, errM1, errM2]; norm_num; linarith
    · refine ⟨w 0 + 13 / 50 * s 0 * S, 0, w 1, 0, w 2, 0, fun y => ?_, ?_⟩
      · simp only [Fd, Fin.sum_univ_three, (e y).1, (e y).2.1, (e y).2.2]
        simp only [lf00, lf01, lf02, lf10, lf11, lf12, lf20, lf21, lf22]; ring
      · intro y ⟨y0, y1⟩ p1 p2 q1 q2 r1 r2 hp1 hp2 hq1 hq2 hr1 hr2
        have k1 := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ w 0 + 13 / 50 * s 0 * S)
        have k2 := mul_le_mul_of_nonneg_left h1 s0
        have k3 := mul_nonpos_of_nonneg_of_nonpos w1 hq2
        have k4 := mul_nonpos_of_nonneg_of_nonpos w2 hr2
        simp only [errM0, errM1, errM2]; norm_num; linarith
    · refine ⟨w 0, 13 / 50 * s 0, w 1, 0, w 2 + 13 / 50 * s 2 * S, -(13 / 50 * s 2), fun y => ?_, ?_⟩
      · simp only [Fd, Fin.sum_univ_three, (e y).1, (e y).2.1, (e y).2.2]
        simp only [lf00, lf01, lf02, lf10, lf11, lf12, lf20, lf21, lf22]; ring
      · intro y ⟨y0, y1⟩ p1 p2 q1 q2 r1 r2 hp1 hp2 hq1 hq2 hr1 hr2
        have k1 := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ w 0 + 13 / 50 * s 0 * y)
        have k2 := mul_le_mul_of_nonneg_left (y1.trans h1) s0
        have k5 := mul_le_mul_of_nonneg_left hp1 s0
        have k6 := mul_le_mul_of_nonneg_left hr1 s2
        have k3 := mul_nonpos_of_nonneg_of_nonpos w1 hq2
        have k7 := mul_nonneg s2 (sub_nonneg.2 y1)
        have k4 := mul_nonpos_of_nonneg_of_nonpos
          (by nlinarith : 0 ≤ w 2 + 13 / 50 * s 2 * S + -(13 / 50 * s 2) * y) hr2
        simp only [errM0, errM1, errM2]; norm_num; linarith
  have h := chord (g := fun y => Fd w s n f (S - y) y) (s := S) (M := errM w s n) (a := a) (b := b)
    (g1 := fun y => (B0 * (ang (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) (1 / 2 + 13 / 100 * S) (pX y) - Astar) + (A0 + B0 * y) * a1 y) +
      (B1 * (ang (1 / 2 + 13 / 100 * S) (pX y) (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) - Astar) + (A1 + B1 * y) * b1 y) +
      (B2 * (ang (pX y) (ct (3 / 5 * f) (1 / 2 + 13 / 100 * S) y) (1 / 2 + 13 / 100 * S) - Astar) + (A2 + B2 * y) * c1 y))
    (g2 := fun y => (2 * B0 * a1 y + (A0 + B0 * y) * a2 y) + (2 * B1 * b1 y + (A1 + B1 * y) * b2 y) +
      (2 * B2 * c1 y + (A2 + B2 * y) * c2 y))
    (fun y hy => by
      obtain ⟨⟨u1, -⟩, ⟨u2, -⟩, ⟨u3, -⟩⟩ := H y hy
      simp only [hAB]
      exact ((aff_d A0 B0 (u1.sub_const Astar)).add (aff_d A1 B1 (u2.sub_const Astar))).add
        (aff_d A2 B2 (u3.sub_const Astar)))
    (fun y hy => by
      obtain ⟨⟨u1, v1, -⟩, ⟨u2, v2, -⟩, ⟨u3, v3, -⟩⟩ := H y hy
      exact ((aff_d1 A0 B0 (u1.sub_const Astar) v1).add (aff_d1 A1 B1 (u2.sub_const Astar) v2)).add
        (aff_d1 A2 B2 (u3.sub_const Astar) v3))
    (fun y hy => by
      obtain ⟨⟨-, -, p1, p2⟩, ⟨-, -, q1, q2⟩, ⟨-, -, r1, r2⟩⟩ := H y hy
      exact hM y hy _ _ _ _ _ _ p1 p2 q1 q2 r1 r2)
    ha hb hS.symm h0
  have e : S - b = a := by rw [hS]; ring
  simpa only [sub_zero, sub_self, e] using h

/-! ### Ray `A` -/

theorem domA {l x : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) (hx : x ∈ Icc (0 : ℝ) 1) :
    Dom l (1 / 2) (pX x) := by
  have e : pX x = 1 / 2 + 13 / 100 * x := rfl
  exact ⟨hl, hl', le_rfl, by norm_num, by linarith [hx.1], by linarith [hx.2]⟩

/-- `Z U` and its two derivatives along ray `A` -/
noncomputable def L1 (l : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ := 13 / 100 * (Zf l (1 / 2) (pX x) * U (pX x))
noncomputable def L2 (l : ℝ) (U U1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  13 / 100 * (13 / 100 * (Zf l (1 / 2) (pX x) * (U1 (pX x) + Hf l (1 / 2) (pX x) * U (pX x))))
noncomputable def L3 (l : ℝ) (U U1 U2 : ℝ → ℝ) (x : ℝ) : ℝ :=
  13 / 100 * (13 / 100 * (13 / 100 * (Zf l (1 / 2) (pX x) * (U2 (pX x)
    + 2 * Hf l (1 / 2) (pX x) * U1 (pX x)
    + (3 * Hf l (1 / 2) (pX x) ^ 2 + be l (1 / 2) (pX x)) * U (pX x)))))

theorem L1_d {l x : ℝ} {U U1 : ℝ → ℝ} (d : Dom l (1 / 2) (pX x))
    (h1 : HasDerivAt U (U1 (pX x)) (pX x)) : HasDerivAt (L1 l U) (L2 l U U1 x) x :=
  (comp_pX (g := fun Y => Zf l (1 / 2) Y * U Y) (ZU1 d h1)).const_mul (13 / 100)
theorem L2_d {l x : ℝ} {U U1 U2 : ℝ → ℝ} (d : Dom l (1 / 2) (pX x))
    (h1 : HasDerivAt U (U1 (pX x)) (pX x)) (h2 : HasDerivAt U1 (U2 (pX x)) (pX x)) :
    HasDerivAt (L2 l U U1) (L3 l U U1 U2 x) x :=
  ((comp_pX (g := fun Y => Zf l (1 / 2) Y * (U1 Y + Hf l (1 / 2) Y * U Y)) (ZU2 d h1 h2)).const_mul
    (13 / 100)).const_mul (13 / 100)

/-- the function `-(C + J)` and its derivatives on `X = .5` -/
noncomputable def mCJ (l Y : ℝ) : ℝ := -(Cf l (1 / 2) Y + Jf l (1 / 2) Y)
noncomputable def mCJ1 (l Y : ℝ) : ℝ := -CJ1 l (1 / 2) Y
noncomputable def mCJ2 (l Y : ℝ) : ℝ := -CJ2 l (1 / 2) Y

/-- the derivatives at `x = 0` of the angles on ray `A` -/
noncomputable def dA1 (l : ℝ) : ℝ := L1 l (Sf l (1 / 2)) 0
noncomputable def dA2 (l : ℝ) : ℝ := L1 l (mCJ l) 0
noncomputable def dA3 (l : ℝ) : ℝ := L1 l (Nf l (1 / 2)) 0

theorem lineD1 {l x : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) (hx : x ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    HasDerivAt (fun y => ang (ta l y) (pX y) (1 / 2) - c) (L1 l (Sf l (1 / 2)) x) x ∧
    HasDerivAt (L1 l (Sf l (1 / 2))) (L2 l (Sf l (1 / 2)) (S1 l (1 / 2)) x) x ∧
    HasDerivAt (L2 l (Sf l (1 / 2)) (S1 l (1 / 2)))
      (L3 l (Sf l (1 / 2)) (S1 l (1 / 2)) (S2 l (1 / 2)) x) x := by
  have d := domA hl hl' hx
  refine ⟨?_, L1_d d (Sf_dY d), L2_d d (Sf_dY d) (S1_dY d)⟩
  have e : (fun y => ang (ta l y) (pX y) (1 / 2) - c) =
      fun y => ang (tl l (1 / 2) (pX y)) (1 / 2) (pX y) - c := by funext y; rw [ang_swap]; rfl
  rw [e]
  exact (comp_pX (g := fun Y => ang (tl l (1 / 2) Y) (1 / 2) Y) (al1_dY d)).sub_const c
theorem lineD2 {l x : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) (hx : x ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    HasDerivAt (fun y => ang (pX y) (1 / 2) (ta l y) - c) (L1 l (mCJ l) x) x ∧
    HasDerivAt (L1 l (mCJ l)) (L2 l (mCJ l) (mCJ1 l) x) x ∧
    HasDerivAt (L2 l (mCJ l) (mCJ1 l)) (L3 l (mCJ l) (mCJ1 l) (mCJ2 l) x) x := by
  have d := domA hl hl' hx
  refine ⟨?_, L1_d d (CJ_dY d).neg, L2_d d (CJ_dY d).neg (CJ1_dY d).neg⟩
  have e : (fun y => ang (pX y) (1 / 2) (ta l y) - c) =
      fun y => ang (pX y) (tl l (1 / 2) (pX y)) (1 / 2) - c := by funext y; rw [ang_swap]; rfl
  rw [e]
  exact (comp_pX (g := fun Y => ang Y (tl l (1 / 2) Y) (1 / 2)) (al3_dY d)).sub_const c
theorem lineD3 {l x : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) (hx : x ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    HasDerivAt (fun y => ang (1 / 2) (ta l y) (pX y) - c) (L1 l (Nf l (1 / 2)) x) x ∧
    HasDerivAt (L1 l (Nf l (1 / 2))) (L2 l (Nf l (1 / 2)) (N1 l (1 / 2)) x) x ∧
    HasDerivAt (L2 l (Nf l (1 / 2)) (N1 l (1 / 2)))
      (L3 l (Nf l (1 / 2)) (N1 l (1 / 2)) (N2' l (1 / 2)) x) x := by
  have d := domA hl hl' hx
  refine ⟨?_, L1_d d (Nf_dY d), L2_d d (Nf_dY d) (N1_dY d)⟩
  have e : (fun y => ang (1 / 2) (ta l y) (pX y) - c) =
      fun y => ang (1 / 2) (pX y) (tl l (1 / 2) (pX y)) - c := by funext y; rw [ang_swap]; rfl
  rw [e]
  exact (comp_pX (g := fun Y => ang (1 / 2) Y (tl l (1 / 2) Y)) (al2_dY d)).sub_const c

variable {l x : ℝ}

theorem rayA1 (c : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) (hx : x ∈ Icc (0 : ℝ) 1) :
    -(0.015 * (x ^ 2 * (1 - x))) ≤ Er (fun y => ang (ta l y) (pX y) (1 / 2) - c) (dA1 l) x := by
  refine er_const (fun y hy => (lineD1 hl hl' hy c).1) (fun y hy => (lineD1 hl hl' hy c).2.1)
    (fun y hy => (lineD1 hl hl' hy c).2.2) (fun y hy => ?_) hx
  have := (line_al1 (domA hl hl' hy)).2
  simp only [L3]; norm_num; linarith

theorem rayA1v (c : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) (hx : x ∈ Icc (0 : ℝ) 1) :
    -(0.015 * (x ^ 2 * (1 - x))) ≤ 13 / 50 *
      Er (fun y => y * (ang (ta l y) (pX y) (1 / 2) - c)) (ang (ta l 0) (pX 0) (1 / 2) - c) x := by
  have h := er_const (c := 0.015)
    (fun y hy => aff_d 0 (13 / 50) (lineD1 hl hl' hy c).1)
    (fun y hy => aff_d1 0 (13 / 50) (lineD1 hl hl' hy c).1 (lineD1 hl hl' hy c).2.1)
    (fun y hy => aff_d2 0 (13 / 50) (lineD1 hl hl' hy c).2.1 (lineD1 hl hl' hy c).2.2)
    (fun y hy => ?_) hx
  · simp only [Er, ta] at h ⊢; linarith
  · obtain ⟨k2, k3⟩ := line_al1 (domA hl hl' hy)
    have k4 := mul_le_mul_of_nonneg_left k3.le hy.1
    have := hy.2
    simp only [L2, L3]; norm_num at k2 k4 ⊢; linarith

theorem rayA2 (c : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ Er (fun y => ang (pX y) (1 / 2) (ta l y) - c) (dA2 l) x := by
  refine er_nonneg (fun y hy => (lineD2 hl hl' hy c).1) (fun y hy => (lineD2 hl hl' hy c).2.1)
    (fun y hy => (lineD2 hl hl' hy c).2.2) (fun y hy => ?_) hx
  have d := domA hl hl' hy
  have := mul_pos (Zf_pos d) (al3_3 d)
  simp only [L3, mCJ, mCJ1, mCJ2]; linarith

theorem rayA3 (c : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ Er (fun y => ang (1 / 2) (ta l y) (pX y) - c) (dA3 l) x := by
  refine er_nonneg (fun y hy => (lineD3 hl hl' hy c).1) (fun y hy => (lineD3 hl hl' hy c).2.1)
    (fun y hy => (lineD3 hl hl' hy c).2.2) (fun y hy => ?_) hx
  have d := domA hl hl' hy
  have := mul_neg_of_pos_of_neg (Zf_pos d) (line_al2_3 d)
  simp only [L3]; linarith

theorem rayA3v (c : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 3 / 5) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ Er (fun y => y * (ang (1 / 2) (ta l y) (pX y) - c)) (ang (1 / 2) (ta l 0) (pX 0) - c) x := by
  have h := er_nonneg
    (fun y hy => aff_d 0 1 (lineD3 hl hl' hy c).1)
    (fun y hy => aff_d1 0 1 (lineD3 hl hl' hy c).1 (lineD3 hl hl' hy c).2.1)
    (fun y hy => aff_d2 0 1 (lineD3 hl hl' hy c).2.1 (lineD3 hl hl' hy c).2.2)
    (fun y hy => ?_) hx
  · simp only [Er, ta] at h ⊢; linarith
  · have d := domA hl hl' hy
    have k2 := mul_neg_of_pos_of_neg (Zf_pos d) (al2_2 d (Or.inr rfl))
    have k3 := mul_nonpos_of_nonneg_of_nonpos hy.1
      (mul_neg_of_pos_of_neg (Zf_pos d) (line_al2_3 d)).le
    simp only [L2, L3]; linarith

/-- the mixed entries `F_{OA}` are half these derivatives -/
theorem mixA_facts {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) :
    mixInc 0 0.065 0 0 f = dA1 (3 / 5 * f) / 2 ∧
    mixInc 1 0.065 1.5 0 f = dA2 (3 / 5 * f) / 2 ∧
    mixInc 1 0.065 (-0.5) 1 f = dA3 (3 / 5 * f) / 2 := by
  have e0 : pX 0 = 1 / 2 := by simp [pX]
  have eD : gramD (lt 0 0 f) (1 / 2) (1 / 2) = Dd (3 / 5 * f) (1 / 2) (1 / 2) := by
    have : lt 0 0 f = tl (3 / 5 * f) (1 / 2) (1 / 2) := by simp only [lt, tl]; ring
    rw [this]; rfl
  simp only [mixInc, dA1, dA2, dA3, L1, mCJ, e0, Zf, ← eD]
  generalize √(gramD (lt 0 0 f) (1 / 2) (1 / 2)) = S
  clear eD e0
  obtain ⟨T, rfl⟩ : ∃ T : ℝ, f = (38 / 27 - T) * (5 / 3) := ⟨38 / 27 - 3 / 5 * f, by ring⟩
  have hT : T ≠ 0 := by intro h; subst h; norm_num at hf'
  have hT' : 2 - T ≠ 0 := by intro h; have : T = 2 := by linarith
                             subst this; norm_num at hf
  have e : lt 0 0 ((38 / 27 - T) * (5 / 3)) = T - 1 := by simp only [lt]; ring
  have p : pp (3 / 5 * ((38 / 27 - T) * (5 / 3))) (1 / 2) (1 / 2) = 2 - T := by simp only [pp]; ring
  have q : 1 + tl (3 / 5 * ((38 / 27 - T) * (5 / 3))) (1 / 2) (1 / 2) = T := by simp only [tl]; ring
  have e2 : 1 + (T - 1) = T := by ring
  rw [e, e2]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Sf, Nf, Af, Bf, Cf, Jf, p, q, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rw [div_eq_mul_inv] <;> generalize S⁻¹ = Z <;> field_simp <;> ring

theorem dev_a (f x : ℝ) : dev 0 x 0 f = ang (ta (3 / 5 * f) x) (pX x) (1 / 2) - Astar ∧
    dev 1 x 0 f = ang (pX x) (1 / 2) (ta (3 / 5 * f) x) - Astar ∧
    dev 2 x 0 f = ang (1 / 2) (ta (3 / 5 * f) x) (pX x) - Astar := by
  have h1 : lt x 0 f = ta (3 / 5 * f) x := by simp only [lt, ta, tl, pX]; ring
  have h2 : lX x 0 = pX x := by simp only [lX, pX]; ring
  have h3 : lY 0 = 1 / 2 := by simp only [lY]; norm_num
  rw [← h1, ← h2, ← h3]; exact ⟨rfl, rfl, rfl⟩

theorem dev_b (f x : ℝ) : dev 0 0 x f = ang (bt (3 / 5 * f) x) (pX x) (pX x) - Astar ∧
    dev 1 0 x f = ang (pX x) (pX x) (bt (3 / 5 * f) x) - Astar ∧
    dev 2 0 x f = ang (pX x) (pX x) (bt (3 / 5 * f) x) - Astar := by
  have h1 : lt 0 x f = bt (3 / 5 * f) x := by simp only [lt, bt, tl, pX]; ring
  have h2 : lX 0 x = pX x := by simp only [lX, pX]; ring
  have h3 : lY x = pX x := lY_c x
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, ← h2]; nth_rw 2 [h2]; rw [← h3]; rfl
  · rw [← h1, ← h2]; nth_rw 2 [h2]; rw [← h3]; rfl
  · rw [ang_swap, ← h1]; nth_rw 1 [← h3]; rw [← h2]; rfl

theorem rayA_F {w s : Fin 3 → ℝ} (n : Fin 3) {f x : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (hx : x ∈ Icc (0 : ℝ) 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    (1 - x) ^ 2 * entW w s n 0 f + 2 * x * (1 - x) * entW w s n 3 f + x ^ 2 * entW w s n 1 f
      - errA w s * (x ^ 2 * (1 - x)) ≤ Fd w s n f x 0 := by
  have h0 : (0 : ℝ) ≤ 3 / 5 * f := by linarith
  have h1 : 3 / 5 * f ≤ 3 / 5 := by linarith
  have r1 := rayA1 Astar h0 h1 hx
  have r1v := rayA1v Astar h0 h1 hx
  have r2 := rayA2 Astar h0 h1 hx
  have r3 := rayA3 Astar h0 h1 hx
  have r3v := rayA3v Astar h0 h1 hx
  obtain ⟨m1, m2, m3⟩ := mixA_facts hf hf'
  simp only [Er, ← (dev_a f _).1, ← (dev_a f _).2.1, ← (dev_a f _).2.2] at r1 r1v r2 r3 r3v
  generalize dA1 (3 / 5 * f) = d1 at *
  generalize dA2 (3 / 5 * f) = d2 at *
  generalize dA3 (3 / 5 * f) = d3 at *
  have k1 := mul_nonneg (hw 0) (sub_nonneg.2 r1)
  have k1v := mul_nonneg (hs 0) (sub_nonneg.2 r1v)
  have k2 := mul_nonneg (hw 1) r2
  have k3 := mul_nonneg (hw 2) r3
  have k3v := mul_nonneg (hs 2) r3v
  have k4 := mul_nonneg (hs 0) (mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx.2))
  norm_num at k1 k1v k2 k3 k3v
  obtain rfl | rfl | rfl := n3 n <;>
    simp only [Fd, errA, Fin.sum_univ_three, ent00, ent01, ent02, ent10, ent11, ent12, ent20, ent21, ent22, ent30, ent31, ent32, ent40, ent41, ent42, entW0, entW1, entW2, entW3, entW4, lf00, lf01, lf02, lf10, lf11, lf12, lf20, lf21, lf22, m1, m2, m3] <;> norm_num <;> linarith

/-! ### The determinant and the third angle -/

theorem gramLower : GramLower := by
  intro l X Y hl hl' h1 h2 h3 h4
  norm_num at hl' h1 h2 h3 h4 ⊢
  exact (by norm_num : (7 / 40 : ℝ) = 175 / 1000) ▸ Dd_gt ⟨hl, hl', h1, h2, h3, h4⟩

theorem longDetPos : LongDetPos := by
  intro a b f ha hb hab hf hf'
  have h := gramLower (0.6 * f) (lX a b) (lY b) (by positivity) (by linarith)
    (by simp only [lX]; linarith) (by simp only [lX]; linarith)
    (by simp only [lY]; linarith) (by simp only [lY]; linarith)
  have e : tl (0.6 * f) (lX a b) (lY b) = lt a b f := by simp only [tl, lt, lX, lY]; ring
  rw [e] at h; linarith

/-- `α₃' = -Z (C + J) < 0` -/
theorem angle3Anti : Angle3Anti := by
  intro l X Y Y' hl hl' h1 h2 h3 h4
  norm_num at hl' h1 h4
  refine anti_of (g := fun Y => ang Y (tl l X Y) X)
    (g' := fun Y => Zf l X Y * -(Cf l X Y + Jf l X Y)) (fun y hy => ?_) (fun y hy => ?_) h2
  · exact al3_dY ⟨hl, hl', by linarith, h4, h1.trans hy.1, by linarith [hy.2]⟩
  · have d : Dom l X y := ⟨hl, hl', by linarith, h4, h1.trans hy.1, by linarith [hy.2]⟩
    have := mul_pos (Zf_pos d) (add_pos (Cf_pos d) (Jf_pos d))
    linarith

end KeplerHand.Ch17
