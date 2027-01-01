module

public import KeplerHand.Ch8A.Below2

/-! Chapter 8, Section 2, "Below the switch", part 3: the displacement `L`, its range, the skew
integral and the inequality for `R(t)` in terms of `M`, `λ`, `Q`. -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Supported

section
variable {a b c X Y t : ℝ}

/-! ### Reference angles, (13) -/
theorem ref13 (h : Two a b c X Y) :
    π - Astar - (√2 / 3 * (X + Y - 1) - 0.169 * (X + Y - 1) ^ 2) - 0.16 * qs X Y ^ 2
      ≤ ang (X + Y - 1) X Y ∧
    ∃ J, 0.9428 ≤ J ∧ J ≤ 0.99 ∧
      ang X Y (X + Y - 1) - ang Y (X + Y - 1) X = J * qs X Y := by
  obtain ⟨-, -, h1, J, j1, j2, j3⟩ := Ch2B.refAngles sgnArctan (X := X) (Y := Y) (by linarith [h.X0])
    (by linarith [h.X1]) (by linarith [h.Y0]) (by linarith [h.Y1]) h.v0 (by linarith [h.v1])
    (qs_15 h)
  refine ⟨?_, J, j1, by linarith [h.v1], j3⟩
  unfold qs
  have h0 := h.v0; have h2 := h.v1
  nlinarith [mul_nonneg (sq_nonneg (X + Y - 1)) (sub_nonneg.2 h2)]
theorem ref13' (h : Two a b c X Y) :
    π - Astar - (√2 / 3 * (X + Y - 1) - 0.1964 * (X + Y - 1) ^ 2 + 0.103 * (X + Y - 1) ^ 3)
      - 0.16 * qs X Y ^ 2 ≤ ang (X + Y - 1) X Y :=
  (Ch2B.refAngles sgnArctan (X := X) (Y := Y) (by linarith [h.X0])
    (by linarith [h.X1]) (by linarith [h.Y0]) (by linarith [h.Y1]) h.v0 (by linarith [h.v1])
    (qs_15 h)).2.2.1

/-! ### (14): `L ≤ .26 + 1.2 (a+y)` -/
/-- `b_j ≤ B(X)` at height at least `.63`, with `B(.5) < 1.0834` and `B' < .71` (Chapter 2,
"Range of the displacement"). -/
theorem b_side {x y z : ℝ} (hh : HeightGe 0.63 x y z) (h0 : 0.5 ≤ x) (h1 : x ≤ 0.63) (hy : y < 1)
    (hz : z < 1) : sgnAng x y z ≤ 1.0834 + 0.71 * (x - 0.5) := by
  obtain ⟨h, x₁, x₂, x₃, h63, h1', H, e1, e2, e3⟩ := circleExists 0.63 x y z
    (by norm_num) (by norm_num) (by linarith) hy hz hh
  obtain ⟨-, -, B, -, -⟩ := circleFormulas h x₁ x₂ x₃ (by linarith) h1' H
  rw [← e1, ← e2, ← e3] at B
  have b := Ch2B.circB_le_BX h63 h1' H.1
  rw [← B, ← e1] at b
  exact b.trans (Ch2B.BX_le h0 (by linarith))

theorem L_hi (h : Two a b c X Y) (ht : TriDots t X Y) (hh : HeightGe 0.63 t X Y) :
    ang t X Y - ang (X + Y - 1) X Y ≤ 0.26 + 1.2 * (a + (b + c) / 2) := by
  have h1 := b_side (heightGe_rot hh) h.X0 h.X1 ht.hi₃ ht.hi₁
  have h2 := b_side (heightGe_rot (heightGe_rot hh)) h.Y0 h.Y1 ht.hi₁ ht.hi₂
  have h3 := ref13' h
  have h4 := qs_v h
  have h5 : qs X Y ^ 2 ≤ (1.15 * (X + Y - 1)) ^ 2 := by
    rw [← sq_abs]; gcongr
  have h0 := h.v0; have hv1 := h.v1; have h6 := h.vlin
  rw [ang_eq_sgn t X Y]
  have := pi_gt; have := Astar_lt
  have h7 := sqrt_two_lt
  have h8 : √2 / 3 * (X + Y - 1) ≤ 0.47141 * (X + Y - 1) := by gcongr; linarith
  have h9 : (X + Y - 1) ^ 3 ≤ 0.26 ^ 2 * (X + Y - 1) := by nlinarith [mul_nonneg h0 h0]
  nlinarith

/-! ### (15): `L ≥ -N` -/
/-- "use (15) as in Chapter 7": `-L ≤ 2(t-v)/(F(v)+F(t))`, and `F(t) ≥ F(v)` on `[v, .39]` because
`2XY - v > .49`. -/
theorem F_ge (h : Two a b c X Y) (hv : X + Y - 1 ≤ t) (ht : t ≤ 0.39) :
    √(gramD (X + Y - 1) X Y) ≤ √(gramD t X Y) := by
  apply sqrt_le_sqrt
  have h1 : 0.49 < 2 * (X * Y) - (X + Y - 1) := by
    have e : 2 * (X * Y) - (X + Y - 1) = (1 + (X + Y - 1) ^ 2 - (Y - X) ^ 2) / 2 := by ring
    have d : (Y - X) ^ 2 ≤ 0.13 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.2 ⟨by linarith [h.X1, h.Y0], by linarith [h.X0, h.Y1]⟩) 2
    rw [e]; linarith [sq_nonneg (X + Y - 1)]
  have e : gramD t X Y - gramD (X + Y - 1) X Y =
      (t - (X + Y - 1)) * (2 * (X * Y) - (X + Y - 1) - t) := by unfold gramD; ring
  have := mul_nonneg (sub_nonneg.2 hv)
    (by linarith : 0 ≤ 2 * (X * Y) - (X + Y - 1) - t)
  linarith

theorem L_lo (h : Two a b c X Y) (ht : TriDots t X Y) {N T : ℝ} (hT : t ≤ T) (hT1 : T ≤ 0.39) (hN0 : 0 ≤ N)
    (hN1 : N ≤ 1) (hTN : T ≤ 0.707 * N) : -N ≤ ang t X Y - ang (X + Y - 1) X Y := by
  have hv0 := h.v0
  rcases le_total (X + Y - 1) t with hv | hv
  · have hS : Ch2B.Setup X Y t := ⟨by linarith [h.X0], by linarith [h.X1], by linarith [h.Y0],
      by linarith [h.Y1], hv0, ht.lo₁, ht.hi₁, ht.pos⟩
    have h1 := hS.chord.1 hv
    have h2 := F_ge h hv (hT.trans hT1)
    have h3 := (F0_bounds h).1
    have h4 : 2 * (t - (X + Y - 1)) / (√(gramD (X + Y - 1) X Y) + √(gramD t X Y)) ≤ N := by
      have hv1 := h.v1
      rw [div_le_iff₀ (by linarith)]
      have k1 : N * (2 * (0.707 - 0.61 * (X + Y - 1))) ≤
          N * (√(gramD (X + Y - 1) X Y) + √(gramD t X Y)) :=
        mul_le_mul_of_nonneg_left (by linarith) hN0
      have k2 : 0 ≤ (1 - N) * (X + Y - 1) := mul_nonneg (by linarith) hv0
      linarith
    linarith
  · have := angAntitone t (X + Y - 1) X Y hv
    linarith

/-! ### The skew integral -/
theorem F_le (h : Two a b c X Y) {τ : ℝ} (hτ : -1 < τ) : √(gramD τ X Y) ≤ 0.75 := by
  rw [sqrt_le_left (by norm_num), gram_eq]
  have h3 := @Two.H3 X Y; have hv0 := h.v0; have hv1 := h.v1; have H0 := h.H0
  have m : 2 * (1 + τ) * ((1 - X) * (1 - Y)) ≤ 2 * (1 + τ) * ((1 - (X + Y - 1)) ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  refine (sub_le_sub_right m _).trans ?_
  generalize X + Y - 1 = v at *
  have e1 : (1 + τ) * (1 - v) ^ 2 = (1 + v) * (1 - v) ^ 2 + (τ - v) * (1 - v) ^ 2 := by ring
  have e2 : (1 + v) * (1 - v) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hv0 (sub_nonneg.2 hv1)]
  have e3 : ((1 - v) ^ 2) ^ 2 ≤ 1 := by
    have : (1 - v) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 - v)]
  nlinarith [sq_nonneg ((τ - v) - (1 - v) ^ 2 / 4)]

/-- `Z_j - Z_k` -/
noncomputable def Es (X Y t : ℝ) : ℝ := ang X Y t - ang Y t X
theorem Es_deriv {τ : ℝ} (hT : TriDots τ X Y) :
    HasDerivAt (Es X Y) ((Y - X) / ((1 - τ) * √(gramD τ X Y))) τ := by
  have d1 := angDeriv₃ X Y τ hT.rot
  have d2 := angDeriv₂ Y τ X hT.rot.rot
  refine (d1.sub d2).congr_deriv ?_
  rw [show gramD X Y τ = gramD τ X Y from gramD_rot _ _ _,
    show gramD Y τ X = gramD τ X Y by rw [gramD_rot, gramD_rot]]
  have hF := hT.sqrt_pos
  have h1 : 0 < 1 - τ := by linarith [hT.hi₁]
  have h2 : 0 < 1 + τ := by linarith [hT.lo₁]
  rw [show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring]
  field_simp; ring

theorem skew_fn {δ κ D : ℝ} (h : Two a b c X Y) {τ : ℝ} (hT : TriDots τ X Y) :
    HasDerivAt (fun τ => δ * (Es X Y τ + qs X Y * ang τ X Y)
        + D * κ * (ang τ X Y - ang (X + Y - 1) X Y) ^ 2)
      ((δ * qs X Y * (τ - (X + Y - 1)) / (1 - τ)
        + 2 * D * κ * (ang (X + Y - 1) X Y - ang τ X Y)) / √(gramD τ X Y)) τ := by
  have d1 := Es_deriv hT
  have d2 := angDeriv₁ τ X Y hT
  refine ((((d1.add (d2.const_mul (qs X Y))).const_mul δ).add
    (((d2.sub_const (ang (X + Y - 1) X Y)).pow 2).const_mul (D * κ)))).congr_deriv ?_
  have hF := hT.sqrt_pos
  have h1 : 0 < 1 - τ := by linarith [hT.hi₁]
  have h2 : 1 - (X + Y - 1) ≠ 0 := by linarith [h.v1]
  have e : Y - X = qs X Y * (1 - (X + Y - 1)) := by unfold qs; field_simp
  rw [e]; field_simp; push_cast; ring

theorem skew (h : Two a b c X Y) (ht : TriDots t X Y) (ht6 : t ≤ 0.63) {δ κ D m : ℝ}
    (hm0 : 0 < m) (hm : m ≤ 0.74) (hmt : t ≤ 1 - m) (hD : 0 ≤ D) (hδ : -(δ * qs X Y) ≤ D)
    (hκ : κ = 0.75 / (2 * m)) :
    δ * Es X Y (X + Y - 1) - δ * qs X Y * (ang t X Y - ang (X + Y - 1) X Y)
      - D * κ * (ang t X Y - ang (X + Y - 1) X Y) ^ 2 ≤ δ * Es X Y t := by
  have hv1 := h.v1
  have eκ : 2 * D * κ = 0.75 * (D / m) := by rw [hκ]; field_simp
  rcases le_total (X + Y - 1) t with hle | hle
  · have hs := tri_above h ht6
    have g : ∀ τ ∈ Set.Icc (X + Y - 1) t,
        (τ - (X + Y - 1)) / 0.75 ≤ ang (X + Y - 1) X Y - ang τ X Y := by
      intro τ hτ
      have := le_of_deriv_nonneg (f := fun x => -ang x X Y - x / 0.75)
        (f' := fun x => -(-1 / √(gramD x X Y)) - 1 / 0.75) hτ.1
        (fun x hx => ((angDeriv₁ x X Y (hs x ⟨hx.1, hx.2.trans hτ.2⟩)).fun_neg).sub
          ((hasDerivAt_id x).div_const _)) (fun x hx => by
          have hT := hs x ⟨hx.1, hx.2.trans hτ.2⟩
          have := one_div_le_one_div_of_le hT.sqrt_pos (F_le h hT.lo₁)
          rw [neg_div, neg_neg]; linarith)
      have e : (τ - (X + Y - 1)) / 0.75 = τ / 0.75 - (X + Y - 1) / 0.75 := by ring
      linarith
    have key := le_of_deriv_nonneg hle (fun x hx => skew_fn (δ := δ) (κ := κ) (D := D) h (hs x hx))
      (fun x hx => by
        have hT := hs x hx
        refine div_nonneg ?_ (sqrt_nonneg _)
        have g1 := g x hx
        have h1 : 0 < 1 - x := by linarith [hT.hi₁]
        have h0 : 0 ≤ x - (X + Y - 1) := by linarith [hx.1]
        have h2 : (x - (X + Y - 1)) / (1 - x) ≤ (x - (X + Y - 1)) / m :=
          div_le_div_of_nonneg_left h0 hm0 (by linarith [hx.2])
        have h3 : 0 ≤ (x - (X + Y - 1)) / (1 - x) := by positivity
        have h4 : -D * ((x - (X + Y - 1)) / (1 - x)) ≤
            δ * qs X Y * ((x - (X + Y - 1)) / (1 - x)) :=
          mul_le_mul_of_nonneg_right (by linarith) h3
        have h5 := mul_le_mul_of_nonneg_left h2 hD
        have h6 : 0.75 * (D / m) * ((x - (X + Y - 1)) / 0.75) ≤
            0.75 * (D / m) * (ang (X + Y - 1) X Y - ang x X Y) :=
          mul_le_mul_of_nonneg_left g1 (by positivity)
        have e6 : 0.75 * (D / m) * ((x - (X + Y - 1)) / 0.75) = D * ((x - (X + Y - 1)) / m) := by
          field_simp
        rw [eκ, mul_div_assoc]; linarith)
    simp only [sub_self] at key
    linarith
  · have hs := tri_below h hle ht
    have g : ∀ τ ∈ Set.Icc t (X + Y - 1),
        ang (X + Y - 1) X Y - ang τ X Y ≤ (τ - (X + Y - 1)) / 0.75 := by
      intro τ hτ
      have := le_of_deriv_nonneg (f := fun x => -ang x X Y - x / 0.75)
        (f' := fun x => -(-1 / √(gramD x X Y)) - 1 / 0.75) hτ.2
        (fun x hx => ((angDeriv₁ x X Y (hs x ⟨hτ.1.trans hx.1, hx.2⟩)).fun_neg).sub
          ((hasDerivAt_id x).div_const _)) (fun x hx => by
          have hT := hs x ⟨hτ.1.trans hx.1, hx.2⟩
          have := one_div_le_one_div_of_le hT.sqrt_pos (F_le h hT.lo₁)
          rw [neg_div, neg_neg]; linarith)
      have e : (τ - (X + Y - 1)) / 0.75 = τ / 0.75 - (X + Y - 1) / 0.75 := by ring
      linarith
    have key := le_of_deriv_nonneg hle
      (fun x hx => (skew_fn (δ := δ) (κ := κ) (D := D) h (hs x hx)).fun_neg)
      (fun x hx => by
        have hT := hs x hx
        rw [← neg_div]
        refine div_nonneg ?_ (sqrt_nonneg _)
        have g1 := g x hx
        have h1 : 0 < 1 - x := by linarith [hT.hi₁]
        have h0 : 0 ≤ (X + Y - 1) - x := by linarith [hx.2]
        have h2 : ((X + Y - 1) - x) / (1 - x) ≤ ((X + Y - 1) - x) / m :=
          div_le_div_of_nonneg_left h0 hm0 (by linarith [hx.2])
        have h3 : 0 ≤ ((X + Y - 1) - x) / (1 - x) := by positivity
        have h4 : -D * (((X + Y - 1) - x) / (1 - x)) ≤
            δ * qs X Y * (((X + Y - 1) - x) / (1 - x)) :=
          mul_le_mul_of_nonneg_right (by linarith) h3
        have h5 := mul_le_mul_of_nonneg_left h2 hD
        have h6 : 0.75 * (D / m) * (ang (X + Y - 1) X Y - ang x X Y) ≤
            0.75 * (D / m) * ((x - (X + Y - 1)) / 0.75) :=
          mul_le_mul_of_nonneg_left g1 (by positivity)
        have e6 : 0.75 * (D / m) * ((x - (X + Y - 1)) / 0.75) =
            -(D * (((X + Y - 1) - x) / m)) := by
          field_simp; ring
        have e7 : δ * qs X Y * ((x - (X + Y - 1)) / (1 - x)) =
            -(δ * qs X Y * (((X + Y - 1) - x) / (1 - x))) := by ring
        rw [eκ, mul_div_assoc, e7]; linarith)
    simp only [sub_self] at key
    linarith

/-! ### `R(t)` against `R(v)` -/
theorem L_b (h : Two a b c X Y) (ht : TriDots t X Y) (ht2 : t ≤ 0.37) :
    ang t X Y - ang (X + Y - 1) X Y = -sgnAng t X Y - Ar (rr X Y) (sgnAng t X Y) := by
  apply L_eq trigLibBelow h (tri_v h)
  rcases le_total (X + Y - 1) t with hle | hle
  · rw [Set.uIcc_of_le hle]; exact tri_above h (by linarith)
  · rw [Set.uIcc_of_ge hle]; exact tri_below h hle ht

/-- `|b_i| ≤ .589`: "for `L > 0` by the planar complement bound, and `|b_i| ≤ |L| ≤ .53` for `L < 0`" -/
theorem b_abs (h : Two a b c X Y) (ht : TriDots t X Y) (ht2 : t ≤ 0.37)
    (hh : HeightGe 0.63 t X Y) : |sgnAng t X Y| ≤ 0.589 := by
  have hs := b_sign ht
  rcases le_or_gt 0 (sgnAng t X Y) with hb | hb
  · -- `b_i ≥ 0`, that is `L ≤ 0`
    have hA : 0 ≤ Ar (rr X Y) (sgnAng t X Y) := by
      have r0 := h.r2.1
      have := le_of_deriv_nonneg (f := Ar (rr X Y)) hb (fun x _ => Ar_deriv _ x) (fun x hx => by
        have : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1
          (by linarith [hx.2, (sgnRange t X Y ht).2, pi_pos])
        have := r0.le
        unfold Ig; positivity)
      simpa using this
    have hL := L_lo h ht (N := 0.53) ht2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := L_b h ht ht2
    rw [abs_of_nonneg hb]; linarith
  · rw [abs_of_neg hb]
    exact (neg_sgn_le (by linarith) h.X1 h.Y1 hh).le

/-- The displayed inequality before (R4), in the case of general `M, λ, δ, Q`. The transfer term is
added by the caller. -/
theorem displaced (h : Two a b c X Y) (ht : TriDots t X Y) (ht2 : t ≤ 0.37)
    (hh : HeightGe 0.63 t X Y) {M l δ D m κ Q g : ℝ}
    (hm0 : 0 < m) (hm : m ≤ 0.74) (hmt : t ≤ 1 - m) (hD0 : 0 ≤ D) (hδ : -(δ * qs X Y) ≤ D)
    (hκ : κ = 0.75 / (2 * m)) (hg : g * ((1 + (X + Y - 1)) ^ (1 / 3 : ℝ)) ^ 2 ≤ l) (hg0 : 0 ≤ g)
    (hQ : Q + D * κ ≤ g * 0.578 * 0.06) :
    δ * Es X Y (X + Y - 1) + (M - l * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) - δ * qs X Y)
        * (ang t X Y - ang (X + Y - 1) X Y) + Q * (ang t X Y - ang (X + Y - 1) X Y) ^ 2
      ≤ M * (ang t X Y - ang (X + Y - 1) X Y) + l * (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y
        + δ * Es X Y t := by
  have hs := skew h ht (by linarith) hm0 hm hmt hD0 hδ hκ
  have hW := h.W0
  have h1 : 0 < 1 + t := by linarith [ht.lo₁]
  obtain ⟨r0, -, r2, rF⟩ := h.r2
  obtain ⟨-, -, r3⟩ := rho_facts trigLibBelow h ht
  have eL := L_b h ht ht2
  have hb := b_abs h ht ht2 hh
  have hF := F0_578 h
  rw [show 1 + (X + Y - 1) = X + Y by ring] at *
  set p := (X + Y) ^ (1 / 3 : ℝ) with hp
  have p0 : 0 < p := by positivity
  have p3 : p ^ 3 = X + Y := by
    rw [hp, ← rpow_natCast, ← rpow_mul hW.le]; norm_num
  obtain ⟨x, hx⟩ : ∃ x, x = ((1 + t) / (X + Y)) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x3 : x ^ 3 = (1 + t) / (X + Y) := by
    rw [hx, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have ex : (1 + t) ^ (1 / 3 : ℝ) = p * x := by
    rw [hp, hx, ← mul_rpow hW.le (by positivity)]; congr 1; field_simp
  have G := gain12 r0.le r2 hb x0 (x3.trans r3)
  rw [← eL] at G
  rw [ex]
  generalize ang t X Y - ang (X + Y - 1) X Y = L at *
  have l0 : 0 ≤ l := le_trans (by positivity) hg
  have G1 : l * p * (0.12 * rr X Y * L ^ 2) ≤ l * p * (x * sgnAng t X Y + L) := by gcongr
  have r4 : g * 0.578 * 0.06 ≤ l * p * (0.12 * rr X Y) := by
    have e : l * p * (0.12 * rr X Y) * p ^ 2 = l * 0.06 * √(gramD (X + Y - 1) X Y) := by
      rw [rF, ← p3]; ring
    have : g * 0.578 * 0.06 * p ^ 2 ≤ l * p * (0.12 * rr X Y) * p ^ 2 := by
      rw [e]
      calc g * 0.578 * 0.06 * p ^ 2 = (g * p ^ 2) * 0.06 * 0.578 := by ring
        _ ≤ l * 0.06 * √(gramD (X + Y - 1) X Y) := by gcongr
    exact le_of_mul_le_mul_right this (by positivity)
  have r5 := mul_le_mul_of_nonneg_right (hQ.trans r4) (sq_nonneg L)
  linarith
end
end KeplerHand.Hex
