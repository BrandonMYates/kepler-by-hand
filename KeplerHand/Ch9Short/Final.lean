module

public import KeplerHand.Contracts.Ch9A
public import KeplerHand.Ch9Short.Hand
public import KeplerHand.Ch9Short.AngleS
public import KeplerHand.Ch9Short.Near

/-! Chapter 9, Section 8: assembly of `ShortScore` and `NearScore`. -/

@[expose] public section

namespace KeplerHand.Ch9
open KeplerHand.Long KeplerHand.Short Real

section coeff
variable (x y z : Lab) (i : Fin 3)
theorem face_c : (face x y z).c = (dat x y z).c / 10000 := by simp [face, dat, cT_eq]
theorem face_w : (face x y z).w i = (dat x y z).w i / 10000 := by simp [face, dat, vert_eq]
theorem face_s : (face x y z).s i = (dat x y z).s i / 10000 := by simp [face, dat, vert_eq]
theorem face_g : (face x y z).g i = (dat x y z).g i / 10000 := by simp [face, dat, vert_eq]
theorem face_m : (face x y z).m i = (dat x y z).m i / 10000 := by simp [face, dat, vert_eq]
theorem face_P : (face x y z).P i = (dat x y z).P i / 10000 := by
  fin_cases i <;> simp [face, dat, price_eq]
theorem face_D : (face x y z).D i = (dat x y z).D i / 10000 := by
  fin_cases i <;> simp [face, dat, (edge_eq _ _ _).1]
theorem face_N₁ : (face x y z).N₁ i = (dat x y z).N i (i + 1) / 10000 := by
  fin_cases i <;> simp [face, dat, (edge_eq _ _ _).2.1]
theorem face_N₂ : (face x y z).N₂ i = (dat x y z).N i (i + 2) / 10000 := by
  fin_cases i <;> simp [face, dat, (edge_eq _ _ _).2.2]
theorem dat_N0 : (dat x y z).N i i = 0 := by fin_cases i <;> simp [dat]
end coeff

theorem f01 : (0 : Fin 3) + 1 = 1 := rfl
theorem f02 : (0 : Fin 3) + 2 = 2 := rfl
theorem f11 : (1 : Fin 3) + 1 = 2 := rfl
theorem f12 : (1 : Fin 3) + 2 = 0 := rfl
theorem f21 : (2 : Fin 3) + 1 = 0 := rfl
theorem f22 : (2 : Fin 3) + 2 = 1 := rfl

theorem pos_of_nonneg {a : ℝ} (h : 0 ≤ a) : pos a = a := max_eq_left h
theorem pos_of_nonpos {a : ℝ} (h : a ≤ 0) : pos a = 0 := max_eq_right h

/-- With every dot at least one half the score is the polynomial-angle score of `Mix.lean`. -/
theorem scoreWith_short (x y z : Lab) (t u : Fin 3 → ℝ) (ht : ∀ i, 0.5 ≤ t i) :
    scoreWith (face x y z) (fun i => pos (del t i)) t u =
      (dat x y z).score (fun i => t i - 0.5) u (del t) / 10000 := by
  have h1 : ∀ i, pos (0.5 - t i - 5 / 54) = 0 := fun i => pos_of_nonpos (by linarith [ht i])
  have h2 : ∀ i, pos (0.5 - t i) = 0 := fun i => pos_of_nonpos (by linarith [ht i])
  have h3 : ∀ i, pos (t i - 0.5) = t i - 0.5 := fun i => pos_of_nonneg (by linarith [ht i])
  simp only [scoreWith, trans, edgeT, h1, h2, h3, face_c, face_w, face_s, face_g, face_m, face_P,
    face_D, face_N₁, face_N₂, Dat.score, Dat.base, Dat.price, Fin.sum_univ_three,
    f01, f02, f11, f12, f21, f22, dat_N0]
  simp only [pos]
  push_cast
  ring

theorem lift_le {u : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ u i) (h : u 0 + u 1 + u 2 ≤ 0.26) (i) :
    u i ≤ 0.26 := by
  have a := h0 0; have b := h0 1; have c := h0 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The clipping coefficient `gᵢ - mᵢuᵢ` is nonnegative. -/
theorem clip_nonneg {x y z : Lab} (hf : IsFace x y z) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 0.26) (i) :
    0 ≤ (face x y z).g i - (face x y z).m i * v := by
  obtain ⟨j, k, h1, h2, h3⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by revert i; decide
  obtain ⟨-, -, a, b, -, -⟩ := dat_near x y z hf i j k h1 h2 h3
  have a' : (0 : ℝ) ≤ (dat x y z).m i := by exact_mod_cast a
  have b' : (26 * (dat x y z).m i : ℝ) ≤ 100 * (dat x y z).g i := by exact_mod_cast b
  rw [face_g, face_m]
  have := mul_le_mul_of_nonneg_left hv a'
  linarith

/-- A larger penalty lowers the score. -/
theorem scoreWith_anti {x y z : Lab} (hf : IsFace x y z) {γ γ' t u : Fin 3 → ℝ}
    (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 0.26) (h : ∀ i, γ i ≤ γ' i) :
    scoreWith (face x y z) γ' t u ≤ scoreWith (face x y z) γ t u := by
  unfold scoreWith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h i) (clip_nonneg hf (h0 i) (h1 i) i)
  simp only [Fin.sum_univ_three] at this ⊢
  linarith

theorem short_strong (ha : AngleRatio) (hm : RratMono) (hc : RratConcave)
    (x y z : Lab) (t u : Fin 3 → ℝ) (hf : IsFace x y z)
    (ht : ∀ i, 0.5 ≤ t i) (ht' : ∀ i, t i ≤ 0.63) (hu : ∀ i, 0 ≤ u i)
    (hU : u 0 + u 1 + u 2 ≤ 0.26) (hC : ∀ i, t i ≤ 0.5 + (u (i + 1) + u (i + 2)) / 2) :
    0 ≤ scoreWith (face x y z) (fun i => pos (del t i)) t u := by
  rw [scoreWith_short x y z t u ht]
  have c0 := hC 0; have c1 := hC 1; have c2 := hC 2
  simp only [f01, f02, f11, f12, f21, f22] at c0 c1 c2
  have other : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      j = i + 1 ∧ k = i + 2 ∨ j = i + 2 ∧ k = i + 1 := by decide
  refine div_nonneg ((dat x y z).score_nonneg (dat_good hf) (dat_price x y z hf) _ u _
    (fun i => ⟨by linarith [ht i], by linarith [ht' i]⟩) hu hU ?_ ?_) (by norm_num)
  · intro i j k h1 h2 h3
    have := hC i
    rcases other i j k h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · intro i j k h1 h2 h3
    have hs : (t i - 0.5) + (t j - 0.5) + (t k - 0.5) ≤ 0.26 := by
      have : t i + t j + t k = t 0 + t 1 + t 2 := by
        revert h1 h2 h3; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> intros <;> ring
      linarith
    have := angle_S ha hm hc (x := t i - 0.5) (y := t j - 0.5) (z := t k - 0.5)
      (by linarith [ht i]) (by linarith [ht' i]) (by linarith [ht j]) (by linarith [ht' j])
      (by linarith [ht k]) (by linarith [ht' k]) hs
    simp only [add_sub_cancel] at this
    refine this.trans (le_of_eq ?_)
    rcases other i j k h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · unfold del; rw [ang_swap]

/-- (3) with three short sides. -/
theorem shortScore (ha : AngleRatio) (hm : RratMono) (hc : RratConcave) : ShortScore := by
  intro x y z t u hf ht ht' hu hU hC
  exact (short_strong ha hm hc x y z t u hf ht ht' hu hU hC).trans
    (scoreWith_anti hf hu (lift_le hu hU) fun i => min_le_right _ _)

/-! ### The adjacent interval -/

theorem Astar_le_ang {a b c : ℝ} (hb : b ^ 2 < 1) (hc : c ^ 2 < 1)
    (h : a - b * c ≤ 0 ∨ 9 * (a - b * c) ^ 2 ≤ (1 - b ^ 2) * (1 - c ^ 2)) : Astar ≤ ang a b c := by
  unfold Astar ang
  apply arccos_le_arccos
  have p1 : 0 < 1 - b ^ 2 := by linarith
  have p2 : 0 < 1 - c ^ 2 := by linarith
  have : 0 < √(1 - b ^ 2) * √(1 - c ^ 2) := by positivity
  rw [div_le_iff₀ this]
  rcases h with h | h
  · linarith
  · have : 3 * (a - b * c) ≤ √(1 - b ^ 2) * √(1 - c ^ 2) := by
      rw [← sqrt_mul p1.le]
      exact le_sqrt_of_sq_le (by nlinarith)
    linarith

theorem ang_le_Astar {a b c : ℝ} (hb : b ^ 2 < 1) (hc : c ^ 2 < 1) (h0 : 0 ≤ a - b * c)
    (h : (1 - b ^ 2) * (1 - c ^ 2) ≤ 9 * (a - b * c) ^ 2) : ang a b c ≤ Astar := by
  unfold Astar ang
  apply arccos_le_arccos
  have p1 : 0 < 1 - b ^ 2 := by linarith
  have p2 : 0 < 1 - c ^ 2 := by linarith
  have : 0 < √(1 - b ^ 2) * √(1 - c ^ 2) := by positivity
  rw [le_div_iff₀ this]
  have : √(1 - b ^ 2) * √(1 - c ^ 2) ≤ 3 * (a - b * c) := by
    rw [← sqrt_mul p1.le]
    exact sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem del0_nonneg {t X Y : ℝ} (ht' : t ≤ 0.5) (hY : 0.5 ≤ Y) (hYX : Y ≤ X) (hX : X ≤ 0.63) :
    Astar ≤ ang t X Y := by
  norm_num at ht' hY hX
  refine Astar_le_ang (by nlinarith) (by nlinarith) ?_
  rcases le_total (t - X * Y) 0 with h | h
  · exact Or.inl h
  · right
    obtain ⟨a, rfl⟩ : ∃ a, X = 1/2 + a := ⟨X - 1/2, by ring⟩
    obtain ⟨b, rfl⟩ : ∃ b, Y = 1/2 + b := ⟨Y - 1/2, by ring⟩
    have hb : 0 ≤ b := by linarith
    have ha : 0 ≤ a := by linarith
    have ha' : a ≤ 13/100 := by linarith
    have hb' : b ≤ 13/100 := by linarith
    have h2 : (t - (1/2 + a) * (1/2 + b)) ^ 2 ≤ (1/2 - (1/2 + a) * (1/2 + b)) ^ 2 :=
      pow_le_pow_left₀ h (by linarith) 2
    set q := (a + b)/2 + a * b with hq
    have hab := mul_nonneg ha hb
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 15/100 := by rw [hq]; nlinarith
    have e : (1 - (1/2 + a)^2) * (1 - (1/2 + b)^2) - 9 * (1/2 - (1/2 + a) * (1/2 + b)) ^ 2
      = 5 * q - 8 * q ^ 2 - (a + b) - a ^ 2 - b ^ 2 := by rw [hq]; ring
    have : 0 ≤ 5 * q - 8 * q ^ 2 - (a + b) - a ^ 2 - b ^ 2 := by
      have i1 : q ^ 2 ≤ 15/100 * q := by nlinarith
      have i2 : a ^ 2 ≤ 13/100 * a := by nlinarith
      have i3 : b ^ 2 ≤ 13/100 * b := by nlinarith
      have i4 : (a + b)/2 ≤ q := by linarith
      linarith
    linarith

theorem del1_nonpos {t X Y : ℝ} (ht : 11 / 27 ≤ t) (ht' : t ≤ 0.5) (hY : 0.5 ≤ Y) (hYX : Y ≤ X)
    (hX : X ≤ 0.63) : ang X Y t ≤ Astar := by
  norm_num at ht' hY hX
  have h1 : 0 ≤ Y * (1 - t) := mul_nonneg (by linarith) (by linarith)
  refine ang_le_Astar (by nlinarith) (by nlinarith) (by linarith) ?_
  have h2 : (Y * (1 - t)) ^ 2 ≤ (X - Y * t) ^ 2 := pow_le_pow_left₀ h1 (by linarith) 2
  have h3 : (1 - Y ^ 2) * (1 + t) ≤ 9 * Y ^ 2 * (1 - t) := by nlinarith [mul_nonneg (sub_nonneg.2 hY) (sub_nonneg.2 ht')]
  have := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1 - t)
  nlinarith

theorem del2_nonpos {X Y : ℝ} (hY : 0.5 ≤ Y) (hYX : Y ≤ X) (hX : X ≤ 0.63) :
    ang Y (11 / 27) X ≤ Astar := by
  norm_num at hY hX
  refine ang_le_Astar (by norm_num) (by nlinarith) (by linarith) ?_
  have h2 : (1/2 - 11/27 * X) ^ 2 ≤ (Y - 11/27 * X) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

/-- On the interval the transfers and prices are affine in `t`. -/
theorem scoreWith_near (F : Face) (X Y : ℝ) (u : Fin 3 → ℝ) (hY : 0.5 ≤ Y) (hYX : Y ≤ X) :
    ∃ k₀ k₁ : ℝ, ∀ t γ, 11 / 27 ≤ t → t ≤ 0.5 → scoreWith F γ ![t, X, Y] u =
      (F.w 0 + F.s 0 * u 0) * (ang t X Y - Astar) + (F.w 1 + F.s 1 * u 1) * (ang X Y t - Astar)
      + (F.w 2 + F.s 2 * u 2) * (ang Y t X - Astar) - (F.g 0 - F.m 0 * u 0) * γ 0
      - (F.g 1 - F.m 1 * u 1) * γ 1 - (F.g 2 - F.m 2 * u 2) * γ 2 + (k₀ + k₁ * t) := by
  refine ⟨F.c + F.P 0 * u 0 + F.P 1 * u 1 + F.P 2 * u 2 + F.D 0 * 0.5
      + F.L 0 * (u 1 + u 2) * 0.5 + F.D 1 * (0.5 - X) + F.D 2 * (0.5 - Y)
      - (F.N₁ 1 * u 2 + F.N₂ 1 * u 0) * (X - 0.5) - (F.N₁ 2 * u 0 + F.N₂ 2 * u 1) * (Y - 0.5),
    -F.D 0 - F.L 0 * (u 1 + u 2), ?_⟩
  intro t γ h1 h2
  have a0 : pos (0.5 - t - 5 / 54) = 0 := pos_of_nonpos (by linarith)
  have a1 : pos (0.5 - X - 5 / 54) = 0 := pos_of_nonpos (by linarith)
  have a2 : pos (0.5 - Y - 5 / 54) = 0 := pos_of_nonpos (by linarith)
  have b0 : pos (0.5 - t) = 0.5 - t := pos_of_nonneg (by linarith)
  have b1 : pos (0.5 - X) = 0 := pos_of_nonpos (by linarith)
  have b2 : pos (0.5 - Y) = 0 := pos_of_nonpos (by linarith)
  have c0 : pos (t - 0.5) = 0 := pos_of_nonpos (by linarith)
  have c1 : pos (X - 0.5) = X - 0.5 := pos_of_nonneg (by linarith)
  have c2 : pos (Y - 0.5) = Y - 0.5 := pos_of_nonneg (by linarith)
  simp only [scoreWith, trans, edgeT, del, Fin.sum_univ_three, f01, f02, f11, f12, f21, f22,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a0, a1, a2, b0, b1, b2, c0, c1, c2]
  ring

set_option maxHeartbeats 2000000 in
/-- (3) on the adjacent interval. -/
theorem nearScore (ha : AngleRatio) (hm : RratMono) (hc : RratConcave)
    (d₁ : AngDeriv₁) (d₂ : AngDeriv₂) (d₃ : AngDeriv₃) (dG : GramDeriv)
    (cB : ContactBounds) (cS : ContactSmall) (hL : LiftTwo) (hK : LongScoreAtK) : NearScore := by
  intro x y z t X Y u hf ht ht' hY hYX hX hu hU cX cY
  have hu' := lift_le hu hU
  have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
  have g0 := clip_nonneg hf hu0 (hu' 0) 0
  have g1 := clip_nonneg hf hu1 (hu' 1) 1
  have g2 := clip_nonneg hf hu2 (hu' 2) 2
  obtain ⟨k₀, k₁, hs⟩ := scoreWith_near (face x y z) X Y u hY hYX
  have hKh : (11 / 27 : ℝ) ≤ 0.5 := by norm_num
  -- the endpoint `t = 1/2`
  have half : 0 ≤ scoreWith (face x y z) (fun i => pos (del ![0.5, X, Y] i)) ![0.5, X, Y] u := by
    refine short_strong ha hm hc x y z _ u hf ?_ ?_ hu hU ?_
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i; fin_cases i <;> simp <;> norm_num at * <;> linarith
    · have e1 := (cS (u 2) (u 0) hu2 hu0 (by linarith)).1
      have e2 := (cS (u 0) (u 1) hu0 hu1 (by linarith)).1
      have p1 := mul_nonneg hu2 hu0
      have p2 := mul_nonneg hu0 hu1
      intro i; fin_cases i
      · show (0.5 : ℝ) ≤ 0.5 + (u 1 + u 2) / 2
        linarith
      · show X ≤ 0.5 + (u 2 + u 0) / 2
        linarith
      · show Y ≤ 0.5 + (u 0 + u 1) / 2
        linarith
  rw [hs 0.5 _ hKh le_rfl] at half
  -- the endpoint `t = 11/27`
  have dK0 := del0_nonneg hKh hY hYX hX
  have endK : 0 ≤ scoreWith (face x y z) ![ang (11 / 27) X Y - Astar, 0, 0] ![11 / 27, X, Y] u := by
    set a := (X - Y) / 0.13 with had
    set b := (Y - 0.5) / 0.13 with hbd
    have ea : lX a b = X := by unfold lX; rw [had, hbd]; field_simp; ring
    have eb : lY b = Y := by unfold lY; rw [hbd]; field_simp; ring
    have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (by norm_num)
    have hab : a + b ≤ 1 := by
      rw [had, hbd, ← add_div, div_le_one (by norm_num)]; linarith
    have hdots : longDots a b 0 = ![11 / 27, X, Y] := by
      unfold longDots lt; rw [ea, eb]; simp
    obtain ⟨T, hXY, -⟩ := dots_near (t := 11 / 27) le_rfl hKh hY hYX hX
    have hPr : Priced ![11 / 27, lX a b, lY b] := by
      rw [ea, eb]
      refine ⟨T, ?_, ?_, ?_⟩
      · show 1.316 * ((1 - 11 / 27) * (1 - X) * (1 - Y)) ≤ gramD (11 / 27) X Y
        rw [gramD_eq]
        norm_num at hY hX ⊢
        have q1 : (1 - X) * (1 - Y) ≤ 1/2 * (1/2) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
        have q2 : (6031/10000)*(6031/10000) ≤ (1 - X^2)*(1 - Y^2) :=
          mul_le_mul (by nlinarith) (by nlinarith) (by norm_num) (by nlinarith)
        have q3 : (11/27 - X*Y)^2 ≤ (16/100)^2 :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) 2
        nlinarith
      · intro i; fin_cases i <;> simp <;> norm_num at * <;> linarith
      · intro i; fin_cases i <;> simp <;> norm_num at * <;> linarith
    have hLi : Lifts ![11 / 27, lX a b, lY b] u := by
      rw [ea, eb]
      refine ⟨hu, hU, ?_⟩
      intro i; fin_cases i
      · show (11 / 27 : ℝ) ≤ contact (1 + u 1) (1 + u 2)
        exact hKh.trans (cB _ _ hu1 (hu' 1) hu2 (hu' 2)).2.2.2.2.1
      · exact cX
      · exact cY
    obtain ⟨n, hn⟩ := hL x y z ![ang (11 / 27) X Y - Astar, 0, 0] u (11 / 27) a b hf ha0 hb0 hab
      hKh hPr (by intro i; fin_cases i <;> simp <;> linarith) hLi
    have h := hK x y z n a b hf ha0 hb0 hab
    rw [hdots] at h
    rw [ea, eb] at hn
    exact le_trans h hn
  rw [hs (11 / 27) _ le_rfl hKh] at endK
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero] at endK
  have dh0 := del0_nonneg (le_refl (0.5 : ℝ)) hY hYX hX
  have dh1 := del1_nonpos hKh le_rfl hY hYX hX
  have e0 : pos (del ![0.5, X, Y] 0) = ang 0.5 X Y - Astar := pos_of_nonneg (sub_nonneg.2 dh0)
  have e1 : pos (del ![0.5, X, Y] 1) = 0 := pos_of_nonpos (sub_nonpos.2 dh1)
  have e2 : pos (del ![0.5, X, Y] 2) = pos (ang Y 0.5 X - Astar) := rfl
  rw [e0, e1, e2] at half
  have dK2 := del2_nonpos hY hYX hX
  have dt0 := del0_nonneg ht' hY hYX hX
  have dt1 := del1_nonpos ht ht' hY hYX hX
  -- the minorant (N8)
  have low : scoreWith (face x y z) ![ang t X Y - Astar, 0, pos (ang Y t X - Astar)] ![t, X, Y] u ≤
      score (face x y z) ![t, X, Y] u := by
    refine scoreWith_anti hf hu hu' ?_
    intro i; fin_cases i
    · exact (min_le_right _ _).trans (le_of_eq (pos_of_nonneg (sub_nonneg.2 dt0)))
    · exact (min_le_right _ _).trans (le_of_eq (pos_of_nonpos (sub_nonpos.2 dt1)))
    · exact min_le_right _ _
  refine le_trans ?_ low
  rw [hs t _ ht ht']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero]
    at half ⊢
  -- weights
  have wt : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      0 < (face x y z).w i - (face x y z).g i ∧ 0 ≤ (face x y z).s i * u i ∧
      0 ≤ (face x y z).m i * u i ∧
      (face x y z).w i + (face x y z).s i * u i ≤ 50 * ((face x y z).w j - (face x y z).g j) ∧
      0.527 * ((face x y z).w k + (face x y z).s k * u k) ≤
        ((face x y z).w i - (face x y z).g i) + 0.908 * ((face x y z).w j - (face x y z).g j) := by
    intro i j k h1 h2 h3
    obtain ⟨a1, a2, a3, -, a5, a6⟩ := dat_near x y z hf i j k h1 h2 h3
    obtain ⟨-, b2, -⟩ := dat_near x y z hf k i j h3.symm h1 h2.symm
    simp only [face_w, face_g, face_s, face_m]
    have a1' : (0 : ℝ) < (dat x y z).w i - (dat x y z).g i := by exact_mod_cast a1
    have a2' : (0 : ℝ) ≤ (dat x y z).s i := by exact_mod_cast a2
    have b2' : (0 : ℝ) ≤ (dat x y z).s k := by exact_mod_cast b2
    have a3' : (0 : ℝ) ≤ (dat x y z).m i := by exact_mod_cast a3
    have a5' : (100 * (dat x y z).w i + 26 * (dat x y z).s i : ℝ) ≤
      5000 * ((dat x y z).w j - (dat x y z).g j) := by exact_mod_cast a5
    have a6' : (527 * (100 * (dat x y z).w k + 26 * (dat x y z).s k) : ℝ) ≤
      100 * (1000 * ((dat x y z).w i - (dat x y z).g i)
        + 908 * ((dat x y z).w j - (dat x y z).g j)) := by exact_mod_cast a6
    have m1 := mul_le_mul_of_nonneg_left (hu' i) a2'
    have m2 := mul_le_mul_of_nonneg_left (hu' k) b2'
    have m3 := mul_nonneg a2' (hu i)
    have m4 := mul_nonneg a3' (hu i)
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have w012 := wt 0 1 2 (by decide) (by decide) (by decide)
  have w021 := wt 0 2 1 (by decide) (by decide) (by decide)
  have w120 := wt 1 2 0 (by decide) (by decide) (by decide)
  have w210 := wt 2 1 0 (by decide) (by decide) (by decide)
  clear wt
  set W0 := (face x y z).w 0 + (face x y z).s 0 * u 0
  set W1 := (face x y z).w 1 + (face x y z).s 1 * u 1
  set W2 := (face x y z).w 2 + (face x y z).s 2 * u 2
  set G0 := (face x y z).g 0 - (face x y z).m 0 * u 0
  set G1 := (face x y z).g 1 - (face x y z).m 1 * u 1
  set G2 := (face x y z).g 2 - (face x y z).m 2 * u 2
  -- concavity with third weight `R`
  have conc : ∀ R, (face x y z).w 2 - (face x y z).g 2 ≤ R → R ≤ W2 →
      0 ≤ (W0 - G0) * (ang (11 / 27) X Y - Astar) + W1 * (ang X Y (11 / 27) - Astar)
        + R * (ang Y (11 / 27) X - Astar) + (k₀ + k₁ * (11 / 27)) →
      0 ≤ (W0 - G0) * (ang 0.5 X Y - Astar) + W1 * (ang X Y 0.5 - Astar)
        + R * (ang Y 0.5 X - Astar) + (k₀ + k₁ * 0.5) →
      0 ≤ (W0 - G0) * (ang t X Y - Astar) + W1 * (ang X Y t - Astar)
        + R * (ang Y t X - Astar) + (k₀ + k₁ * t) := by
    intro R hR1 hR2 c1 c2
    have hP : (face x y z).w 0 - (face x y z).g 0 ≤ W0 - G0 := by
      simp only [W0, G0]; linarith [w012.2.1, w012.2.2.1]
    have hQ : (face x y z).w 1 - (face x y z).g 1 ≤ W1 := by
      simp only [W1]; simp only [G1] at g1; linarith [w120.2.1, w120.2.2.1]
    have cv := near_concave d₁ d₂ d₃ dG (P := W0 - G0) (Q := W1) (R := R) (X := X) (Y := Y)
      (by linarith [w012.1]) (by linarith [w120.1]) (by linarith [w210.1])
      (by linarith [w120.2.2.2.1]) (by linarith [w210.2.2.2.1])
      (by linarith [w012.2.2.2.2]) (by linarith [w021.2.2.2.2]) hY hYX hX
    set θ := (t - 11 / 27) / (0.5 - 11 / 27) with hθ
    have hpos : (0 : ℝ) < 0.5 - 11 / 27 := by norm_num
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hpos]; linarith
    have htθ : (1 - θ) * (11 / 27) + θ * 0.5 = t := by
      have : θ * (0.5 - 11 / 27) = t - 11 / 27 := by rw [hθ]; field_simp
      linarith
    have := cv.2 (Set.left_mem_Icc.2 hKh) (Set.right_mem_Icc.2 hKh) (sub_nonneg.2 hθ1) hθ0
      (by ring)
    simp only [smul_eq_mul, htθ] at this
    have c1' := mul_nonneg (sub_nonneg.2 hθ1) c1
    have c2' := mul_nonneg hθ0 c2
    have ek : k₁ * t = (1 - θ) * (k₁ * (11 / 27)) + θ * (k₁ * 0.5) := by rw [← htθ]; ring
    rw [ek]
    linarith
  rcases le_total 0 (ang Y t X - Astar) with h | h
  · rw [pos_of_nonneg h]
    have r := conc (W2 - G2) (by simp only [W2, G2]; linarith [w210.2.1, w210.2.2.1]) (by linarith)
      (by have := mul_nonneg g2 (sub_nonneg.2 dK2); linarith)
      (by have := mul_le_mul_of_nonneg_left (le_max_left (ang Y 0.5 X - Astar) 0) g2
          simp only [pos] at half; linarith)
    linarith
  · rw [pos_of_nonpos h]
    have r := conc W2 (by simp only [W2]; simp only [G2] at g2; linarith [w210.2.1, w210.2.2.1])
      le_rfl (by linarith)
      (by have := mul_nonneg g2 (le_max_right (ang Y 0.5 X - Astar) 0)
          simp only [pos] at half; linarith)
    linarith

end KeplerHand.Ch9
