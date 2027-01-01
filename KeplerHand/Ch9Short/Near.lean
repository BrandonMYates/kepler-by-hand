module

public import KeplerHand.Contracts.Trig

/-! Chapter 9, Section 8, Lemma `near`: concavity of the weighted angle sum in the long dot
`t ∈ [11/27, 1/2]`. Here `α₁ = ang t X Y`, `α₂ = ang X Y t`, `α₃ = ang Y t X`, `Y ≤ X`. -/

@[expose] public section

namespace KeplerHand.Short
open Real Set

theorem near_poly {P b c d η : ℝ} (hP : 0 ≤ P) (hb : 0 ≤ b) (hbc : b ≤ c) (hd : 0 ≤ d)
    (hd' : d ≤ 0.13) (hη : 0 ≤ η) (hη' : 2 * (1 + d) * η ≤ 1) (h50 : c ≤ 50 * b)
    (hN : 0.527 * c ≤ P + 0.908 * b) :
    0 ≤ η * P + (1 + d) * (b + c) / 4.5 * (1 - 1.5 * η) - d * (c - b) * (2 + η) := by
  norm_num at hd' hN ⊢
  have e0 : 0 ≤ (1 + d) * (b + c) / (9/2) - 2 * d * (c - b) := by
    nlinarith [mul_nonneg hd hb, mul_nonneg (sub_nonneg.2 hd') (hb.trans hbc),
      mul_nonneg (sub_nonneg.2 hd') hb]
  have e1 : 0 ≤ P + (1 + d) * (1/2 + 2 * d) * (b + c) / (9/2) - (5 * d + 4 * d ^ 2) * (c - b) := by
    set g := 5/2 * d + 2 * d ^ 2 with hg
    have hg0 : 0 ≤ g := by positivity
    have hg1 : g ≤ 3588/10000 := by rw [hg]; nlinarith
    have e : P + (1 + d) * (1/2 + 2 * d) * (b + c) / (9/2) - (5 * d + 4 * d ^ 2) * (c - b)
        = P + (b + c)/9 + g * ((b + c)/(9/2) - 2 * (c - b)) := by rw [hg]; ring
    rw [e]
    rcases le_total 0 ((b + c)/(9/2) - 2 * (c - b)) with h | h
    · have := mul_nonneg hg0 h
      have : 0 ≤ (b + c)/9 := by linarith
      linarith
    · have := mul_le_mul_of_nonpos_right hg1 h
      linarith
  have := mul_nonneg (sub_nonneg.2 hη') e0
  have := mul_nonneg hη e1
  have e : η * P + (1 + d) * (b + c) / (9/2) * (1 - 3/2 * η) - d * (c - b) * (2 + η)
    = (1 - 2 * (1 + d) * η) * ((1 + d) * (b + c) / (9/2) - 2 * d * (c - b))
      + η * (P + (1 + d) * (1/2 + 2 * d) * (b + c) / (9/2) - (5 * d + 4 * d ^ 2) * (c - b)) := by
    ring
  linarith

/-- the numerator of the derivative -/
noncomputable def Snum (P Q R X Y t : ℝ) : ℝ :=
  -P + (Q * (Y - X * t) + R * (X - Y * t)) / (1 - t ^ 2)

theorem dots_near {t X Y : ℝ} (ht : 11 / 27 ≤ t) (ht' : t ≤ 0.5) (hY : 0.5 ≤ Y) (hYX : Y ≤ X)
    (hX : X ≤ 0.63) : TriDots t X Y ∧ X * Y ≤ t ∧ 2 * (1 + (X - Y)) * (t - X * Y) ≤ gramD t X Y := by
  norm_num at ht' hY hX
  have hXY : X * Y ≤ 63/100 * (63/100) := mul_le_mul hX (hYX.trans hX) (by linarith) (by norm_num)
  have h1 : X * Y ≤ t := by linarith
  have h2 : 1/2 * X ≤ X * Y := by nlinarith
  have hX2 : X^2 ≤ 3969/10000 := by nlinarith
  have hY2 : Y^2 ≤ 3969/10000 := by nlinarith
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩, h1, ?_⟩
  · rw [gramD_eq]
    have : (6031/10000)*(6031/10000) ≤ (1 - X^2)*(1 - Y^2) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have : (t - X*Y)^2 ≤ (1/4)^2 := by
      apply pow_le_pow_left₀ (by linarith); nlinarith
    linarith
  · -- decreasing in `t`, checked at `t = 1/2`
    have e : gramD t X Y - 2 * (1 + (X - Y)) * (t - X * Y) =
        (1 + 2 * (X - Y)) * (X * Y - 1/4 - (X - Y)/2)
          + (1/2 - t) * (2 * (1 + (X - Y)) + (1/2 + t) - 2 * (X * Y)) := by unfold gramD; ring
    have k1 : 0 ≤ X * Y - 1/4 - (X - Y)/2 := by nlinarith
    have k2 : 0 ≤ 2 * (1 + (X - Y)) + (1/2 + t) - 2 * (X * Y) := by linarith
    have := mul_nonneg (by linarith : 0 ≤ 1 + 2 * (X - Y)) k1
    have := mul_nonneg (sub_nonneg.2 ht') k2
    linarith

theorem Snum_deriv {P Q R X Y t : ℝ} (ht : 1 - t ^ 2 ≠ 0) (h1 : 1 + t ≠ 0) (h2 : 1 - t ≠ 0) :
    HasDerivAt (Snum P Q R X Y)
      (-((X + Y) * ((Q + R) / 2) / (1 + t) ^ 2) - (X - Y) * ((Q - R) / 2) / (1 - t) ^ 2) t := by
  have a : HasDerivAt (fun t => Q * (Y - X * t) + R * (X - Y * t)) (-(Q * X) - R * Y) t := by
    have h3 := ((((hasDerivAt_id t).const_mul X).const_sub Y).const_mul Q).add
      ((((hasDerivAt_id t).const_mul Y).const_sub X).const_mul R)
    refine h3.congr_deriv ?_
    ring
  have b : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
    refine ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv ?_
    norm_num
  refine ((a.div b ht).const_add (-P)).congr_deriv ?_
  have e : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  rw [e]
  field_simp
  ring

theorem near_concave (h₁ : AngDeriv₁) (h₂ : AngDeriv₂) (h₃ : AngDeriv₃) (hG : GramDeriv)
    {P Q R X Y : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hQ50 : Q ≤ 50 * R) (hR50 : R ≤ 50 * Q)
    (hN1 : 0.527 * R ≤ P + 0.908 * Q) (hN2 : 0.527 * Q ≤ P + 0.908 * R)
    (hY : 0.5 ≤ Y) (hYX : Y ≤ X) (hX : X ≤ 0.63) :
    ConcaveOn ℝ (Icc (11 / 27) 0.5)
      (fun t => P * ang t X Y + Q * ang X Y t + R * ang Y t X) := by
  have dv : ∀ t ∈ Icc (11 / 27 : ℝ) 0.5,
      HasDerivAt (fun t => P * ang t X Y + Q * ang X Y t + R * ang Y t X)
        (Snum P Q R X Y t / √(gramD t X Y)) t := by
    rintro t ⟨a, b⟩
    obtain ⟨T, -, -⟩ := dots_near a b hY hYX hX
    have d1 := (h₁ t X Y T).const_mul P
    have d2 := (h₃ X Y t T.rot).const_mul Q
    have d3 := (h₂ Y t X T.rot.rot).const_mul R
    rw [gramD_rot] at d2
    rw [show gramD Y t X = gramD t X Y by rw [← gramD_rot]] at d3
    refine ((d1.add d2).add d3).congr_deriv ?_
    have hs : √(gramD t X Y) ≠ 0 := (sqrt_pos.2 T.pos).ne'
    have : 1 - t ^ 2 ≠ 0 := by have := T.lo₁; have := T.hi₁; nlinarith
    unfold Snum
    field_simp
    ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (fun t ht => (dv t ht).continuousAt.continuousWithinAt)
    (f' := fun t => Snum P Q R X Y t / √(gramD t X Y))
    (f'' := fun t => ((-((X + Y) * ((Q + R) / 2) / (1 + t) ^ 2)
        - (X - Y) * ((Q - R) / 2) / (1 - t) ^ 2)
      + (t - X * Y) / gramD t X Y * Snum P Q R X Y t) / √(gramD t X Y))
    (fun t ht => (dv t (interior_subset ht)).hasDerivWithinAt) ?_ ?_
  · intro t ht
    obtain ⟨a, b⟩ := interior_subset ht
    obtain ⟨T, -, -⟩ := dots_near a b hY hYX hX
    have l1 := T.lo₁
    have l2 := T.hi₁
    have dS := Snum_deriv (P := P) (Q := Q) (R := R) (X := X) (Y := Y) (t := t) (by nlinarith)
      (by linarith) (by linarith)
    have dG := hG (fun t => t) (fun _ => X) (fun _ => Y) 1 0 0 t (hasDerivAt_id t)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    have hD := T.pos
    have dQ := dG.sqrt hD.ne'
    have hs := sqrt_pos.2 hD
    refine ((dS.div dQ hs.ne').congr_deriv ?_).hasDerivWithinAt
    have hsq : √(gramD t X Y) ^ 2 = gramD t X Y := sq_sqrt hD.le
    set r := √(gramD t X Y) with hr
    rw [← hsq]
    have := hs.ne'
    field_simp
    ring
  · intro t ht
    obtain ⟨a, b⟩ := interior_subset ht
    obtain ⟨T, hXY, hD2⟩ := dots_near a b hY hYX hX
    have hD := T.pos
    set η := (t - X * Y) / gramD t X Y with hη
    have hη0 : 0 ≤ η := div_nonneg (by linarith) hD.le
    have hη1 : 2 * (1 + (X - Y)) * η ≤ 1 := by
      rw [hη, ← mul_div_assoc, div_le_one hD]; exact hD2
    apply div_nonpos_of_nonpos_of_nonneg _ (sqrt_nonneg _)
    norm_num at b hY hX
    have p1 : 0 < 1 + t := by linarith
    have p2 : 0 < 1 - t := by linarith
    have eS : Snum P Q R X Y t = -P + (X + Y) * ((Q + R) / 2) / (1 + t)
        - (X - Y) * ((Q - R) / 2) / (1 - t) := by
      unfold Snum
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
      field_simp
      ring
    rw [eS]
    have hη2 : η ≤ 1/2 := by nlinarith [mul_nonneg (sub_nonneg.2 hYX) hη0]
    set d := X - Y with hd
    have hd0 : 0 ≤ d := by linarith
    have main : ∀ b c : ℝ, 0 ≤ b → b ≤ c → b + c = Q + R → |Q - R| = c - b → c ≤ 50 * b →
        0.527 * c ≤ P + 0.908 * b →
        (-((X + Y) * ((Q + R) / 2) / (1 + t) ^ 2) - d * ((Q - R) / 2) / (1 - t) ^ 2)
          + η * (-P + (X + Y) * ((Q + R) / 2) / (1 + t) - d * ((Q - R) / 2) / (1 - t)) ≤ 0 := by
      intro b c hb hbc hsum habs h50 hN
      have k := near_poly hP hb hbc hd0 (by norm_num; linarith) hη0 hη1 h50 hN
      have q1 : (1 + d) * (b + c) / 4.5 * (1 - 1.5 * η) ≤
          (X + Y) * ((Q + R) / 2) / (1 + t) ^ 2 * (1 - η * (1 + t)) := by
        have hbc0 : 0 ≤ b + c := by linarith
        apply mul_le_mul
        · rw [← hsum, div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (1 + t) ^ 2 ≤ 9/4 := by nlinarith
          have : (1 + d) * (1 + t) ^ 2 ≤ (X + Y) * (9/4) :=
            mul_le_mul (by linarith) this (by positivity) (by linarith)
          nlinarith
        · norm_num; nlinarith
        · norm_num; linarith
        · rw [← hsum]; have : 0 ≤ X + Y := by linarith
          positivity
      have q2 : -(d * (c - b) * (2 + η)) ≤
          d * ((Q - R) / 2) / (1 - t) ^ 2 * (1 + η * (1 - t)) := by
        have i1 : 1 / (1 - t) ≤ 2 := by rw [div_le_iff₀ p2]; linarith
        have i0 : 0 ≤ 1 / (1 - t) := by positivity
        have e : d * ((Q - R) / 2) / (1 - t) ^ 2 * (1 + η * (1 - t))
            = d * ((Q - R) / 2) * ((1 / (1 - t)) ^ 2 + η * (1 / (1 - t))) := by
          field_simp
        rw [e]
        set i := 1 / (1 - t)
        have f1 : i ^ 2 + η * i ≤ 4 + 2 * η := by nlinarith
        have f0 : 0 ≤ i ^ 2 + η * i := by positivity
        have g1 : -(c - b) ≤ Q - R := by rw [← habs]; exact neg_abs_le _
        have g2 := mul_le_mul_of_nonneg_left f1 (mul_nonneg hd0 (sub_nonneg.2 hbc))
        have g3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g1 hd0) f0
        linarith
      have e1 : (X + Y) * ((Q + R) / 2) / (1 + t) ^ 2 * (1 - η * (1 + t))
          = (X + Y) * ((Q + R) / 2) / (1 + t) ^ 2 - η * ((X + Y) * ((Q + R) / 2) / (1 + t)) := by
        field_simp
      have e2 : d * ((Q - R) / 2) / (1 - t) ^ 2 * (1 + η * (1 - t))
          = d * ((Q - R) / 2) / (1 - t) ^ 2 + η * (d * ((Q - R) / 2) / (1 - t)) := by
        field_simp
      rw [e1] at q1
      rw [e2] at q2
      linarith
    rcases le_total Q R with h | h
    · exact main Q R hQ h rfl (by rw [abs_of_nonpos (by linarith)]; ring) hR50 hN1
    · exact main R Q hR h (add_comm _ _) (abs_of_nonneg (by linarith)) hQ50 hN2

end KeplerHand.Short
