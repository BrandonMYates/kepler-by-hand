module

public import KeplerHand.Contracts.Ch2B
public import KeplerHand.Contracts.Trig

/-! (13) of Chapter 2: the angles at the reference position. -/

@[expose] public section

open Real
namespace KeplerHand.Ch2B
open KeplerHand.Ch2

/-- `√((1+q)/(1-q))`-shaped argument -/
noncomputable def ur (q : ℝ) : ℝ := (1 + q) / √(1 - q ^ 2)

theorem ur_deriv {q : ℝ} (h : |q| < 1) :
    HasDerivAt ur (1 / ((1 - q) * √(1 - q ^ 2))) q := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 : 0 < 1 - q ^ 2 := by nlinarith
  have hs := Real.sqrt_pos.2 h3
  have e := Real.sq_sqrt h3.le
  have d1 : HasDerivAt (fun q : ℝ => 1 - q ^ 2) (-(2 * q)) q := by
    simpa using ((hasDerivAt_pow 2 q).const_sub 1)
  have d2 := d1.sqrt h3.ne'
  have d3 := ((hasDerivAt_id q).const_add 1).div d2 hs.ne'
  refine d3.congr_deriv ?_
  have h4 : (1 - q) ≠ 0 := by linarith
  simp only [id]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  rw [e]; ring

theorem half_deriv {v q : ℝ} (hv : 0 ≤ v) (h : |q| < 1) :
    HasDerivAt (fun q => arctan (√(2 / (1 + v)) * ur q))
      (√(2 * (1 + v)) / (√(1 - q ^ 2) * ((3 + v) + (1 - v) * q))) q := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 : 0 < 1 - q ^ 2 := by nlinarith
  have hs := Real.sqrt_pos.2 h3
  have e := Real.sq_sqrt h3.le
  have hW : 0 < 1 + v := by linarith
  have hA : √(2 * (1 + v)) = √(2 / (1 + v)) * (1 + v) := by
    rw [show 2 * (1 + v) = 2 / (1 + v) * (1 + v) ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hW.le]
  have hA2 : √(2 / (1 + v)) ^ 2 = 2 / (1 + v) := Real.sq_sqrt (by positivity)
  refine ((ur_deriv h).const_mul _).arctan.congr_deriv ?_
  rw [hA]
  have h4 : 0 < 1 - q := by linarith
  have h5 : 0 < (3 + v) + (1 - v) * q := by nlinarith
  have hu : ur q ^ 2 = (1 + q) / (1 - q) := by
    unfold ur; rw [div_pow, e]
    rw [div_eq_div_iff h3.ne' h4.ne']; ring
  have h6 : 1 + (√(2 / (1 + v)) * ur q) ^ 2 = ((3 + v) + (1 - v) * q) / ((1 + v) * (1 - q)) := by
    rw [mul_pow, hA2, hu]; field_simp; ring
  rw [h6]; field_simp

theorem comb_sub {s r p m : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) (hm : m ≠ 0) :
    s / (r * p) + -(s / (r * m)) = -(s * (p - m) / (r * (p * m))) := by
  field_simp; ring
theorem comb_add {s r p m : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) (hm : m ≠ 0) :
    s / (r * p) - -(s / (r * m)) = s * (p + m) / (r * (p * m)) := by
  field_simp; ring

theorem sum_even_bound {v q : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.316) (hq : 0 ≤ q) (hq' : q ≤ 0.15) :
    2 * arctan √(2 / (1 + v)) - 0.16 * q ^ 2 ≤
      arctan (√(2 / (1 + v)) * ur q) + arctan (√(2 / (1 + v)) * ur (-q)) ∧
    0.9428 * q ≤ arctan (√(2 / (1 + v)) * ur q) - arctan (√(2 / (1 + v)) * ur (-q)) ∧
    arctan (√(2 / (1 + v)) * ur q) - arctan (√(2 / (1 + v)) * ur (-q)) ≤
      (0.948 + 0.16 * v) * q := by
  have hlt : ∀ x ∈ Set.Icc (0:ℝ) 0.15, |x| < 1 := fun x hx =>
    abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have D1 : ∀ x ∈ Set.Icc (0:ℝ) 0.15, HasDerivAt (fun q => arctan (√(2 / (1 + v)) * ur q))
      (√(2 * (1 + v)) / (√(1 - x ^ 2) * ((3 + v) + (1 - v) * x))) x := fun x hx =>
    half_deriv hv (hlt x hx)
  have D2 : ∀ x ∈ Set.Icc (0:ℝ) 0.15, HasDerivAt (fun q => arctan (√(2 / (1 + v)) * ur (-q)))
      (-(√(2 * (1 + v)) / (√(1 - x ^ 2) * ((3 + v) - (1 - v) * x)))) x := fun x hx => by
    have := (half_deriv (v := v) (q := -x) hv (by rw [abs_neg]; exact hlt x hx))
    have := this.scomp x (hasDerivAt_neg x)
    refine this.congr_deriv ?_
    simp only [neg_sq, smul_eq_mul]
    rw [show (3 + v) + (1 - v) * -x = (3 + v) - (1 - v) * x by ring]; ring
  have s0 : 0 < √(2 * (1 + v)) := Real.sqrt_pos.2 (by linarith)
  have s1 : √(2 * (1 + v)) ≤ 1.41422 * (1 + v / 2) := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have s2 : 0.4714 * (3 + v) ≤ √(2 * (1 + v)) := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have r1 : ∀ x ∈ Set.Icc (0:ℝ) 0.15, 1 - 0.51 * x ^ 2 ≤ √(1 - x ^ 2) := fun x hx => by
    have : x ^ 2 ≤ 0.0225 := by nlinarith [hx.1, hx.2]
    apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg x]
  have r2 : ∀ x ∈ Set.Icc (0:ℝ) 0.15, √(1 - x ^ 2) ≤ 1 := fun x hx => by
    apply Real.sqrt_le_one.2; nlinarith [sq_nonneg x]
  have mono : ∀ (f f' : ℝ → ℝ), (∀ x ∈ Set.Icc (0:ℝ) 0.15, HasDerivAt f (f' x) x) →
      (∀ x ∈ Set.Icc (0:ℝ) 0.15, 0 ≤ f' x) → f 0 ≤ f q := fun f f' h h' => by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 0.15)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => ((h x (interior_subset hx)).differentiableAt).differentiableWithinAt)
      (fun x hx => ?_) ⟨le_rfl, by norm_num⟩ ⟨hq, hq'⟩ hq
    rw [(h x (interior_subset hx)).deriv]; exact h' x (interior_subset hx)
  have u0 : ur 0 = 1 := by simp [ur]
  have pos : ∀ x ∈ Set.Icc (0:ℝ) 0.15, 0 < √(1 - x ^ 2) ∧ 0 < (3 + v) + (1 - v) * x ∧
      0 < (3 + v) - (1 - v) * x := fun x hx =>
    ⟨by have := r1 x hx; nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2],
      by nlinarith [hx.1, hx.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · have := mono (fun q => arctan (√(2 / (1 + v)) * ur q) + arctan (√(2 / (1 + v)) * ur (-q))
        + 0.16 * q ^ 2) _ (fun x hx => ((D1 x hx).add (D2 x hx)).add
          ((hasDerivAt_pow 2 x).const_mul 0.16)) (fun x hx => ?_)
    · simp only [neg_zero, u0, mul_one] at this; linarith
    · obtain ⟨p1, p2, p3⟩ := pos x hx
      have hx0 := hx.1
      have hx1 := hx.2
      have : √(2 * (1 + v)) / (√(1 - x ^ 2) * ((3 + v) + (1 - v) * x)) +
          -(√(2 * (1 + v)) / (√(1 - x ^ 2) * ((3 + v) - (1 - v) * x))) =
          -(2 * √(2 * (1 + v)) * (1 - v) * x /
            (√(1 - x ^ 2) * (((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x)))) := by
        rw [comb_sub p1.ne' p2.ne' p3.ne']; ring_nf
      rw [this]
      have k : 2 * √(2 * (1 + v)) * (1 - v) * x /
            (√(1 - x ^ 2) * (((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x))) ≤ 0.32 * x := by
        rw [div_le_iff₀ (by positivity)]
        have a1 : √(2 * (1 + v)) * (1 - v) ≤ 1.41422 := by
          have := mul_le_mul_of_nonneg_right s1 (by linarith : 0 ≤ 1 - v); nlinarith
        have a2 : (0.988:ℝ) ≤ √(1 - x ^ 2) := by have := r1 x hx; nlinarith
        have a3 : 8.97 ≤ ((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x) := by
          have : ((1 - v) * x) ^ 2 ≤ 0.0225 := by
            have : (1 - v) * x ≤ 0.15 := by nlinarith
            have : 0 ≤ (1 - v) * x := mul_nonneg (by linarith) hx0
            nlinarith
          nlinarith
        have a4 : 0.988 * 8.97 ≤ √(1 - x ^ 2) * (((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x)) :=
          mul_le_mul a2 a3 (by norm_num) p1.le
        nlinarith
      norm_num at k ⊢; linarith
  · have := mono (fun q => arctan (√(2 / (1 + v)) * ur q) - arctan (√(2 / (1 + v)) * ur (-q))
        - 0.9428 * q) _ (fun x hx => ((D1 x hx).sub (D2 x hx)).sub
          ((hasDerivAt_id x).const_mul 0.9428)) (fun x hx => ?_)
    · simp only [neg_zero, u0, mul_one] at this; linarith
    · obtain ⟨p1, p2, p3⟩ := pos x hx
      have hx0 := hx.1
      have hx1 := hx.2
      have : √(2 * (1 + v)) / (√(1 - x ^ 2) * ((3 + v) + (1 - v) * x)) -
          -(√(2 * (1 + v)) / (√(1 - x ^ 2) * ((3 + v) - (1 - v) * x))) =
          (2 * √(2 * (1 + v)) * (3 + v) /
            (√(1 - x ^ 2) * (((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x)))) := by
        rw [comb_add p1.ne' p2.ne' p3.ne']; ring_nf
      rw [this]
      have k : 0.9428 ≤ 2 * √(2 * (1 + v)) * (3 + v) /
            (√(1 - x ^ 2) * (((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x))) := by
        rw [le_div_iff₀ (by positivity)]
        have a4 : √(1 - x ^ 2) * (((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x)) ≤
            1 * (3 + v) ^ 2 :=
          mul_le_mul (r2 x hx) (by nlinarith [sq_nonneg ((1 - v) * x)]) (by positivity) (by norm_num)
        nlinarith
      linarith
  · have := mono (fun q => (0.9429 + 0.16 * v) * q + 0.21 * q ^ 3
        - (arctan (√(2 / (1 + v)) * ur q) - arctan (√(2 / (1 + v)) * ur (-q)))) _
        (fun x hx => (((hasDerivAt_id x).const_mul (0.9429 + 0.16 * v)).add
          ((hasDerivAt_pow 3 x).const_mul 0.21)).sub ((D1 x hx).sub (D2 x hx))) (fun x hx => ?_)
    · simp only [neg_zero, u0, mul_one] at this
      have h2 : q ^ 3 ≤ 0.0225 * q := by nlinarith [mul_nonneg hq hq]
      linarith
    · obtain ⟨p1, p2, p3⟩ := pos x hx
      have hx0 := hx.1
      have hx1 := hx.2
      have : √(2 * (1 + v)) / (√(1 - x ^ 2) * ((3 + v) + (1 - v) * x)) -
          -(√(2 * (1 + v)) / (√(1 - x ^ 2) * ((3 + v) - (1 - v) * x))) =
          (2 * √(2 * (1 + v)) * (3 + v) /
            (√(1 - x ^ 2) * (((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x)))) := by
        rw [comb_add p1.ne' p2.ne' p3.ne']; ring_nf
      rw [this]
      have k : 2 * √(2 * (1 + v)) * (3 + v) /
            (√(1 - x ^ 2) * (((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x))) ≤
            0.9429 + 0.16 * v + 0.63 * x ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hz : x ^ 2 ≤ 0.0225 := by nlinarith
        have hz0 := sq_nonneg x
        have a1 : ((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x) = (3 + v) ^ 2 - (1 - v) ^ 2 * x ^ 2 := by
          ring
        have a5 : (3 + v) ^ 2 * (1 - x ^ 2 / 9) ≤ (3 + v) ^ 2 - (1 - v) ^ 2 * x ^ 2 := by
          nlinarith [mul_nonneg hv hz0, mul_nonneg (mul_nonneg hv hv) hz0]
        have a4 : (1 - 0.51 * x ^ 2) * ((3 + v) ^ 2 * (1 - x ^ 2 / 9)) ≤
            √(1 - x ^ 2) * (((3 + v) + (1 - v) * x) * ((3 + v) - (1 - v) * x)) := by
          rw [a1]
          exact mul_le_mul (r1 x hx) a5 (mul_nonneg (by positivity) (by linarith)) p1.le
        have a6 : 2 * √(2 * (1 + v)) * (3 + v) ≤ (0.9429 + 0.16 * v) * (3 + v) ^ 2 := by
          have : 2 * √(2 * (1 + v)) ≤ (0.9429 + 0.16 * v) * (3 + v) := by nlinarith
          have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ 3 + v)
          linarith
        have a7 : (0.9429 + 0.16 * v) ≤
            (0.9429 + 0.16 * v + 0.63 * x ^ 2) * ((1 - 0.51 * x ^ 2) * (1 - x ^ 2 / 9)) := by
          have a8 : 1 - 0.6212 * x ^ 2 ≤ (1 - 0.51 * x ^ 2) * (1 - x ^ 2 / 9) := by nlinarith
          have := mul_le_mul_of_nonneg_left a8
            (by nlinarith : 0 ≤ 0.9429 + 0.16 * v + 0.63 * x ^ 2)
          nlinarith [mul_nonneg hv hz0]
        have a9 := mul_le_mul_of_nonneg_right a7 (sq_nonneg (3 + v))
        have a10 := mul_le_mul_of_nonneg_left a4
            (by nlinarith : 0 ≤ 0.9429 + 0.16 * v + 0.63 * x ^ 2)
        nlinarith
      norm_num at k ⊢; linarith

theorem base_angle {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.316) :
    π - Astar - (√2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3) ≤ 2 * arctan √(2 / (1 + v)) := by
  have h0 : 2 * arctan √2 = π - Astar := by
    have h1 : cos (2 * arctan √2) = -(1 / 3) := by
      rw [cos_two_mul, cos_sq_arctan, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : 0 ≤ 2 * arctan √2 := by
      have := Real.arctan_nonneg.2 (Real.sqrt_nonneg 2); linarith
    have h3 : 2 * arctan √2 ≤ π := by have := Real.arctan_lt_pi_div_two √2; linarith
    unfold Astar
    rw [← Real.arccos_neg, ← h1, Real.arccos_cos h2 h3]
  have hd : ∀ x ∈ Set.Icc (0:ℝ) 0.316, HasDerivAt
      (fun v => 2 * arctan √(2 / (1 + v)) + (√2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3))
      (-(√(2 / (1 + x)) / (3 + x)) + (√2 / 3 - 0.3928 * x + 0.309 * x ^ 2)) x := by
    intro x hx
    have hW : 0 < 1 + x := by linarith [hx.1]
    have hp : 0 < 2 / (1 + x) := by positivity
    have d1 : HasDerivAt (fun v : ℝ => 2 / (1 + v)) (-2 / (1 + x) ^ 2) x := by
      have := (hasDerivAt_const x (2:ℝ)).div ((hasDerivAt_id x).const_add 1) hW.ne'
      refine this.congr_deriv ?_; simp
    have d2 := ((d1.sqrt hp.ne').arctan.const_mul 2)
    have d3 := (((hasDerivAt_id x).const_mul (√2 / 3)).sub
      ((hasDerivAt_pow 2 x).const_mul 0.1964)).add ((hasDerivAt_pow 3 x).const_mul 0.103)
    refine (d2.add d3).congr_deriv ?_
    have hs := Real.sqrt_pos.2 hp
    have e := Real.sq_sqrt hp.le
    have h3 : 0 < 3 + x := by linarith [hx.1]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [e]
      have : (2:ℝ) = √(2 / (1 + x)) ^ 2 * (1 + x) := by rw [e]; field_simp
      have h5 : 1 + 2 / (1 + x) = (3 + x) / (1 + x) := by field_simp; ring
      rw [h5]
      have h6 : -2 / (1 + x) ^ 2 = -(√(2 / (1 + x)) ^ 2 / (1 + x)) := by
        rw [e]; field_simp
      rw [h6]; field_simp
    · norm_num; ring
  have hm : MonotoneOn (fun v => 2 * arctan √(2 / (1 + v)) +
      (√2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3)) (Set.Icc 0 0.316) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ((hd x (interior_subset hx)).differentiableAt).differentiableWithinAt)
      (fun x hx => ?_)
    have hx := interior_subset hx
    rw [(hd x hx).deriv]
    have hx0 := hx.1
    have hx1 := hx.2
    have hW : 0 < 1 + x := by linarith
    have a : √(2 / (1 + x)) ≤ √2 * (1 - x / 2 + 0.375 * x ^ 2) := by
      apply Real.sqrt_le_iff.2 ⟨by have : 0 ≤ 1 - x / 2 + 0.375 * x ^ 2 := by nlinarith
                                   positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by norm_num), div_le_iff₀ hW]
      nlinarith [pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5]
    have s1 : (1.4142:ℝ) ≤ √2 := by apply Real.le_sqrt_of_sq_le; norm_num
    have s2 : √2 ≤ 1.41422 := by apply Real.sqrt_le_iff.2; norm_num
    have b : √(2 / (1 + x)) / (3 + x) ≤ √2 / 3 - 0.3928 * x + 0.309 * x ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hx0 (sub_nonneg.2 s1), mul_nonneg hx0 (sub_nonneg.2 s2),
        mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.2 s1),
        mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.2 s2), pow_nonneg hx0 3]
    linarith
  have := hm ⟨le_rfl, by norm_num⟩ ⟨hv, hv'⟩ hv
  norm_num at this
  rw [h0] at this
  norm_num; linarith

/-- (13), with the two endpoint angles. -/
theorem refAngles (hS : SgnArctan) {X Y : ℝ} (hX : -1 < X) (hX' : X < 1) (hY : -1 < Y) (hY' : Y < 1)
    (hv : 0 ≤ X + Y - 1) (hv' : X + Y - 1 ≤ 0.316) (hq : |(Y - X) / (1 - (X + Y - 1))| ≤ 0.15) :
    TriDots (X + Y - 1) X Y ∧ sgnAng (X + Y - 1) X Y = 0 ∧
    π - Astar - (√2 / 3 * (X + Y - 1) - 0.1964 * (X + Y - 1) ^ 2 + 0.103 * (X + Y - 1) ^ 3)
      - 0.16 * ((Y - X) / (1 - (X + Y - 1))) ^ 2 ≤ ang (X + Y - 1) X Y ∧
    ∃ J, 0.9428 ≤ J ∧ J ≤ 0.948 + 0.16 * (X + Y - 1) ∧
      ang X Y (X + Y - 1) - ang Y (X + Y - 1) X = J * ((Y - X) / (1 - (X + Y - 1))) := by
  obtain ⟨v, rfl⟩ : ∃ v, v = X + Y - 1 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = (Y - X) / (1 - (X + Y - 1)) := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  obtain ⟨v, hvd⟩ : ∃ v, v = X + Y - 1 := ⟨_, rfl⟩
  rw [← hvd] at hv hv' hqd ⊢
  have h1 : 0 < 1 - v := by linarith
  have hq0 : Y - X = q * (1 - v) := by rw [hqd]; field_simp
  have eX : X = (1 + v - q * (1 - v)) / 2 := by linarith
  have eY : Y = (1 + v + q * (1 - v)) / 2 := by linarith
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have q3 : 0 < 1 - q ^ 2 := by nlinarith
  have hD : gramD v X Y = (1 - v) ^ 2 * (1 - q ^ 2) * ((1 + v) / 2) := by
    rw [eX, eY]; unfold gramD; ring
  have hDp : 0 < gramD v X Y := by rw [hD]; positivity
  have T : TriDots v X Y := ⟨by linarith, by linarith, hX, hX', hY, hY', hDp⟩
  have hs1 := Real.sqrt_pos.2 q3
  have hsq : √(gramD v X Y) = (1 - v) * √(1 - q ^ 2) / √(2 / (1 + v)) := by
    rw [hD, show (1 + v) / 2 = (2 / (1 + v))⁻¹ by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq h1.le, Real.sqrt_inv]; ring
  have hA : 0 < √(2 / (1 + v)) := Real.sqrt_pos.2 (by positivity)
  have b0 : sgnAng v X Y = 0 := by
    rw [hS _ _ _ T]; unfold rdot; rw [show 1 + v - X - Y = 0 by linarith]; simp
  have bY : sgnAng Y v X = arctan (√(2 / (1 + v)) * ur q) := by
    rw [hS _ _ _ T.rot.rot, gramD_rot, gramD_rot, hsq]; unfold rdot ur
    rw [show 1 + Y - v - X = (1 - v) * (1 + q) by rw [eX, eY]; ring]
    congr 1; field_simp
  have bX : sgnAng X Y v = arctan (√(2 / (1 + v)) * ur (-q)) := by
    rw [hS _ _ _ T.rot, gramD_rot, hsq]; unfold rdot ur
    rw [show 1 + X - Y - v = (1 - v) * (1 + -q) by rw [eX, eY]; ring, neg_sq]
    congr 1; field_simp
  have aZ := ang_eq_sgn v X Y
  have aX := ang_eq_sgn X Y v
  have aY := ang_eq_sgn Y v X
  rw [b0, add_zero] at aX
  rw [b0, zero_add] at aY
  have hb := base_angle hv hv'
  refine ⟨T, b0, ?_, ?_⟩
  · rw [aZ, bX, bY]
    rcases le_total 0 q with h | h
    · have := (sum_even_bound hv hv' h q2).1; linarith
    · have := (sum_even_bound (q := -q) hv hv' (by linarith) (by linarith)).1
      rw [neg_neg, neg_sq] at this; linarith
  · rw [aX, aY, bX, bY]
    rcases lt_trichotomy q 0 with h | h | h
    · have := (sum_even_bound (q := -q) hv hv' (by linarith) (by linarith)).2
      rw [neg_neg] at this
      refine ⟨(arctan (√(2 / (1 + v)) * ur q) - arctan (√(2 / (1 + v)) * ur (-q))) / q, ?_, ?_, ?_⟩
      · rw [le_div_iff_of_neg h]; linarith [this.1]
      · rw [div_le_iff_of_neg h]; linarith [this.2]
      · rw [div_mul_cancel₀ _ h.ne]
    · refine ⟨0.945, by norm_num, by linarith, ?_⟩; simp [h]
    · have := (sum_even_bound hv hv' h.le q2).2
      refine ⟨(arctan (√(2 / (1 + v)) * ur q) - arctan (√(2 / (1 + v)) * ur (-q))) / q, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ h]; linarith [this.1]
      · rw [div_le_iff₀ h]; linarith [this.2]
      · rw [div_mul_cancel₀ _ h.ne']

end KeplerHand.Ch2B
