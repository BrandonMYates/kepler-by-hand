module

public import KeplerHand.Ch2B.Ref
public import KeplerHand.Trig

/-! The displacement (14), (15) and the quadratic gain (11) of Chapter 2, as functions of the
free dot `s`, with `X`, `Y` fixed, `v = X+Y-1`, `P = (1-X)(1-Y)`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch2B

/-- `z/(1+z²/3) ≤ arctan z` -/
theorem arctan_lower {z : ℝ} (hz : 0 ≤ z) : 3 * z / (3 + z ^ 2) ≤ arctan z := by
  have hd : ∀ x : ℝ, HasDerivAt (fun z => arctan z - 3 * z / (3 + z ^ 2))
      (1 / (1 + x ^ 2) - (3 * (3 + x ^ 2) - 3 * x * (2 * x)) / (3 + x ^ 2) ^ 2) x := by
    intro x
    have h3 : (3 + x ^ 2) ≠ 0 := by positivity
    have d1 : HasDerivAt (fun x : ℝ => 3 * x) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
    have d2 : HasDerivAt (fun x : ℝ => 3 + x ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 3
    exact (hasDerivAt_arctan x).sub (d1.div d2 h3)
  have hm : Monotone (fun z => arctan z - 3 * z / (3 + z ^ 2)) := by
    refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) (fun x => ?_)
    rw [(hd x).deriv, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have := hm hz
  simp at this; linarith

section
variable {X Y : ℝ}

theorem gram_at (X Y s : ℝ) : gramD s X Y =
    2 * ((1 - X) * (1 - Y)) * (1 + s) - (s - (X + Y - 1)) ^ 2 := by unfold gramD; ring

/-- `D > 0` between `v` and `t` -/
theorem gram_between {s t : ℝ} (hP : 0 < (1 - X) * (1 - Y)) (hv : -1 < X + Y - 1)
    (hs : s ∈ Set.uIcc (X + Y - 1) t) (ht : 0 < gramD t X Y) : 0 < gramD s X Y := by
  rw [gram_at] at *
  set v := X + Y - 1
  set P := (1 - X) * (1 - Y)
  have hW : 0 < P * (1 + v) := mul_pos hP (by linarith)
  rcases le_total v t with h | h
  · rw [Set.uIcc_of_le h] at hs
    rcases hs.1.eq_or_lt with e | e
    · rw [← e]; nlinarith
    · have : 0 < (t - v) * (2 * P * (1 + s) - (s - v) ^ 2) := by
        have h1 := mul_nonneg (sub_nonneg.2 hs.2) hW.le
        have h2 := mul_pos (sub_pos.2 e) ht
        have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hs.1)) (sub_nonneg.2 hs.2)
        nlinarith
      exact (mul_pos_iff_of_pos_left (by linarith [hs.1, hs.2])).1 this
  · rw [Set.uIcc_of_ge h] at hs
    rcases hs.2.eq_or_lt with e | e
    · rw [e]; nlinarith
    · have : 0 < (v - t) * (2 * P * (1 + s) - (s - v) ^ 2) := by
        have h1 := mul_nonneg (sub_nonneg.2 hs.1) hW.le
        have h2 := mul_pos (sub_pos.2 e) ht
        have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hs.1)) (sub_nonneg.2 hs.2)
        nlinarith
      exact (mul_pos_iff_of_pos_left (by linarith [hs.1, hs.2])).1 this

theorem le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc; push Not at hc; nlinarith

theorem cube_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hc; push Not at hc
  exact absurd h (not_le.2 (pow_lt_pow_left₀ hc hb (by norm_num)))

theorem mono_up {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (h' : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => ((h x (interior_subset hx)).differentiableAt).differentiableWithinAt)
    (fun x hx => ?_) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  rw [(h x (interior_subset hx)).deriv]; exact h' x (interior_subset hx)

theorem mono_up' {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  have : ∀ x ∈ Set.Icc a b, HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x := fun x hx => by
    obtain ⟨d, h1, h2⟩ := h x hx
    rw [h1.deriv]; exact ⟨h1, h2⟩
  exact mono_up hab (fun x hx => (this x hx).1) (fun x hx => (this x hx).2)

theorem mono_dn' {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∃ d, HasDerivAt f d x ∧ d ≤ 0) : f b ≤ f a := by
  have := mono_up' (f := fun x => -f x) hab (fun x hx => by
    obtain ⟨d, h1, h2⟩ := h x hx
    exact ⟨-d, h1.neg, by linarith⟩)
  linarith

/-- the data of one free edge -/
structure Setup (X Y t : ℝ) : Prop where
  X0 : 0 < X
  X1 : X < 1
  Y0 : 0 < Y
  Y1 : Y < 1
  v0 : 0 ≤ X + Y - 1
  t0 : -1 < t
  t1 : t < 1
  D : 0 < gramD t X Y

namespace Setup
variable {t : ℝ} (h : Setup X Y t)
include h

theorem P : 0 < (1 - X) * (1 - Y) := mul_pos (by linarith [h.X1]) (by linarith [h.Y1])
theorem v1 : X + Y - 1 < 1 := by linarith [h.X1, h.Y1]

theorem tri {s : ℝ} (hs : s ∈ Set.uIcc (X + Y - 1) t) : TriDots s X Y := by
  have h1 : -1 < s ∧ s < 1 := by
    have := h.v0; have := h.v1; have := h.t0; have := h.t1
    rcases Set.mem_uIcc.1 hs with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  exact ⟨h1.1, h1.2, by linarith [h.X0], h.X1, by linarith [h.Y0], h.Y1,
    gram_between h.P (by linarith [h.v0]) hs h.D⟩

theorem sqrtD {s : ℝ} (hs : s ∈ Set.uIcc (X + Y - 1) t) :
    0 < √(gramD s X Y) ∧ √(gramD s X Y) ^ 2 =
      2 * ((1 - X) * (1 - Y)) * (1 + s) - (s - (X + Y - 1)) ^ 2 :=
  ⟨Real.sqrt_pos.2 (h.tri hs).pos, by rw [Real.sq_sqrt (h.tri hs).pos.le, gram_at]⟩

theorem dZ {s : ℝ} (hs : s ∈ Set.uIcc (X + Y - 1) t) :
    HasDerivAt (fun s => ang s X Y) (-1 / √(gramD s X Y)) s := angDeriv₁ _ _ _ (h.tri hs)

theorem dH {s : ℝ} (hs : s ∈ Set.uIcc (X + Y - 1) t) :
    HasDerivAt (fun s => √(gramD s X Y))
      ((2 * ((1 - X) * (1 - Y)) - 2 * (s - (X + Y - 1))) / (2 * √(gramD s X Y))) s := by
  have d1 : HasDerivAt (fun s => gramD s X Y)
      (2 * ((1 - X) * (1 - Y)) - 2 * (s - (X + Y - 1))) s := by
    have := (((hasDerivAt_id s).const_add 1).const_mul (2 * ((1 - X) * (1 - Y)))).sub
      (((hasDerivAt_id s).sub_const (X + Y - 1)).pow 2)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp
    · simp [gram_at]
  exact d1.sqrt (h.tri hs).pos.ne'

theorem dB {s : ℝ} (hs : s ∈ Set.uIcc (X + Y - 1) t) :
    HasDerivAt (fun s => sgnAng s X Y)
      ((2 + s + (X + Y - 1)) / (2 * (1 + s)) / √(gramD s X Y)) s := by
  have := sgnDeriv (fun s => s) (fun _ => X) (fun _ => Y) 1 0 0 s (hasDerivAt_id s)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) (h.tri hs)
  refine this.congr_deriv ?_
  simp only [mul_one, mul_zero, add_zero]; congr 2; ring

theorem dA {s : ℝ} (hs : s ∈ Set.uIcc (X + Y - 1) t) :
    HasDerivAt (fun s => ang X Y s - ang Y s X) ((Y - X) / (1 - s) / √(gramD s X Y)) s := by
  have T := h.tri hs
  have a := angDeriv (fun _ => X) (fun _ => Y) (fun s => s) 0 0 1 s
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_id s) T.rot
  have b := angDeriv (fun _ => Y) (fun s => s) (fun _ => X) 0 1 0 s
    (hasDerivAt_const _ _) (hasDerivAt_id s) (hasDerivAt_const _ _) T.rot.rot
  refine (a.sub b).congr_deriv ?_
  have e1 : gramD X Y s = gramD s X Y := gramD_rot s X Y
  have e2 : gramD Y s X = gramD s X Y := by rw [gramD_rot, gramD_rot]
  simp only [e1, e2, mul_zero, mul_one, add_zero, zero_add, neg_zero]
  have h1 : 0 < 1 - s := by linarith [T.hi₁]
  have h2 : 0 < 1 + s := by linarith [T.lo₁]
  have h3 : 0 < 1 - s ^ 2 := by nlinarith
  rw [← sub_div, ← sub_div]; congr 1
  rw [div_eq_div_iff h3.ne' h1.ne']; ring

/-- (15), both signs -/
theorem chord :
    (X + Y - 1 ≤ t → ang (X + Y - 1) X Y - ang t X Y ≤
      2 * (t - (X + Y - 1)) / (√(gramD (X + Y - 1) X Y) + √(gramD t X Y))) ∧
    (t ≤ X + Y - 1 → ang t X Y - ang (X + Y - 1) X Y ≤
      2 * ((X + Y - 1) - t) / (√(gramD (X + Y - 1) X Y) + √(gramD t X Y))) := by
  set v := X + Y - 1 with hv
  set P := (1 - X) * (1 - Y) with hP
  obtain ⟨hv0, hv2⟩ := h.sqrtD (s := v) Set.left_mem_uIcc
  set A := √(gramD v X Y)
  have hd : ∀ s ∈ Set.uIcc v t, HasDerivAt
      (fun s => ang s X Y + 2 * (s - v) / (A + √(gramD s X Y)))
      ((s - v) ^ 2 / (√(gramD s X Y) * (A + √(gramD s X Y)) ^ 2)) s := by
    intro s hs
    obtain ⟨h1, h2⟩ := h.sqrtD hs
    have d0 : HasDerivAt (fun s : ℝ => 2 * (s - v)) 2 s := by
      simpa using ((hasDerivAt_id s).sub_const v).const_mul 2
    have := (h.dZ hs).add (d0.div ((h.dH hs).const_add A) (by positivity))
    refine this.congr_deriv ?_
    rw [← hP, ← hv] at *
    set H := √(gramD s X Y)
    field_simp
    simp only [← hP] at *
    linear_combination (1:ℝ) * h2 - hv2
  constructor
  · intro ht
    have := mono_up ht (fun s hs => hd s (by rwa [Set.uIcc_of_le ht])) (fun s hs => by positivity)
    simp only [sub_self, mul_zero, zero_div, add_zero] at this
    linarith
  · intro ht
    have := mono_up ht (fun s hs => hd s (by rwa [Set.uIcc_of_ge ht])) (fun s hs => by positivity)
    simp only [sub_self, mul_zero, zero_div, add_zero] at this
    have e : 2 * (v - t) / (A + √(gramD t X Y)) = -(2 * (t - v) / (A + √(gramD t X Y))) := by ring
    linarith

end Setup
end
end KeplerHand.Ch2B
