module

public import KeplerHand.Contracts.Numerics
public import KeplerHand.Numerics.Interval

/-! Chapter 9, Section 4 (Uniform13.tex), "Constants used for arithmetic": the enclosures of
`π` and `A_*` obtained as in the text. `π` from Machin's formula with the arctangent series through
12 and 13 terms at `1/5` and 4 and 5 terms at `1/239`; `A_*` from the cosine series through degrees
20 and 22 at the upper and the lower endpoint. `√2` by squaring. -/

@[expose] public section

open Finset
namespace KeplerHand.PaperConst

noncomputable def cosS (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range n, (-1) ^ j * x ^ (2 * j) / (2 * j).factorial
noncomputable def sinS (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range n, (-1) ^ j * x ^ (2 * j + 1) / (2 * j + 1).factorial

lemma hasDerivAt_sinS (n : ℕ) (x : ℝ) : HasDerivAt (sinS n) (cosS n x) x := by
  unfold sinS cosS
  refine HasDerivAt.fun_sum fun j _ => ?_
  have := ((hasDerivAt_pow (2 * j + 1) x).const_mul ((-1 : ℝ) ^ j)).div_const
    ((2 * j + 1).factorial : ℝ)
  convert this using 1
  rw [Nat.factorial_succ]
  have : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
lemma hasDerivAt_cosS (n : ℕ) (x : ℝ) : HasDerivAt (cosS (n + 1)) (-sinS n x) x := by
  have e : cosS (n + 1) = fun x : ℝ => (∑ j ∈ range n,
      (-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 2) / (2 * j + 2).factorial) + 1 := by
    funext x
    unfold cosS
    rw [sum_range_succ']; simp [mul_add]
  rw [e]
  refine HasDerivAt.add_const _ ?_
  unfold sinS
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have := ((hasDerivAt_pow (2 * j + 2) x).const_mul ((-1 : ℝ) ^ (j + 1))).div_const
    ((2 * j + 2).factorial : ℝ)
  convert this using 1
  rw [Nat.factorial_succ (2 * j + 1)]
  have : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, pow_succ]
  push_cast
  field_simp
  ring

/-- the partial sums of the cosine series are alternately above and below, for `x ≥ 0` -/
theorem cos_alternating (n : ℕ) : ∀ x : ℝ, 0 ≤ x →
    0 ≤ (-1) ^ (n + 1) * (Real.cos x - cosS (n + 1) x) := by
  have step : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 →
      (∀ x, 0 ≤ x → 0 ≤ f' x) → ∀ x, 0 ≤ x → 0 ≤ f x := by
    intro f f' hd h0 hp x hx
    have m : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Ici] at hy
      rw [(hd y).deriv]; exact hp y (le_of_lt hy)
    have := m (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    rwa [h0] at this
  induction n with
  | zero => intro x _; simp [cosS]; exact Real.cos_le_one x
  | succ n ih =>
    have hs : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (Real.sin x - sinS (n + 1) x) :=
      step _ _ (fun x => ((Real.hasDerivAt_sin x).sub (hasDerivAt_sinS (n + 1) x)).const_mul _)
        (by simp [sinS]) ih
    refine step _ _ (fun x => ((Real.hasDerivAt_cos x).sub
      (hasDerivAt_cosS (n + 1) x)).const_mul _) ?_ ?_
    · simp [cosS, sum_range_succ']
    · intro x hx
      have := hs x hx
      rw [pow_succ]; linarith

/-- `A_*` from the cosine series: degree 20 at the upper endpoint, degree 22 at the lower one -/
theorem astar : AstarBounds := by
  have u := cos_alternating 10 1.23095941734078 (by norm_num)
  have l := cos_alternating 11 1.23095941734077 (by norm_num)
  have hc : Real.cos Astar = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
  have h0 : 0 ≤ Astar := Real.arccos_nonneg _
  have h1 : Astar ≤ Real.pi := Real.arccos_le_pi _
  have hp := Real.pi_gt_three
  constructor
  · by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (not_lt.1 h)
    rw [hc] at this
    simp only [cosS, sum_range_succ, sum_range_zero, Nat.factorial] at l
    norm_num at l this
    linarith
  · by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) h1 (not_lt.1 h)
    rw [hc] at this
    simp only [cosS, sum_range_succ, sum_range_zero, Nat.factorial] at u
    norm_num at u this
    linarith

/-- partial sums of the arctangent series -/
noncomputable def atanS (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range n, (-1) ^ j * x ^ (2 * j + 1) / (2 * j + 1)
theorem atan_alternating (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1) ^ n * (Real.arctan x - atanS n x) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => (-1) ^ n * (Real.arctan t - atanS n t))
      (t ^ (2 * n) / (1 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (atanS n) (∑ j ∈ range n, (-t ^ 2) ^ j) t := by
      unfold atanS
      refine HasDerivAt.fun_sum fun j _ => ?_
      have := ((hasDerivAt_pow (2 * j + 1) t).const_mul ((-1 : ℝ) ^ j)).div_const
        (2 * (j : ℝ) + 1)
      convert this using 1
      have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      rw [neg_pow, ← pow_mul]
      push_cast
      field_simp
    convert ((Real.hasDerivAt_arctan t).sub h1).const_mul ((-1 : ℝ) ^ n) using 1
    have h2 : (1 + t ^ 2) ≠ 0 := by positivity
    have := geom_sum_mul (-t ^ 2) n
    have e : (-t ^ 2) ^ n = (-1) ^ n * t ^ (2 * n) := by rw [neg_pow, ← pow_mul]
    have s : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [e] at this
    have k : (1 + t ^ 2)⁻¹ - ∑ j ∈ range n, (-t ^ 2) ^ j =
        (-1) ^ n * t ^ (2 * n) / (1 + t ^ 2) := by
      field_simp; linarith
    rw [one_div, k, mul_div_assoc', ← mul_assoc, s, one_mul]
  have m : Monotone fun t => (-1) ^ n * (Real.arctan t - atanS n t) :=
    monotone_of_hasDerivAt_nonneg hd fun t => by
      have : 0 ≤ t ^ (2 * n) := by rw [pow_mul]; positivity
      simp only [Pi.zero_apply]; positivity
  have := m hx
  simpa [atanS] using this

/-- Machin's formula: tangent addition and the range of the angle -/
theorem machin : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  rw [one_div, one_div]; linarith

theorem pi : PiBounds := by
  have a1 := atan_alternating 12 (x := 1 / 5) (by norm_num)
  have a2 := atan_alternating 13 (x := 1 / 5) (by norm_num)
  have b1 := atan_alternating 4 (x := 1 / 239) (by norm_num)
  have b2 := atan_alternating 5 (x := 1 / 239) (by norm_num)
  simp only [atanS, sum_range_succ, sum_range_zero] at a1 a2 b1 b2
  norm_num at a1 a2 b1 b2
  have m := machin
  norm_num at m
  constructor <;> rw [m] <;> norm_num <;> linarith

theorem sqrtTwo : SqrtTwoBounds :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

end KeplerHand.PaperConst
#print axioms KeplerHand.PaperConst.astar
#print axioms KeplerHand.PaperConst.pi
