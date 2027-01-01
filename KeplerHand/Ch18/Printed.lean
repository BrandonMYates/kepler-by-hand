module

public import KeplerHand.Ch18
public import KeplerHand.Numerics.Paper

/-! Section 18 ("The geometric range and the extra lift"): the printed steps that `Ch18Mixed.lean`
uses only inside proofs, or proves in another form. `K = 11/27`, `H = h₀²`, and `lX a b`, `lY b`,
`lt a b f` are `X`, `Y`, `t`. Nothing depends on this file. -/

@[expose] public section

namespace KeplerHand.Ch18Printed
open KeplerHand.Long Set

/-! ### Section 18.1 -/

/-- "`v = X+Y-1, d = X-Y, g = 1-v`" in terms of `a, b`, and "`p = 1-t`" with `λ = .6 f`,
`t = K - λ g`. -/
theorem dictionary (a b f : ℝ) :
    lX a b + lY b - 1 = 0.13 * a + 0.26 * b ∧ lX a b - lY b = 0.13 * a ∧
    1 - (lX a b + lY b - 1) = 1 - 0.13 * a - 0.26 * b ∧
    lt a b f = 11 / 27 - 0.6 * f * (1 - (lX a b + lY b - 1)) ∧
    1 - lt a b f = 16 / 27 + 0.6 * f * (1 - (lX a b + lY b - 1)) := by
  unfold lX lY lt; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

section vectors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- "projecting the midpoint of the last two vectors onto the span of the common unit normal and
the first vector": the foot of the perpendicular, its squared length, and the length of the midpoint. -/
theorem projection {m v₁ v₂ v₃ : E} {h : ℝ} (hm : ‖m‖ = 1) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1)
    (h₃ : ‖v₃‖ = 1) (e₁ : inner ℝ m v₁ = h) (e₂ : inner ℝ m v₂ = h) (e₃ : inner ℝ m v₃ = h)
    (hh : h ^ 2 < 1) :
    ‖(1 / 2 : ℝ) • (v₂ + v₃)‖ ^ 2 = (1 + inner ℝ v₂ v₃) / 2 ∧
    ∃ p ∈ Submodule.span ℝ {m, v₁},
      (∀ q ∈ Submodule.span ℝ {m, v₁}, inner ℝ ((1 / 2 : ℝ) • (v₂ + v₃) - p) q = 0) ∧
      ‖p‖ ^ 2 = h ^ 2 + ((inner ℝ v₁ v₃ + inner ℝ v₁ v₂) / 2 - h ^ 2) ^ 2 / (1 - h ^ 2) := by
  have mm : inner ℝ m m = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have n1 : inner ℝ v₁ v₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₁]; norm_num
  have n2 : inner ℝ v₂ v₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₂]; norm_num
  have n3 : inner ℝ v₃ v₃ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₃]; norm_num
  have e₁' : inner ℝ v₁ m = h := by rw [real_inner_comm]; exact e₁
  have e₂' : inner ℝ v₂ m = h := by rw [real_inner_comm]; exact e₂
  have e₃' : inner ℝ v₃ m = h := by rw [real_inner_comm]; exact e₃
  have c32 : inner ℝ v₃ v₂ = (inner ℝ v₂ v₃ : ℝ) := real_inner_comm _ _
  have c21 : inner ℝ v₂ v₁ = (inner ℝ v₁ v₂ : ℝ) := real_inner_comm _ _
  have c31 : inner ℝ v₃ v₁ = (inner ℝ v₁ v₃ : ℝ) := real_inner_comm _ _
  have h0 : 1 - h ^ 2 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, n2, n3, c32]
    norm_num; ring
  obtain ⟨c, hc⟩ : ∃ c, c = ((inner ℝ v₁ v₃ + inner ℝ v₁ v₂) / 2 - h ^ 2) / (1 - h ^ 2) := ⟨_, rfl⟩
  have hc' : c * (1 - h ^ 2) = (inner ℝ v₁ v₃ + inner ℝ v₁ v₂) / 2 - h ^ 2 := by
    rw [hc, div_mul_cancel₀ _ h0]
  refine ⟨(h * (1 - c)) • m + c • v₁, ?_, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro q hq
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hq
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
      mm, n1, e₁, e₁', e₂', e₃', c21, c31, conj_trivial]
    linear_combination (-y) * hc'
  · rw [← real_inner_self_eq_norm_sq]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, mm, n1, e₁, e₁',
      conj_trivial]
    rw [← hc', mul_pow]
    field_simp
    ring

/-- The first display of 18.1 for three unit vectors on the plane `⟨m, ·⟩ = h`:
`(1+t)/2 ≥ h² + ((X+Y)/2 - h²)²/(1-h²)`. That `h² < 1` follows from `t < 1`. -/
theorem midpoint_vec {m v₁ v₂ v₃ : E} {h : ℝ} (hm : ‖m‖ = 1) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1)
    (h₃ : ‖v₃‖ = 1) (e₁ : inner ℝ m v₁ = h) (e₂ : inner ℝ m v₂ = h) (e₃ : inner ℝ m v₃ = h)
    (ht : (inner ℝ v₂ v₃ : ℝ) < 1) :
    h ^ 2 < 1 ∧
    h ^ 2 + ((inner ℝ v₁ v₃ + inner ℝ v₁ v₂) / 2 - h ^ 2) ^ 2 / (1 - h ^ 2) ≤
      (1 + inner ℝ v₂ v₃) / 2 := by
  have hh : h ^ 2 < 1 := by
    have a := abs_real_inner_le_norm m (v₂ + v₃)
    rw [inner_add_right, e₂, e₃, hm, one_mul] at a
    have b := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs, norm_add_sq_real, h₂, h₃] at b
    nlinarith
  refine ⟨hh, ?_⟩
  obtain ⟨a, p, hp, ho, e⟩ := projection hm h₁ h₂ h₃ e₁ e₂ e₃ hh
  rw [← a, ← e]
  have s : (1 / 2 : ℝ) • (v₂ + v₃) = p + ((1 / 2 : ℝ) • (v₂ + v₃) - p) := by abel
  have o := ho p hp
  rw [real_inner_comm] at o
  have k := norm_add_sq_real p ((1 / 2 : ℝ) • (v₂ + v₃) - p)
  rw [← s, o] at k
  rw [k]; nlinarith [sq_nonneg ‖(1 / 2 : ℝ) • (v₂ + v₃) - p‖]
end vectors

/-- "The derivative of the right side in `h₀²` is `g²/(4(1-h₀²)²)`", `g = 2 - X - Y`. -/
theorem rhs_deriv {X Y H : ℝ} (hH : H ≠ 1) :
    HasDerivAt (fun H : ℝ => H + ((X + Y) / 2 - H) ^ 2 / (1 - H))
      ((1 - (X + Y - 1)) ^ 2 / (4 * (1 - H) ^ 2)) H := by
  have h0 : 1 - H ≠ 0 := sub_ne_zero.2 hH.symm
  have a := (hasDerivAt_id H).const_sub ((X + Y) / 2)
  have b := (hasDerivAt_id H).const_sub 1
  refine ((hasDerivAt_id H).add ((a.pow 2).div b h0)).congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- Hence the right side increases in `h₀²` below `1`. -/
theorem rhs_mono (X Y : ℝ) :
    MonotoneOn (fun H : ℝ => H + ((X + Y) / 2 - H) ^ 2 / (1 - H)) (Iio 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio 1)
    (fun x hx => (rhs_deriv (ne_of_lt hx)).continuousAt.continuousWithinAt)
    (fun x hx => (rhs_deriv (ne_of_lt (interior_subset hx))).hasDerivWithinAt) fun x _ => ?_
  positivity

/-- At `h₀ = .63` the display reads `t ≥ -.2062 + (.2062+v)²/1.2062`. -/
theorem at_63 (t X Y : ℝ) :
    ((0.63 : ℝ) ^ 2 + ((X + Y) / 2 - 0.63 ^ 2) ^ 2 / (1 - 0.63 ^ 2) ≤ (1 + t) / 2) ↔
      -0.2062 + (0.2062 + (X + Y - 1)) ^ 2 / 1.2062 ≤ t := by
  have : (0.63 : ℝ) ^ 2 + ((X + Y) / 2 - 0.63 ^ 2) ^ 2 / (1 - 0.63 ^ 2) =
      (1 + (-0.2062 + (0.2062 + (X + Y - 1)) ^ 2 / 1.2062)) / 2 := by ring
  rw [this]; constructor <;> intro h <;> linarith

/-- "by a positive-leading quadratic with negative discriminant": the quadratic in `v`. -/
theorem quadratic : ∃ A B C : ℝ, 0 < A ∧ discrim A B C < 0 ∧ ∀ v : ℝ,
    -0.2062 + (0.2062 + v) ^ 2 / 1.2062 - (11 / 27 - 0.6 * (1 - v)) = A * (v * v) + B * v + C := by
  refine ⟨1 / 1.2062, 0.4124 / 1.2062 - 0.6, 0.2062 ^ 2 / 1.2062 - 0.2062 - 11 / 27 + 0.6,
    by norm_num, by unfold discrim; norm_num, fun v => by ring⟩

/-- `-.2062 + (.2062+v)²/1.2062 > K - .6 g` for every `v`, from the discriminant. -/
theorem quadratic_gt (v : ℝ) :
    11 / 27 - 0.6 * (1 - v) < -0.2062 + (0.2062 + v) ^ 2 / 1.2062 := by
  obtain ⟨A, B, C, hA, hD, e⟩ := quadratic
  have h : 0 < A * (v * v) + B * v + C := by
    have : 0 < 4 * A * (A * (v * v) + B * v + C) := by
      have k : 4 * A * (A * (v * v) + B * v + C) = (2 * A * v + B) ^ 2 - discrim A B C := by
        unfold discrim; ring
      rw [k]; linarith [sq_nonneg (2 * A * v + B)]
    exact pos_of_mul_pos_right this (by positivity)
  linarith [e v]

/-- "The range of `f` includes the required geometry", for three unit vectors with
`t ≤ K` and plane distance `h₀ ≥ .63`: the printed chain, and the parameter `f ∈ [0,1]`. -/
theorem range_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m v₁ v₂ v₃ : E} {h a b : ℝ} (hm : ‖m‖ = 1) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1)
    (h₃ : ‖v₃‖ = 1) (e₁ : inner ℝ m v₁ = h) (e₂ : inner ℝ m v₂ = h) (e₃ : inner ℝ m v₃ = h)
    (h63 : 0.63 ≤ h) (ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hX : inner ℝ v₁ v₃ = lX a b) (hY : inner ℝ v₁ v₂ = lY b)
    (hK : (inner ℝ v₂ v₃ : ℝ) ≤ 11 / 27) :
    -0.2062 + (0.2062 + (lX a b + lY b - 1)) ^ 2 / 1.2062 ≤ (inner ℝ v₂ v₃ : ℝ) ∧
    11 / 27 - 0.6 * (1 - (lX a b + lY b - 1)) < (inner ℝ v₂ v₃ : ℝ) ∧
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ 1 ∧ (inner ℝ v₂ v₃ : ℝ) = lt a b f := by
  obtain ⟨hh, k⟩ := midpoint_vec hm h₁ h₂ h₃ e₁ e₂ e₃ (by linarith)
  rw [hX, hY] at k
  have mo := rhs_mono (lX a b) (lY b) (show (0.63 : ℝ) ^ 2 ∈ Iio (1 : ℝ) by norm_num)
    (show h ^ 2 ∈ Iio (1 : ℝ) from hh) (by nlinarith)
  have r1 := (at_63 _ _ _).1 (mo.trans k)
  have r2 := (quadratic_gt (lX a b + lY b - 1)).trans_le r1
  refine ⟨r1, r2, ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (inner ℝ v₂ v₃ : ℝ) := ⟨_, rfl⟩
  rw [← ht] at hK r2 ⊢
  have eg : 1 - (lX a b + lY b - 1) = 1 - 0.13 * (a + 2 * b) := by unfold lX lY; ring
  rw [eg] at r2
  have hg : 0 < 0.6 * (1 - 0.13 * (a + 2 * b)) := by linarith
  refine ⟨(11 / 27 - t) / (0.6 * (1 - 0.13 * (a + 2 * b))), div_nonneg (by linarith) hg.le,
    (div_le_one hg).2 (by linarith), ?_⟩
  unfold lt
  have := div_mul_cancel₀ (11 / 27 - t) hg.ne'
  linear_combination this

/-- "The determinant stays positive on this whole range by the estimate `D > .175`". -/
theorem det_gt {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) : 0.175 < gramD (lt a b f) (lX a b) (lY b) := by
  have h := Ch17.gramLower (0.6 * f) (lX a b) (lY b) (by linarith) (by linarith)
    (by unfold lX; linarith) (by unfold lX; linarith) (by unfold lY; linarith)
    (by unfold lY; linarith)
  have e : Ch17.tl (0.6 * f) (lX a b) (lY b) = lt a b f := by
    unfold Ch17.tl lt lX lY; ring
  rwa [e] at h

/-! ### Section 18.2 -/

/-- "first increase `Y` to `X` at fixed `X` using `α₃' < 0` in Section 17.3": the derivative in `Y`
at fixed `X` and `λ = l`, and its sign, for `Y ≤ X`. -/
theorem angle3_deriv_neg {l X Y : ℝ} (h : Ch17.Dom l X Y) :
    ∃ d < 0, HasDerivAt (fun Y => ang Y (Ch17.tl l X Y) X) d Y :=
  ⟨_, mul_neg_of_pos_of_neg (Ch17.Zf_pos h) (by linarith [Ch17.Cf_pos h, Ch17.Jf_pos h]),
    Ch17.al3_dY h⟩

/-- the first path: `Y` to `X` -/
theorem path_one {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) : ang (lX a b) (Ch17.tl (0.6 * f) (lX a b) (lX a b)) (lX a b) ≤
      ang (lY b) (lt a b f) (lX a b) := by
  have h1 := Ch17.angle3Anti (0.6 * f) (lX a b) (lY b) (lX a b) (by linarith) (by linarith)
    (by unfold lY; linarith) (by unfold lX lY; linarith) le_rfl (by unfold lX; linarith)
  have e1 : Ch17.tl (0.6 * f) (lX a b) (lY b) = lt a b f := by unfold Ch17.tl lt lX lY; ring
  rwa [e1] at h1

/-- the second path: the common value to `.63`, "using the derivative on path `B`" -/
theorem path_two {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) : Ch18.corner f ≤
      ang (lX a b) (Ch17.tl (0.6 * f) (lX a b) (lX a b)) (lX a b) := by
  have h2 := Ch17.angle3Diag (0.6 * f) (lX a b) 0.63 (by linarith) (by linarith)
    (by unfold lX; linarith) (by unfold lX; linarith) le_rfl
  have e2 : Ch17.tl (0.6 * f) 0.63 0.63 = 11 / 27 - 0.444 * f := by unfold Ch17.tl; ring
  rwa [e2] at h2

/-- "Indeed `D > 1/6` ... there": on the corner `X = Y = .63`, `0 ≤ f ≤ 1`. -/
theorem corner_D {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    1 / 6 < gramD (11 / 27 - 0.444 * f) 0.63 0.63 := by
  unfold gramD; nlinarith

/-- "`dD/dt = 2(.63² - t) > -.022` there": the derivative. -/
theorem corner_dD (t : ℝ) :
    HasDerivAt (fun t : ℝ => gramD t 0.63 0.63) (2 * (0.63 ^ 2 - t)) t := by
  have h := (((hasDerivAt_id t).const_mul (2 * 0.63 * 0.63)).const_add (1 - 0.63 ^ 2 - 0.63 ^ 2)).sub
    (hasDerivAt_pow 2 t)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · norm_num; ring
  · simp only [gramD, id, Pi.sub_apply]; ring

/-- "`dD/dt = 2(.63² - t) > -.022` there": the bound. -/
theorem corner_dD_gt {f : ℝ} (hf0 : 0 ≤ f) :
    -0.022 < 2 * ((0.63 : ℝ) ^ 2 - (11 / 27 - 0.444 * f)) := by linarith

/-- "Use the chord between the endpoints." -/
theorem corner_chord {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    (1 - f) * Ch18.corner 0 + f * Ch18.corner 1 ≤ Ch18.corner f := by
  simpa using Ch18.corner_concave.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (sub_nonneg.2 hf1) hf0 (by ring)

/-- "For the bound on `A_*` use degree 16": the partial sum at `1.23096` is below `1/3`. -/
theorem cos16 : PaperConst.cosS 9 1.23096 < 1 / 3 ∧ Real.cos 1.23096 ≤ PaperConst.cosS 9 1.23096 := by
  constructor
  · simp only [PaperConst.cosS, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  · have := PaperConst.cos_alternating 8 1.23096 (by norm_num)
    norm_num at this; linarith

/-- "For instance `A_* < 1.23096`", from the series through degree 16. -/
theorem Astar_lt : Astar < 1.23096 := by
  by_contra h
  have k := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (Real.arccos_le_pi _) (not_lt.1 h)
  rw [show Real.cos (Real.arccos (1 / 3)) = 1 / 3 from
    Real.cos_arccos (by norm_num) (by norm_num)] at k
  linarith [cos16.1, cos16.2]

/-- the displayed cosine at `f` -/
noncomputable def shown (f : ℝ) : ℝ := 0.63 / √(1 - 0.63 ^ 2) *
  √((1 - (11 / 27 - 0.444 * f)) / (1 + (11 / 27 - 0.444 * f)))

theorem shown_lt {f c : ℝ} (hc : 0 < c) (h0 : 0 ≤ (1 - (11 / 27 - 0.444 * f)) / (1 + (11 / 27 - 0.444 * f)))
    (h : 0.63 ^ 2 / (1 - 0.63 ^ 2) * ((1 - (11 / 27 - 0.444 * f)) / (1 + (11 / 27 - 0.444 * f))) < c ^ 2) :
    shown f < c := by
  refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
  unfold shown
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h0]
  exact h

/-- "the cosine series through degree 18 at `1.23096-.22` ... already gives strict lower bounds
larger than the respective displayed cosines": `f = 0`. -/
theorem cos18_zero : shown 0 < PaperConst.cosS 10 (1.23096 - 0.22) ∧
    PaperConst.cosS 10 (1.23096 - 0.22) < Real.cos (1.23096 - 0.22) := by
  constructor
  · apply shown_lt <;>
    · try simp only [PaperConst.cosS, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
  · have h := PaperConst.cos_alternating 11 (1.23096 - 0.22) (by norm_num)
    have k : PaperConst.cosS 10 (1.23096 - 0.22) < PaperConst.cosS 12 (1.23096 - 0.22) := by
      unfold PaperConst.cosS
      rw [Finset.sum_range_succ _ 11, Finset.sum_range_succ _ 10]
      norm_num [Nat.factorial]
    norm_num at h k ⊢; linarith

/-- The same at `1.23096-.67`: `f = 1`. -/
theorem cos18_one : shown 1 < PaperConst.cosS 10 (1.23096 - 0.67) ∧
    PaperConst.cosS 10 (1.23096 - 0.67) < Real.cos (1.23096 - 0.67) := by
  constructor
  · apply shown_lt <;>
    · try simp only [PaperConst.cosS, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
  · have h := PaperConst.cos_alternating 11 (1.23096 - 0.67) (by norm_num)
    have k : PaperConst.cosS 10 (1.23096 - 0.67) < PaperConst.cosS 12 (1.23096 - 0.67) := by
      unfold PaperConst.cosS
      rw [Finset.sum_range_succ _ 11, Finset.sum_range_succ _ 10]
      norm_num [Nat.factorial]
    norm_num at h k ⊢; linarith

/-- "The lower bounds at `f = 0, 1` are `A-.22, A-.67` respectively", by the series. -/
theorem corner_ends : Astar - 0.22 < Ch18.corner 0 ∧ Astar - 0.67 < Ch18.corner 1 := by
  have a := Ch18.corner_gt (x := 1.23096 - 0.22) le_rfl zero_le_one (by norm_num)
    (cos18_zero.1.trans cos18_zero.2)
  have b := Ch18.corner_gt (x := 1.23096 - 0.67) zero_le_one le_rfl (by norm_num)
    (cos18_one.1.trans cos18_one.2)
  constructor <;> linarith [Astar_lt]

/-- "use `-.13 ≤ .5-X ≤ 0` and `.74 ≤ g ≤ 1`" -/
theorem side_terms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    -0.13 ≤ 0.5 - lX a b ∧ 0.5 - lX a b ≤ 0 ∧
    0.74 ≤ 1 - (lX a b + lY b - 1) ∧ 1 - (lX a b + lY b - 1) ≤ 1 := by
  unfold lX lY; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end KeplerHand.Ch18Printed
