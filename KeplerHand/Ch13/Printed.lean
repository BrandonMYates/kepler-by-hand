module

public import KeplerHand.Ch13
public import KeplerHand.Trig.Angles

/-! Section 13 (`sec:SquareAxes`) in the printed form. Nothing depends on this file.
* `fA A x = (A(s) - A(0))/s`, `s = m x`, with its continuous extension; `f₁, f₂, f₃` are `fA` of the three
  angles, `f4` is the edge function. `table_f`: the first table for these functions, `x = 0` included.
* `Prod`: a product `P = ∏ ℓⱼ^{-rⱼ}` of any number of positive affine functions: `S_deriv`, `P_deriv`,
  `fourth`, `S3_sq`, `fourth_nonneg`.
* `fourth_signs`, `f4_expand`, `f4_fourth`: the signs of the fourth derivatives of `f₁, f₃-f₂, f₂+f₃, f₂, f₄`.
* `dbl_error`, `mid_error`: the error is the nodal product times a fourth derivative divided by `24`.
* `fA_deriv`, `fA_deriv_zero`, `cot_eq`: the formulas of "Reproducing the table". -/

@[expose] public section

set_option linter.style.longLine false
open Real Filter Topology
namespace KeplerHand.Ax

/-! ### The functions -/

/-- `(A(s) - A(0))/s` at `s = m x`, continuously extended -/
noncomputable def fA (A : ℝ → ℝ) (x : ℝ) : ℝ := dslope A 0 (axm * x)
/-- `f₄(x) = s(s-a)/√(2ac(c+s))` -/
noncomputable def f4 (u x : ℝ) : ℝ :=
  axm * x * (axm * x - (1 - u) / 2) / √(2 * ((1 - u) / 2) * (16 / 27) * (16 / 27 + axm * x))

theorem fA_pos (A : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : fA A x = (A (axm * x) - A 0) / (axm * x) := by
  have : axm * x ≠ 0 := (mul_pos axm_pos hx).ne'
  rw [fA, dslope_of_ne _ this, slope_def_field, sub_zero]
theorem fA_zero {A : ℝ → ℝ} {D : ℝ} (h : HasDerivAt A D 0) : fA A 0 = D := by
  rw [fA, mul_zero, dslope_same, h.deriv]
theorem fA_cont_zero {A : ℝ → ℝ} {D : ℝ} (h : HasDerivAt A D 0) : ContinuousAt (fA A) 0 := by
  have h1 : ContinuousAt (dslope A 0) (axm * 0) := by
    rw [mul_zero]; exact continuousAt_dslope_same.2 h.differentiableAt
  exact ContinuousAt.comp (f := fun x => axm * x) h1 (by fun_prop)

/-- from the inequality multiplied by `s` to the printed one, `x = 0` included -/
theorem fA_ge {A q : ℝ → ℝ} {D : ℝ} (h : HasDerivAt A D 0) (hq : Continuous q)
    (hi : ∀ x, 0 ≤ x → x ≤ 1 → axm * x * q x ≤ A (axm * x) - A 0) :
    ∀ x, 0 ≤ x → x ≤ 1 → q x ≤ fA A x := by
  have pos : ∀ x, 0 < x → x ≤ 1 → q x ≤ fA A x := fun x h0 h1 => by
    rw [fA_pos A h0, le_div_iff₀ (mul_pos axm_pos h0)]
    linarith [hi x h0.le h1]
  intro x h0 h1
  rcases h0.eq_or_lt with rfl | h0
  · refine le_of_tendsto_of_tendsto (b := 𝓝[>] 0) (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((fA_cont_zero h).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy using pos y hy.1 hy.2
  · exact pos x h0 h1

theorem cubic_cont (L E U V : ℝ) : Continuous (axCubic L E U V) := by unfold axCubic; fun_prop

theorem Tu {u : ℝ} (h : u = 0 ∨ u = 0.26) : (0.5:ℝ) ≤ (1 + u) / 2 ∧ (1 + u) / 2 ≤ 0.63 := by
  rcases h with rfl | rfl <;> norm_num

/-- the first derivatives at `s = 0` exist, so the extensions are the ones in the text -/
theorem ax_deriv {u s : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    (∃ D, HasDerivAt (axA1 u) D s) ∧ (∃ D, HasDerivAt (axA2 u) D s) ∧ ∃ D, HasDerivAt (axA3 u) D s := by
  obtain ⟨a, b, c⟩ := dsA angDeriv (T := (1 + u) / 2) (by linarith) (by linarith) h0 h1
  exact ⟨⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩⟩

theorem f4_eq (u : ℝ) {x : ℝ} : axm * x * f4 u x = axE u (axm * x) := by
  unfold f4 axE; ring

theorem f4_ge {u L E U V : ℝ} (h1 : u < 1)
    (hi : ∀ x, 0 ≤ x → x ≤ 1 → axm * x * axCubic L E U V x ≤ axE u (axm * x)) :
    ∀ x, 0 ≤ x → x ≤ 1 → axCubic L E U V x ≤ f4 u x := by
  have pos : ∀ x, 0 < x → x ≤ 1 → axCubic L E U V x ≤ f4 u x := fun x h0 h1 => by
    have := hi x h0.le h1
    rw [← f4_eq] at this
    exact le_of_mul_le_mul_left this (mul_pos axm_pos h0)
  have hc : ContinuousAt (f4 u) 0 := by
    have n : Continuous (fun x : ℝ => axm * x * (axm * x - (1 - u) / 2)) := by fun_prop
    have d : Continuous (fun x : ℝ => √(2 * ((1 - u) / 2) * (16 / 27) * (16 / 27 + axm * x))) := by fun_prop
    refine n.continuousAt.div d.continuousAt (sqrt_pos.2 ?_).ne'
    rw [mul_zero, add_zero]; have : 0 < (1 - u) / 2 := by linarith
    positivity
  intro x h0 h1
  rcases h0.eq_or_lt with rfl | h0
  · refine le_of_tendsto_of_tendsto (b := 𝓝[>] 0) ((cubic_cont L E U V).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy using pos y hy.1 hy.2
  · exact pos x h0 h1

/-- **The first table**, for the functions themselves. The entries are the printed ones over `1000`. -/
theorem table_f : ∀ x, 0 ≤ x → x ≤ 1 →
    (axCubic (1308/1000) (1312/1000) (145/1000) (163/1000) x ≤ fA (axA1 0) x ∧
     axCubic (-525/1000) (-630/1000) (-111/1000) (-151/1000) x ≤ fA (axA2 0) x ∧
     axCubic (-320/1000) (-490/1000) (-51/1000) (-115/1000) x ≤ fA (axA3 0) x ∧
     axCubic 0 (83/1000) (602/1000) (426/1000) x ≤ f4 0 x) ∧
    (axCubic (1442/1000) (1508/1000) (205/1000) (290/1000) x ≤ fA (axA1 0.26) x ∧
     axCubic (-803/1000) (-932/1000) (-204/1000) (-284/1000) x ≤ fA (axA2 0.26) x ∧
     axCubic (-261/1000) (-548/1000) (-37/1000) (-172/1000) x ≤ fA (axA3 0.26) x ∧
     axCubic 0 (206/1000) (653/1000) (467/1000) x ≤ f4 0.26 x) := by
  have H := axisTable angDeriv
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩⟩ := ax_deriv (u := 0) le_rfl (by norm_num) le_rfl axm_pos.le
  obtain ⟨⟨_, b1⟩, ⟨_, b2⟩, ⟨_, b3⟩⟩ := ax_deriv (u := 0.26) (by norm_num) le_rfl le_rfl axm_pos.le
  intro x h0 h1
  have c1 := fA_ge a1 (cubic_cont _ _ _ _) H.f1_0 x h0 h1
  have c2 := fA_ge a2 (cubic_cont _ _ _ _) H.f2_0 x h0 h1
  have c3 := fA_ge a3 (cubic_cont _ _ _ _) H.f3_0 x h0 h1
  have c4 := f4_ge (by norm_num) H.f4_0 x h0 h1
  have d1 := fA_ge b1 (cubic_cont _ _ _ _) H.f1_h x h0 h1
  have d2 := fA_ge b2 (cubic_cont _ _ _ _) H.f2_h x h0 h1
  have d3 := fA_ge b3 (cubic_cont _ _ _ _) H.f3_h x h0 h1
  have d4 := f4_ge (by norm_num) H.f4_h x h0 h1
  norm_num at c1 c2 c3 c4 d1 d2 d3 d4 ⊢
  exact ⟨⟨c1, c2, c3, c4⟩, d1, d2, d3, d4⟩

/-- **The second table.** -/
theorem table_start : (0.07933 ≤ axA1 0 0 - Astar ∧ axA2 0 0 = axA1 0 0 ∧ -0.07223 ≤ axA3 0 0 - Astar) ∧
    (0.12565 ≤ axA1 0.26 0 - Astar ∧ axA2 0.26 0 = axA1 0.26 0 ∧ -0.25017 ≤ axA3 0.26 0 - Astar) :=
  ⟨⟨axisStart.b1_0, axA2_zero 0, axisStart.b3_0⟩, axisStart.b1_h, axA2_zero _, axisStart.b3_h⟩

/-! ### Products of reciprocal powers of positive affine functions -/

namespace Prod
variable {ι : Type*} (J : Finset ι) (r p q : ι → ℝ)

/-- `ℓⱼ(s) = pⱼ + qⱼ s` -/
def ell (j : ι) (s : ℝ) : ℝ := p j + q j * s
/-- `Sᵢ = ∑ rⱼ (ℓⱼ'/ℓⱼ)ⁱ` -/
noncomputable def S (i : ℕ) (s : ℝ) : ℝ := ∑ j ∈ J, r j * (q j / ell p q j s) ^ i
/-- `P = ∏ ℓⱼ^{-rⱼ}` -/
noncomputable def P (s : ℝ) : ℝ := ∏ j ∈ J, ell p q j s ^ (-r j)

variable {J r p q} {s : ℝ}

theorem ell_deriv (j : ι) (s : ℝ) : HasDerivAt (ell p q j) (q j) s := by
  have := ((hasDerivAt_id s).const_mul (q j)).const_add (p j)
  rwa [mul_one] at this

/-- `Sᵢ' = -i Sᵢ₊₁` -/
theorem S_deriv (h : ∀ j ∈ J, 0 < ell p q j s) (i : ℕ) :
    HasDerivAt (S J r p q i) (-(i : ℝ) * S J r p q (i + 1) s) s := by
  have : HasDerivAt (S J r p q i) (∑ j ∈ J, r j * (i * (q j / ell p q j s) ^ (i - 1) *
      (-(q j * q j) / ell p q j s ^ 2))) s := by
    refine HasDerivAt.fun_sum fun j hj => ?_
    have h1 := ((hasDerivAt_const s (q j)).div (ell_deriv (p := p) (q := q) j s) (h j hj).ne').pow i
    refine (h1.const_mul (r j)).congr_deriv ?_
    simp
  refine this.congr_deriv ?_
  unfold S; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases i with _ | i
  · simp
  · have := (h j hj).ne'
    rw [Nat.add_sub_cancel]
    have e : q j = q j / ell p q j s * ell p q j s := (div_mul_cancel₀ _ this).symm
    have e2 : -(q j * q j) / ell p q j s ^ 2 = -(q j / ell p q j s) ^ 2 := by field_simp
    rw [e2]; ring

/-- `P' = -S₁ P` -/
theorem P_deriv (h : ∀ j ∈ J, 0 < ell p q j s) :
    HasDerivAt (P J r p q) (-(S J r p q 1 s) * P J r p q s) s := by
  classical
  have h1 := HasDerivAt.fun_finsetProd (u := J) (f := fun j s => ell p q j s ^ (-r j))
    (f' := fun j => q j * (-r j) * ell p q j s ^ (-r j - 1)) (x := s)
    fun j hj => (ell_deriv (p := p) (q := q) j s).rpow_const (Or.inl (h j hj).ne')
  refine h1.congr_deriv ?_
  unfold S P
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h0 := h j hj
  rw [smul_eq_mul, ← Finset.mul_prod_erase J _ hj, rpow_sub_one h0.ne', pow_one]
  field_simp

/-- `P⁗/P = S₁⁴ + 6S₁²S₂ + 3S₂² + 8S₁S₃ + 6S₄` -/
theorem fourth (h : ∀ j ∈ J, 0 < ell p q j s) : iteratedDeriv 4 (P J r p q) s =
    (S J r p q 1 s ^ 4 + 6 * S J r p q 1 s ^ 2 * S J r p q 2 s + 3 * S J r p q 2 s ^ 2
      + 8 * S J r p q 1 s * S J r p q 3 s + 6 * S J r p q 4 s) * P J r p q s := by
  have hU : IsOpen {s | ∀ j ∈ J, 0 < ell p q j s} := by
    have : {s | ∀ j ∈ J, 0 < ell p q j s} = ⋂ j ∈ J, {s | 0 < ell p q j s} := by ext; simp
    rw [this]
    exact isOpen_biInter_finset fun j _ => isOpen_lt continuous_const (by unfold ell; fun_prop)
  have next : ∀ (k : ℕ) (g g' : ℝ → ℝ), (∀ s ∈ {s | ∀ j ∈ J, 0 < ell p q j s}, iteratedDeriv k (P J r p q) s = g s) →
      (∀ s ∈ {s | ∀ j ∈ J, 0 < ell p q j s}, HasDerivAt g (g' s) s) →
      ∀ s ∈ {s | ∀ j ∈ J, 0 < ell p q j s}, iteratedDeriv (k + 1) (P J r p q) s = g' s := by
    intro k g g' h1 h2 s hs
    rw [iteratedDeriv_succ]
    have : iteratedDeriv k (P J r p q) =ᶠ[𝓝 s] g := by
      filter_upwards [hU.mem_nhds hs] with y hy using h1 y hy
    rw [this.deriv_eq, (h2 s hs).deriv]
  have s1 := fun s (hs : ∀ j ∈ J, 0 < ell p q j s) => S_deriv (r := r) hs 1
  have s2 := fun s (hs : ∀ j ∈ J, 0 < ell p q j s) => S_deriv (r := r) hs 2
  have s3 := fun s (hs : ∀ j ∈ J, 0 < ell p q j s) => S_deriv (r := r) hs 3
  have dP := fun s (hs : ∀ j ∈ J, 0 < ell p q j s) => P_deriv (r := r) hs
  norm_num at s1 s2 s3
  have a0 := next 0 (P J r p q) _ (fun s _ => by rw [iteratedDeriv_zero]) dP
  have a1 := next 1 _ (fun s => (S J r p q 1 s ^ 2 + S J r p q 2 s) * P J r p q s) a0 fun s hs => by
    refine ((s1 s hs).neg.mul (dP s hs)).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have a2 := next 2 _ (fun s => -(S J r p q 1 s ^ 3 + 3 * (S J r p q 1 s * S J r p q 2 s) + 2 * S J r p q 3 s) * P J r p q s)
    a1 fun s hs => by
    refine ((((s1 s hs).pow 2).add (s2 s hs)).mul (dP s hs)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]; push_cast; ring
  exact next 3 _ (fun s => (S J r p q 1 s ^ 4 + 6 * S J r p q 1 s ^ 2 * S J r p q 2 s + 3 * S J r p q 2 s ^ 2
      + 8 * S J r p q 1 s * S J r p q 3 s + 6 * S J r p q 4 s) * P J r p q s) a2 (fun s hs => by
    refine (((((s1 s hs).pow 3).add (((s1 s hs).mul (s2 s hs)).const_mul 3)).add ((s3 s hs).const_mul 2)).neg.mul
      (dP s hs)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]; push_cast; ring) s h

/-- `S₃² ≤ S₂ S₄` -/
theorem S3_sq (hr : ∀ j ∈ J, 0 ≤ r j) : S J r p q 3 s ^ 2 ≤ S J r p q 2 s * S J r p q 4 s := by
  have := Finset.sum_mul_sq_le_sq_mul_sq J (fun j => √(r j) * (q j / ell p q j s))
    (fun j => √(r j) * (q j / ell p q j s) ^ 2)
  unfold S
  convert this using 2
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := mul_self_sqrt (hr j hj); linear_combination (-(q j / ell p q j s) ^ 3) * this
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_pow, sq_sqrt (hr j hj)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_pow, sq_sqrt (hr j hj)]; ring

theorem S_even (hr : ∀ j ∈ J, 0 ≤ r j) (i : ℕ) : 0 ≤ S J r p q (2 * i) s :=
  Finset.sum_nonneg fun j hj => mul_nonneg (hr j hj) (by rw [pow_mul]; positivity)

/-- so the fourth derivative is nonnegative -/
theorem fourth_nonneg (hr : ∀ j ∈ J, 0 ≤ r j) (h : ∀ j ∈ J, 0 < ell p q j s) :
    0 ≤ S J r p q 1 s ^ 4 + 6 * S J r p q 1 s ^ 2 * S J r p q 2 s + 3 * S J r p q 2 s ^ 2
      + 8 * S J r p q 1 s * S J r p q 3 s + 6 * S J r p q 4 s ∧ 0 ≤ iteratedDeriv 4 (P J r p q) s := by
  have key : 0 ≤ S J r p q 1 s ^ 4 + 6 * S J r p q 1 s ^ 2 * S J r p q 2 s + 3 * S J r p q 2 s ^ 2
      + 8 * S J r p q 1 s * S J r p q 3 s + 6 * S J r p q 4 s := by
    have h2 := S_even (p := p) (q := q) (s := s) hr 1
    have h4 := S_even (p := p) (q := q) (s := s) hr 2
    have h3 := S3_sq (p := p) (q := q) (s := s) hr
    norm_num at h2 h4
    set a := S J r p q 1 s
    set b := S J r p q 2 s
    set c := S J r p q 3 s
    set d := S J r p q 4 s
    have : 0 ≤ 6 * a ^ 2 * b + 8 * a * c + 6 * d := by
      rcases h2.eq_or_lt with h0 | h0
      · have : c = 0 := by rw [← h0, zero_mul] at h3; exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
        rw [this, ← h0]; linarith
      · refine nonneg_of_mul_nonneg_right (a := b) ?_ h0
        nlinarith [sq_nonneg (a * b + c), sq_nonneg (a * b), sq_nonneg c]
    nlinarith [sq_nonneg (a ^ 2), sq_nonneg b]
  exact ⟨key, by rw [fourth h]; exact mul_nonneg key (Finset.prod_nonneg fun j hj => (rpow_pos_of_pos (h j hj) _).le)⟩
end Prod

/-! ### The fourth derivatives of the averages -/

/-- `f` has four derivatives on `(0,1]` and `σ f⁗ ≥ 0` there -/
def Fourth (σ : ℝ) (f : ℝ → ℝ) : Prop := ∃ f1 f2 f3 f4 : ℝ → ℝ, ∀ x, 0 < x → x ≤ 1 →
  HasDerivAt f (f1 x) x ∧ HasDerivAt f1 (f2 x) x ∧ HasDerivAt f2 (f3 x) x ∧ HasDerivAt f3 (f4 x) x ∧ 0 ≤ σ * f4 x

/-- the average `f(x) = (B(x) - B(0))/x = ∫₀¹ g(xz) dz`, `B' = g`, keeps the sign of the fourth derivative -/
theorem fourth_avg {σ : ℝ} {B g g1 g2 g3 g4 : ℝ → ℝ} (h : Chain g g1 g2 g3 g4)
    (hB : ∀ x, 0 ≤ x → x ≤ 1 → HasDerivAt B (g x) x) (h4 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ σ * g4 x) :
    Fourth σ (fun x => (B x - B 0) / x) := by
  let D0 : ℝ → ℝ := fun x => (B x - B 0) / x
  let D1 : ℝ → ℝ := fun x => (g x - D0 x) / x
  let D2 : ℝ → ℝ := fun x => (g1 x - 2 * D1 x) / x
  let D3 : ℝ → ℝ := fun x => (g2 x - 3 * D2 x) / x
  let D4 : ℝ → ℝ := fun x => (g3 x - 4 * D3 x) / x
  have e0 : ∀ x, 0 < x → x ≤ 1 → HasDerivAt D0 (D1 x) x := fun x a b => by
    refine (((hB x a.le b).sub_const (B 0)).div (hasDerivAt_id x) a.ne').congr_deriv ?_
    simp only [D1, D0, id]; field_simp
  have e1 : ∀ x, 0 < x → x ≤ 1 → HasDerivAt D1 (D2 x) x := fun x a b => by
    refine (((h.d0 x a.le b).sub (e0 x a b)).div (hasDerivAt_id x) a.ne').congr_deriv ?_
    simp only [D2, D1, id, Pi.sub_apply]; field_simp; ring
  have e2 : ∀ x, 0 < x → x ≤ 1 → HasDerivAt D2 (D3 x) x := fun x a b => by
    refine (((h.d1 x a.le b).sub ((e1 x a b).const_mul 2)).div (hasDerivAt_id x) a.ne').congr_deriv ?_
    simp only [D3, D2, id, Pi.sub_apply]; field_simp; ring
  have e3 : ∀ x, 0 < x → x ≤ 1 → HasDerivAt D3 (D4 x) x := fun x a b => by
    refine (((h.d2 x a.le b).sub ((e2 x a b).const_mul 3)).div (hasDerivAt_id x) a.ne').congr_deriv ?_
    simp only [D4, D3, id, Pi.sub_apply]; field_simp; ring
  refine ⟨D1, D2, D3, D4, fun x a b => ⟨e0 x a b, e1 x a b, e2 x a b, e3 x a b, ?_⟩⟩
  -- `x⁵ D₄(x) = ∫₀ˣ w⁴ g⁗(w) dw`
  have key := nonneg_of_deriv (b := 1) (x := x)
    (f := fun x => σ * (x ^ 4 * g3 x - 4 * (x ^ 3 * g2 x - 3 * (x ^ 2 * g1 x - 2 * (x * g x - (B x - B 0))))))
    (f' := fun x => x ^ 4 * (σ * g4 x)) (fun z a b => by
      have q1 := (hasDerivAt_id z).mul (h.d0 z a b) |>.sub ((hB z a b).sub_const (B 0))
      have q2 := (((hasDerivAt_pow 2 z).mul (h.d1 z a b)).sub (q1.const_mul 2))
      have q3 := (((hasDerivAt_pow 3 z).mul (h.d2 z a b)).sub (q2.const_mul 3))
      have q4 := (((hasDerivAt_pow 4 z).mul (h.d3 z a b)).sub (q3.const_mul 4)).const_mul σ
      refine q4.congr_deriv ?_
      simp only [id]; push_cast; ring)
    (by simp) (fun z a b => mul_nonneg (by positivity) (h4 z a b)) a.le b
  have e : σ * D4 x = (σ * (x ^ 4 * g3 x - 4 * (x ^ 3 * g2 x - 3 * (x ^ 2 * g1 x - 2 * (x * g x - (B x - B 0)))))) / x ^ 5 := by
    simp only [D4, D3, D2, D1, D0]; field_simp
  rw [e]; positivity

theorem Fourth.congr {σ : ℝ} {f g : ℝ → ℝ} (h : Fourth σ f) (e : ∀ x, 0 < x → f x = g x) : Fourth σ g := by
  obtain ⟨f1, f2, f3, f4, H⟩ := h
  refine ⟨f1, f2, f3, f4, fun x a b => ?_⟩
  obtain ⟨h1, h2⟩ := H x a b
  refine ⟨h1.congr_of_eventuallyEq ?_, h2⟩
  filter_upwards [lt_mem_nhds a] with y hy using (e y hy).symm

theorem Fourth.comb {σ τ : ℝ} {f g : ℝ → ℝ} (h : Fourth σ f) (h' : Fourth τ g) {α β ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Fourth ρ (fun x => ρ * (α * (σ * f x) + β * (τ * g x))) := by
  obtain ⟨f1, f2, f3, f4, H⟩ := h
  obtain ⟨g1, g2, g3, g4, H'⟩ := h'
  refine ⟨fun x => ρ * (α * (σ * f1 x) + β * (τ * g1 x)), fun x => ρ * (α * (σ * f2 x) + β * (τ * g2 x)), fun x => ρ * (α * (σ * f3 x) + β * (τ * g3 x)), fun x => ρ * (α * (σ * f4 x) + β * (τ * g4 x)), fun x a b => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := H x a b
  obtain ⟨k1, k2, k3, k4, k5⟩ := H' x a b
  have c : ∀ {f g : ℝ → ℝ} {a b : ℝ}, HasDerivAt f a x → HasDerivAt g b x →
      HasDerivAt (fun x => ρ * (α * (σ * f x) + β * (τ * g x))) (ρ * (α * (σ * a) + β * (τ * b))) x :=
    fun h k => (((h.const_mul σ).const_mul α).add ((k.const_mul τ).const_mul β)).const_mul ρ
  refine ⟨c h1 k1, c h2 k2, c h3 k3, c h4 k4, ?_⟩
  rw [show ∀ t : ℝ, ρ * (ρ * t) = ρ * ρ * t from fun t => by ring]
  exact mul_nonneg (mul_self_nonneg ρ) (add_nonneg (mul_nonneg hα h5) (mul_nonneg hβ k5))

theorem fourth_ker {r : ℝ} {P w1 w2 w3 A : ℝ → ℝ} (h : Ker r P w1 w2 w3) {κ : ℝ}
    (hA : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt A (κ * P s) s) : Fourth κ (fA A) := by
  have hm := axm_pos
  obtain ⟨f2, f3, c⟩ := h.chain hm.le le_rfl κ
  refine (fourth_avg (σ := κ) (B := fun x => A (axm * x) / axm) c (fun x a b => ?_) (fun x a b => ?_)).congr fun x a => ?_
  · have := ((hA (axm * x) (by positivity) (by nlinarith)).comp x ((hasDerivAt_id x).const_mul axm)).div_const axm
    refine this.congr_deriv ?_
    field_simp
  · rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg κ) (mul_nonneg (by positivity) (h.q_nonneg (by positivity) (by nlinarith)))
  · rw [fA_pos A a, mul_zero]; field_simp

/-- "nonnegative fourth derivatives for `f₁, f₃-f₂` and nonpositive ones for `f₂+f₃, f₂`" -/
theorem fourth_signs {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 0.26) :
    Fourth 1 (fA (axA1 u)) ∧ Fourth 1 (fun x => fA (axA3 u) x - fA (axA2 u) x) ∧
    Fourth (-1) (fun x => fA (axA2 u) x + fA (axA3 u) x) ∧ Fourth (-1) (fA (axA2 u)) := by
  have hT : (0.5:ℝ) ≤ (1 + u) / 2 := by linarith
  have hT1 : (1 + u) / 2 ≤ (0.63:ℝ) := by linarith
  have h1 : Fourth 1 (fA (axA1 u)) := fourth_ker (ker1 hT hT1) fun s a b => by
    rw [one_mul]; exact (dsA angDeriv hT hT1 a b).1
  have h2 := fourth_ker (ker3 hT hT1) fun s a b => ddiff angDeriv hT hT1 a b
  have h3 := fourth_ker (ker2 hT hT1) fun s a b => dsum angDeriv hT hT1 a b
  have k2 : (0:ℝ) < (1 + u) / 2 - 11 / 27 := by linarith
  have k3 : (0:ℝ) < (1 + u) / 2 + 11 / 27 := by linarith
  have g2 : Fourth 1 (fun x => fA (axA3 u) x - fA (axA2 u) x) := by
    refine (h2.comb h2 (ρ := 1) (α := (((1 + u) / 2 - 11 / 27))⁻¹) (β := 0) (inv_pos.2 k2).le le_rfl).congr fun x a => ?_
    rw [fA_pos _ a, fA_pos _ a, fA_pos _ a]
    generalize (1 + u) / 2 - 11 / 27 = K at k2 ⊢
    simp only [axA2, axA3]; field_simp; ring
  have g3 : Fourth (-1) (fun x => fA (axA2 u) x + fA (axA3 u) x) := by
    refine (h3.comb h3 (ρ := -1) (α := (((1 + u) / 2 + 11 / 27))⁻¹) (β := 0) (inv_pos.2 k3).le le_rfl).congr fun x a => ?_
    rw [fA_pos _ a, fA_pos _ a, fA_pos _ a]
    simp only [axA2, axA3]; field_simp; ring
  refine ⟨h1, g2, g3, (g3.comb g2 (ρ := -1) (α := 1/2) (β := 1/2) (by norm_num) (by norm_num)).congr fun x _ => ?_⟩
  ring

/-- `s(s-a)/√(c+s)` in the powers `3/2, 1/2, -1/2` of `c+s`, with coefficients `1, -(2c+a), c(c+a)` -/
theorem f4_expand {a c s : ℝ} (h : 0 < c + s) : s * (s - a) / √(c + s) =
    (c + s) ^ (3/2 : ℝ) - (2 * c + a) * (c + s) ^ (1/2 : ℝ) + c * (c + a) * (c + s) ^ (-1/2 : ℝ) := by
  have e1 : (c + s) ^ (3/2 : ℝ) = (c + s) * √(c + s) := by
    rw [sqrt_eq_rpow, show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add h, rpow_one]
  have e2 : (c + s) ^ (-1/2 : ℝ) = (√(c + s))⁻¹ := by
    rw [sqrt_eq_rpow, ← rpow_neg h.le]; norm_num
  rw [e1, e2, ← sqrt_eq_rpow]
  have hs := sqrt_pos.2 h
  have := sq_sqrt h.le
  field_simp
  rw [this]; ring

/-- "For `f₄` the sign is positive." -/
theorem f4_fourth {u : ℝ} (hu1 : u < 1) : Fourth 1 (f4 u) := by
  have ha : 0 < (1 - u) / 2 := by linarith
  have c := chain4 (32/27 + (1 - u) / 2) (16/27 * (16/27 + (1 - u) / 2)) (√(2 * ((1 - u) / 2) * (16/27)))⁻¹
  refine Fourth.congr ⟨_, _, _, _, fun x a b => ⟨c.d0 x a.le b, c.d1 x a.le b, c.d2 x a.le b, c.d3 x a.le b, ?_⟩⟩ fun x a => ?_
  · have := rho_pos a.le
    have := axm_pos
    positivity
  · have h1 := rho_pos a.le
    have h2 := rho_sq a.le
    have e : √(2 * ((1 - u) / 2) * (16/27) * (16/27 + axm * x)) = √(2 * ((1 - u) / 2) * (16/27)) * rho x := by
      rw [sqrt_mul (by positivity)]; rfl
    have hs : 0 < √(2 * ((1 - u) / 2) * (16/27)) := sqrt_pos.2 (by positivity)
    unfold f4
    rw [e]
    have e3 : axm * x = rho x ^ 2 - 16/27 := by linarith
    rw [e3]
    field_simp
    ring

/-! ### The error of the two cubics -/

/-- double nodes `0, 1` -/
theorem dbl_error {f0 f1 f2 f3 f4 : ℝ → ℝ} (h : Chain f0 f1 f2 f3 f4) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ ξ, 0 ≤ ξ ∧ ξ ≤ 1 ∧ f0 x - axCubic (f0 0) (f0 1) (f0 1 - f0 0 - f1 0) (f1 1 - (f0 1 - f0 0)) x =
      x ^ 2 * (1 - x) ^ 2 * f4 ξ / 24 := by
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨0, le_rfl, zero_le_one, by simp [axCubic]⟩
  rcases hx1.eq_or_lt with rfl | hx1
  · exact ⟨0, le_rfl, zero_le_one, by simp [axCubic]⟩
  set L := f0 0 with hL
  set E := f0 1 with hE
  set A := f1 0 with hA
  set B := f1 1 with hB
  have hw : 0 < x ^ 2 * (1 - x) ^ 2 := mul_pos (pow_pos hx 2) (pow_pos (by linarith) 2)
  set c := (f0 x - axCubic L E (E - L - A) (B - (E - L)) x) / (x ^ 2 * (1 - x) ^ 2) with hc
  have hc' : c * (x ^ 2 * (1 - x) ^ 2) = f0 x - axCubic L E (E - L - A) (B - (E - L)) x := by
    rw [hc]; field_simp
  have q := h.quartic L A (3 * (E - L) - 2 * A - B + c) (A + B - 2 * (E - L) - 2 * c) c
  obtain ⟨a, a1, a2, a3⟩ := rolle1 q.d0 le_rfl hx hx1.le (by simp [← hL])
    (by unfold axCubic at hc'; linear_combination (-1) * hc')
  obtain ⟨b, b1, b2, b3⟩ := rolle1 q.d0 hx.le hx1 le_rfl
    (by unfold axCubic at hc'; linear_combination (-1) * hc') (by rw [← hE]; ring)
  obtain ⟨y, y1, y2, y3⟩ := rolle4 q le_rfl a1 (show a < b by linarith) b2 le_rfl
    (by rw [← hA]; ring) a3 b3 (by rw [← hB]; ring)
  exact ⟨y, y1, y2, by linear_combination (-1) * hc' - x ^ 2 * (1 - x) ^ 2 / 24 * y3⟩

/-- nodes `0, 1/2, 1/2, 1` -/
theorem mid_error {f0 f1 f2 f3 f4 : ℝ → ℝ} (h : Chain f0 f1 f2 f3 f4) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ ξ, 0 ≤ ξ ∧ ξ ≤ 1 ∧ f0 x - axCubic (f0 0) (f0 1) (4 * ((f0 0 + f0 1) / 2 - f0 (1/2)) - 2 * (f0 1 - f0 0 - f1 (1/2)))
      (4 * ((f0 0 + f0 1) / 2 - f0 (1/2)) + 2 * (f0 1 - f0 0 - f1 (1/2))) x =
      x * (x - 1/2) ^ 2 * (x - 1) * f4 ξ / 24 := by
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨0, le_rfl, zero_le_one, by simp [axCubic]⟩
  rcases hx1.eq_or_lt with rfl | hx1
  · exact ⟨0, le_rfl, zero_le_one, by simp [axCubic]⟩
  by_cases hm : x = 1/2
  · subst hm; exact ⟨0, le_rfl, zero_le_one, by unfold axCubic; ring⟩
  set L := f0 0 with hL
  set E := f0 1 with hE
  set M := f0 (1/2) with hM
  set D := f1 (1/2) with hD
  set U := 4 * ((L + E) / 2 - M) - 2 * (E - L - D) with hU
  set V := 4 * ((L + E) / 2 - M) + 2 * (E - L - D) with hV
  have hne : (x - 1/2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hm)
  have hw : x * (x - 1) * (x - 1/2) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx (by linarith)) (lt_of_le_of_ne (sq_nonneg _) hne.symm)
  set c := (f0 x - axCubic L E U V x) / (x * (x - 1) * (x - 1/2) ^ 2) with hc
  have hc' : c * (x * (x - 1) * (x - 1/2) ^ 2) = f0 x - axCubic L E U V x := by
    rw [hc]; exact div_mul_cancel₀ _ hw.ne
  have q := h.quartic L (E - L - U - c/4) (2 * U - V + 5/4 * c) (V - U - 2 * c) c
  have z0 : f0 0 - (L + (E - L - U - c/4) * 0 + (2 * U - V + 5/4 * c) * 0 ^ 2 + (V - U - 2 * c) * 0 ^ 3 + c * 0 ^ 4) = 0 := by
    rw [← hL]; ring
  have z1 : f0 1 - (L + (E - L - U - c/4) * 1 + (2 * U - V + 5/4 * c) * 1 ^ 2 + (V - U - 2 * c) * 1 ^ 3 + c * 1 ^ 4) = 0 := by
    rw [← hE]; ring
  have zm : f0 (1/2) - (L + (E - L - U - c/4) * (1/2) + (2 * U - V + 5/4 * c) * (1/2) ^ 2 + (V - U - 2 * c) * (1/2) ^ 3 + c * (1/2) ^ 4) = 0 := by
    rw [← hM, hU, hV]; ring
  have zm' : f1 (1/2) - ((E - L - U - c/4) + 2 * (2 * U - V + 5/4 * c) * (1/2) + 3 * (V - U - 2 * c) * (1/2) ^ 2 + 4 * c * (1/2) ^ 3) = 0 := by
    rw [← hD, hU, hV]; ring
  have zx : f0 x - (L + (E - L - U - c/4) * x + (2 * U - V + 5/4 * c) * x ^ 2 + (V - U - 2 * c) * x ^ 3 + c * x ^ 4) = 0 := by
    unfold axCubic at hc'; linear_combination (-1) * hc'
  have key : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ f4 y - 24 * c = 0 := by
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · obtain ⟨a, a1, a2, a3⟩ := rolle1 q.d0 le_rfl hx hx1.le z0 zx
      obtain ⟨b, b1, b2, b3⟩ := rolle1 q.d0 hx.le hlt (by norm_num) zx zm
      obtain ⟨d, d1, d2, d3⟩ := rolle1 q.d0 (by norm_num) (show (1/2:ℝ) < 1 by norm_num) le_rfl zm z1
      exact rolle4 q a1.le (show a < b by linarith) b2 d1 d2.le a3 b3 zm' d3
    · obtain ⟨a, a1, a2, a3⟩ := rolle1 q.d0 le_rfl (show (0:ℝ) < 1/2 by norm_num) (by norm_num) z0 zm
      obtain ⟨b, b1, b2, b3⟩ := rolle1 q.d0 (by norm_num) hgt hx1.le zm zx
      obtain ⟨d, d1, d2, d3⟩ := rolle1 q.d0 hx.le hx1 le_rfl zx z1
      exact rolle4 q a1.le a2 b1 (show b < d by linarith) d2.le a3 zm' b3 d3
  obtain ⟨y, y1, y2, y3⟩ := key
  exact ⟨y, y1, y2, by linear_combination (-1) * hc' - x * (x - 1/2) ^ 2 * (x - 1) / 24 * y3⟩

/-- "They are lower bounds since the error is the nodal product times a fourth derivative divided by `24`" -/
theorem nodal_signs {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ x ^ 2 * (1 - x) ^ 2 ∧ x * (x - 1/2) ^ 2 * (x - 1) ≤ 0 :=
  ⟨by positivity, mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)⟩

/-- For `f₃` the cubics of `f₂+f₃` and `f₃-f₂` are averaged. -/
theorem f3_average {L E U V L' E' U' V' x a b : ℝ} (h : axCubic L E U V x ≤ a + b) (h' : axCubic L' E' U' V' x ≤ b - a) :
    axCubic ((L + L') / 2) ((E + E') / 2) ((U + U') / 2) ((V + V') / 2) x ≤ b := by
  have := avg2 (L := L) (E := E) (U := U) (V := V) (L' := L') (E' := E') (U' := U') (V' := V') (x := x)
  linarith

/-! ### Reproducing the table -/

/-- `(U, V)` for double endpoints: this cubic has the values and the slopes of `f` at `0, 1` -/
theorem dbl_nodes (L E a b : ℝ) : let p := E - L
    axCubic L E (p - a) (b - p) 0 = L ∧ axCubic L E (p - a) (b - p) 1 = E ∧
    HasDerivAt (axCubic L E (p - a) (b - p)) a 0 ∧ HasDerivAt (axCubic L E (p - a) (b - p)) b 1 := by
  intro p
  have e : axCubic L E (p - a) (b - p) = fun x => L + a * x + (3 * p - 2 * a - b) * x ^ 2 + (a + b - 2 * p) * x ^ 3 := by
    funext x; simp only [axCubic, p]; ring
  have d : ∀ x, HasDerivAt (axCubic L E (p - a) (b - p)) (a + 2 * (3 * p - 2 * a - b) * x + 3 * (a + b - 2 * p) * x ^ 2) x := fun x => by
    rw [e]
    refine ((((hasDerivAt_id x).const_mul a).const_add L).add ((hasDerivAt_pow 2 x).const_mul _) |>.add
      ((hasDerivAt_pow 3 x).const_mul _)).congr_deriv ?_
    push_cast; ring
  refine ⟨by simp [axCubic], by simp [axCubic], (d 0).congr_deriv (by ring), (d 1).congr_deriv (by ring)⟩

/-- `(U, V) = (z - r, z + r)`, `z = 4((L+E)/2 - f(1/2))`, `r = 2(p - f'(1/2))`: the values at `0, 1/2, 1` and the
slope at `1/2` -/
theorem mid_nodes (L E M D : ℝ) : let p := E - L; let z := 4 * ((L + E) / 2 - M); let r := 2 * (p - D)
    axCubic L E (z - r) (z + r) 0 = L ∧ axCubic L E (z - r) (z + r) 1 = E ∧ axCubic L E (z - r) (z + r) (1/2) = M ∧
    HasDerivAt (axCubic L E (z - r) (z + r)) D (1/2) := by
  intro p z r
  have e : axCubic L E (z - r) (z + r) = fun x => L + (p - (z - r)) * x + (z - 3 * r) * x ^ 2 + 2 * r * x ^ 3 := by
    funext x; simp only [axCubic, p]; ring
  refine ⟨by simp [axCubic], by simp [axCubic], by simp only [axCubic, z]; ring, ?_⟩
  rw [e]
  refine ((((hasDerivAt_id (1/2 : ℝ)).const_mul (p - (z - r))).const_add L).add ((hasDerivAt_pow 2 (1/2 : ℝ)).const_mul _) |>.add
      ((hasDerivAt_pow 3 (1/2 : ℝ)).const_mul _)).congr_deriv ?_
  simp only [r]; push_cast; ring

/-- `fᵢ'(x) = (αᵢ'(mx) - fᵢ(x))/x` for `x > 0` -/
theorem fA_deriv {A : ℝ → ℝ} {A' x : ℝ} (hx : 0 < x) (h : HasDerivAt A A' (axm * x)) :
    HasDerivAt (fA A) ((A' - fA A x) / x) x := by
  have hm := axm_pos
  have h1 := ((h.comp x ((hasDerivAt_id x).const_mul axm)).sub_const (A 0)).div ((hasDerivAt_id x).const_mul axm)
    (mul_pos hm hx).ne'
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hx] with y hy
    rw [fA_pos A hy]; rfl
  · rw [fA_pos A hx]; simp only [id, Function.comp]; field_simp

/-- `fᵢ'(0) = m αᵢ''(0)/2`, a derivative from the right -/
theorem fA_deriv_zero {A A' : ℝ → ℝ} {A2 : ℝ} (h : ∀ s, 0 ≤ s → s ≤ axm → HasDerivAt A (A' s) s)
    (h2 : HasDerivWithinAt A' A2 (Set.Ici 0) 0) : HasDerivWithinAt (fA A) (axm * A2 / 2) (Set.Ici 0) 0 := by
  have hm := axm_pos
  have d0 := h 0 le_rfl hm.le
  rw [hasDerivWithinAt_iff_isLittleO] at h2 ⊢
  simp only [sub_zero, smul_eq_mul] at h2 ⊢
  rw [Asymptotics.isLittleO_iff] at h2 ⊢
  intro ε hε
  have h3 := h2 (show 0 < 2 * ε / axm by positivity)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at h3
  obtain ⟨δ, hδ, H⟩ := h3
  have hev : ∀ᶠ x in 𝓝[≥] (0:ℝ), axm * x < min δ axm := by
    have : Tendsto (fun x => axm * x) (𝓝[≥] 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => axm * x := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds (lt_min hδ hm))
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hx0
  rcases (show (0:ℝ) ≤ x from hx0).eq_or_lt with rfl | hx0
  · simp
  set s := axm * x with hs
  have s0 : 0 < s := mul_pos hm hx0
  have hsδ : s < δ := hx.trans_le (min_le_left _ _)
  have hsm : s < axm := hx.trans_le (min_le_right _ _)
  have bound : ∀ σ : ℝ, |σ| = 1 → 0 ≤ ε / axm * s ^ 2 + σ * (A s - A 0 - A' 0 * s - A2 / 2 * s ^ 2) := by
    intro σ hσ
    refine nonneg_of_deriv (b := s) (x := s) (f := fun s => ε / axm * s ^ 2 + σ * (A s - A 0 - A' 0 * s - A2 / 2 * s ^ 2))
      (f' := fun s => 2 * ε / axm * s + σ * (A' s - A' 0 - s * A2)) (fun y a b => ?_) (by simp) (fun y a b => ?_) s0.le le_rfl
    · refine (((hasDerivAt_pow 2 y).const_mul (ε / axm)).add ((((h y a (b.trans hsm.le)).sub_const (A 0)).sub
        ((hasDerivAt_id y).const_mul (A' 0))).sub ((hasDerivAt_pow 2 y).const_mul (A2 / 2)) |>.const_mul σ)).congr_deriv ?_
      push_cast; ring
    · have := H ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg a]; linarith, a⟩
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg a] at this
      have h5 := neg_abs_le (σ * (A' y - A' 0 - y * A2))
      rw [abs_mul, hσ, one_mul] at h5
      linarith
  have b1 := bound 1 (by norm_num)
  have b2 := bound (-1) (by norm_num)
  rw [fA_zero d0, fA_pos A hx0, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0]
  have e : (A s - A 0) / s - A' 0 - x * (axm * A2 / 2) = (A s - A 0 - A' 0 * s - A2 / 2 * s ^ 2) / s := by
    rw [hs]; field_simp
  rw [e, abs_div, abs_of_pos s0, div_le_iff₀ s0, abs_le]
  have e2 : ε * x * s = ε / axm * s ^ 2 := by rw [hs]; field_simp
  rw [e2]; constructor <;> linarith

/-- `cot αᵢ = (tᵢ - tⱼ tₗ)/F` -/
theorem cot_eq {a b c : ℝ} (h : TriDots a b c) : cos (ang a b c) / sin (ang a b c) = (a - b * c) / √(gramD a b c) := by
  rw [cosAng _ _ _ h, sinAng _ _ _ h]
  have h1 := sqrt_pos.2 h.sq₂
  have h2 := sqrt_pos.2 h.sq₃
  have h3 := h.sqrt_pos
  field_simp

end KeplerHand.Ax
