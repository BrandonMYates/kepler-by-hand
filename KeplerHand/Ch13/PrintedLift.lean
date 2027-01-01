module

public import KeplerHand.Ch13.Printed
public import KeplerHand.Ch13.Integrals

/-! Section 14 (`sec:SquareLift`) in the printed form, `T = (1+u)/2`, `t = K - s`, `μ = ms T s`, `d = dd T s`,
`D = D T s`, `1/√D = is T s`. Nothing depends on this file.
* `br f s = ⟨f⟩ = ∫₀¹ f(sz) dz`; `F1 u s, F2 u s, F3 u s, F4 u s`: the functions `f₁, …, f₄` at `x = s/m`.
* `chordJ_one`, `chordJ_mul_one`: the values of `𝓙` at `λ = 1`.
* `beta_derivs`: the three derivatives of the starting angles.
* `f1_brackets`, `f2_brackets`: the four bracket formulas, for `0 ≤ u ≤ h`, `0 ≤ s ≤ m`.
* `f1_mono`, `f1_convex`, `second_a`, `second_b`: monotone in `u`, convex in `s`.
* `f1_closed`: the formula for `2s(1-T²)f₁'`; `f1_ends`: the two printed pairs.
* `f3_second`: `f₃''` as a secant slope with the printed bound.
* `F4_eq`, `F4_second`, `F4_one`, `edge_coeffs`, `F4_end`: the edge.
* `table_lift`: the table for the functions themselves. -/

@[expose] public section

set_option linter.style.longLine false
open Real Filter Topology intervalIntegral
namespace KeplerHand.Ax.Lft

/-! ### Values at `λ = 1` -/

/-- `𝓙(P)` at `λ = 1` is `P(0) - P(h) + hP'(h)` -/
theorem chordJ_one {P : ℝ → ℝ} {P' h : ℝ} (hP : HasDerivAt P P' h) :
    Tendsto (chordJ h P) (𝓝[<] 1) (𝓝 (P 0 - P h + h * P')) := by
  have q : HasDerivAt (fun l : ℝ => P (h * l)) (h * P') 1 := by
    have h1 : HasDerivAt P P' (h * 1) := by rwa [mul_one]
    refine (h1.comp 1 ((hasDerivAt_id (1:ℝ)).const_mul h)).congr_deriv (by ring)
  have r := (hasDerivAt_iff_tendsto_slope.1 q).mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝[≠] 1 from nhdsWithin_mono _ (fun x (hx : x < 1) => (ne_of_lt hx : x ≠ 1)))
  have l1 : Tendsto (fun l : ℝ => l⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have := (continuousAt_inv₀ (one_ne_zero (α := ℝ))).tendsto
    rw [inv_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have k := l1.mul (r.const_add (P 0 - P h))
  rw [one_mul] at k
  refine k.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with l hl
  have a : l ≠ 0 := hl.1.ne'
  have b : 1 - l ≠ 0 := by linarith [hl.2]
  have c : l - 1 ≠ 0 := by linarith [hl.2]
  rw [slope_def_field, mul_one]
  unfold chordJ
  field_simp
  ring
/-- `𝓙(uP)` at `λ = 1` is `h²P'(h)` -/
theorem chordJ_mul_one {P : ℝ → ℝ} {P' h : ℝ} (hP : HasDerivAt P P' h) :
    Tendsto (chordJ h (fun u => u * P u)) (𝓝[<] 1) (𝓝 (h ^ 2 * P')) := by
  have := chordJ_one (P := fun u => u * P u) ((hasDerivAt_id h).mul hP)
  simp only [id] at this
  rwa [show 0 * P 0 - h * P h + h * (1 * P h + h * P') = h ^ 2 * P' by ring] at this

/-! ### Averages -/

/-- `⟨f⟩`, the average of `f(sz)` over `0 ≤ z ≤ 1` -/
noncomputable def br (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ z in (0:ℝ)..1, f (s * z)

theorem br_mem {s z : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) (hz : z ∈ Set.Icc (0:ℝ) 1) : s * z ∈ Set.Icc 0 axm :=
  ⟨mul_nonneg h0 hz.1, by nlinarith [hz.1, hz.2]⟩
theorem br_cont {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 axm)) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    ContinuousOn (fun z => f (s * z)) (Set.Icc 0 1) :=
  hc.comp (by fun_prop) fun _ hz => br_mem h0 h1 hz
theorem br_int {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 axm)) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    IntervalIntegrable (fun z => f (s * z)) MeasureTheory.volume 0 1 :=
  (br_cont hc h0 h1).intervalIntegrable_of_Icc zero_le_one
theorem br_zero (f : ℝ → ℝ) : br f 0 = f 0 := by simp [br]
theorem br_smul (k : ℝ) (f : ℝ → ℝ) (s : ℝ) : br (fun x => k * f x) s = k * br f s := by
  unfold br; rw [integral_const_mul]
theorem br_congr {f g : ℝ → ℝ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) (h : ∀ x, 0 ≤ x → x ≤ axm → f x = g x) : br f s = br g s := by
  unfold br
  refine integral_congr fun _ hz => ?_
  rw [Set.uIcc_of_le zero_le_one] at hz
  exact h _ (br_mem h0 h1 hz).1 (br_mem h0 h1 hz).2
theorem br_mono {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 axm)) (hg : ContinuousOn g (Set.Icc 0 axm)) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ axm) (h : ∀ x, 0 ≤ x → x ≤ axm → f x ≤ g x) : br f s ≤ br g s :=
  integral_mono_on zero_le_one (br_int hf h0 h1) (br_int hg h0 h1) fun _ hz =>
    h _ (br_mem h0 h1 hz).1 (br_mem h0 h1 hz).2
theorem br_convex {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 axm)) (h : ConvexOn ℝ (Set.Icc 0 axm) f) :
    ConvexOn ℝ (Set.Icc 0 axm) (br f) := by
  refine ⟨convex_Icc _ _, fun s hs r hr p q hp hq hpq => ?_⟩
  have hv := (convex_Icc (0:ℝ) axm) hs hr hp hq hpq
  have i1 := (br_int hf hs.1 hs.2).const_mul p
  have i2 := (br_int hf hr.1 hr.2).const_mul q
  have := integral_mono_on zero_le_one (br_int hf hv.1 hv.2) (i1.add i2) fun z hz => by
    have := h.2 (br_mem hs.1 hs.2 hz) (br_mem hr.1 hr.2 hz) hp hq hpq
    simp only [smul_eq_mul] at this ⊢
    rw [show (p * s + q * r) * z = p * (s * z) + q * (r * z) by ring]
    exact this
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at this
  exact this

/-- the average is the difference quotient of a primitive, `s = 0` included -/
theorem br_dslope {F f : ℝ → ℝ} (h : ∀ x, 0 ≤ x → x ≤ axm → HasDerivAt F (f x) x) (hc : ContinuousOn f (Set.Icc 0 axm))
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ axm) : dslope F 0 s = br f s := by
  rcases h0.eq_or_lt with rfl | s0
  · rw [br_zero, dslope_same, (h 0 le_rfl h1).deriv]
  · have key : s * br f s = F s - F 0 := by
      unfold br
      rw [← integral_const_mul]
      have := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun z => F (s * z)) (f' := fun z => s * f (s * z))
        (fun z hz => by
          rw [Set.uIcc_of_le zero_le_one] at hz
          have m := br_mem h0 h1 hz
          exact ((h _ m.1 m.2).comp z ((hasDerivAt_id z).const_mul s)).congr_deriv (by ring))
        ((br_int hc h0 h1).const_mul s)
      rw [this, mul_one, mul_zero]
    rw [dslope_of_ne _ s0.ne', slope_def_field, sub_zero, div_eq_iff s0.ne', ← key]; ring

/-- differentiation under the average, in the lift -/
theorem br_deriv {g g' : ℝ → ℝ → ℝ}
    (h : ∀ v ∈ Set.Icc (-0.02:ℝ) 0.28, ∀ x ∈ Set.Icc 0 axm, HasDerivAt (fun v => g v x) (g' v x) v)
    (c : ∀ v ∈ Set.Icc (-0.02:ℝ) 0.28, ContinuousOn (g v) (Set.Icc 0 axm))
    (c' : ContinuousOn (Function.uncurry g') (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm))
    {u s : ℝ} (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (fun v => br (g v) s) (br (g' u) s) u := by
  have hV : Set.Icc (-0.02:ℝ) 0.28 ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith)
  have hu : u ∈ Set.Icc (-0.02:ℝ) 0.28 := mem_of_mem_nhds hV
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn c'
  have cu : ContinuousOn (g' u) (Set.Icc 0 axm) :=
    c'.comp (f := fun x => (u, x)) (by fun_prop) fun x hx => ⟨hu, hx⟩
  have mem : ∀ z ∈ Set.uIoc (0:ℝ) 1, s * z ∈ Set.Icc 0 axm := fun z hz => by
    rw [Set.uIoc_of_le zero_le_one] at hz
    exact br_mem h0 h1 ⟨hz.1.le, hz.2⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun v z => g v (s * z)) (F' := fun v z => g' v (s * z))
    (bound := fun _ => C) hV ?_ (br_int (c u hu) h0 h1) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hV] with v hv using (intervalIntegrable_iff.1 (br_int (c v hv) h0 h1)).aestronglyMeasurable
  · exact (intervalIntegrable_iff.1 (br_int cu h0 h1)).aestronglyMeasurable
  · exact Eventually.of_forall fun z hz v hv => hC (v, s * z) ⟨hv, mem z hz⟩
  · exact Eventually.of_forall fun z hz v hv => h v hv _ (mem z hz)

/-! ### The integrands on a slightly larger range -/

structure Wd (t u : ℝ) : Prop where
  Wp : 0 < W t ((1+u)/2)
  q : 0 < 1 - t ^ 2
  t0 : -0.207 ≤ t
  t1 : t ≤ 11/27
  T0 : 0.49 ≤ (1+u)/2
  T1 : (1+u)/2 ≤ 0.64

variable {t u s : ℝ}
theorem Wd.j_pos (h : Wd t u) : 0 < j t u := iv_pos h.Wp
theorem Wd.j_sq (h : Wd t u) : j t u ^ 2 * W t ((1+u)/2) = 1 := iv_sq h.Wp

theorem wd {v x : ℝ} (hv : v ∈ Set.Icc (-0.02:ℝ) 0.28) (hx : x ∈ Set.Icc 0 axm) : Wd (11/27 - x) v := by
  obtain ⟨a, b⟩ := s_t hx.1 hx.2
  have c : (0.49:ℝ) ≤ (1+v)/2 := by linarith [hv.1]
  have d : (1+v)/2 ≤ (0.64:ℝ) := by linarith [hv.2]
  refine ⟨?_, by nlinarith, a, b, c, d⟩
  rw [W_eq]
  have e : (11/27 - x - 11/27*((1+v)/2))^2 ≤ 0.47^2 := by
    apply sq_le_sq' <;> linarith
  nlinarith
theorem Wd.tri (h : Wd t u) : TriDots t (11/27) ((1+u)/2) :=
  ⟨by linarith [h.t0], by linarith [h.t1], by norm_num, by norm_num, by linarith [h.T0], by linarith [h.T1], h.Wp⟩

theorem dj (h : Wd t u) : HasDerivAt (j t) (1/2 * mu t u * j t u ^ 3) u := by
  have hW : HasDerivAt (fun u => Ax.W t ((1+u)/2)) (-mu t u) u := by
    have q : HasDerivAt (fun u : ℝ => (1+u)/2) (1/2) u := ((hasDerivAt_id u).const_add 1).div_const 2
    have := (((q.pow 2).const_sub 1).mul_const (1 - (11/27:ℝ)^2)).sub (((q.const_mul (11/27)).const_sub t).pow 2)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => W_eq t _)).congr_deriv ?_
    unfold mu; push_cast; ring
  have hs := sqrt_pos.2 h.Wp
  refine ((hW.sqrt h.Wp.ne').inv hs.ne').congr_deriv ?_
  unfold j iv
  field_simp

theorem dj3 (h : Wd t u) : HasDerivAt (fun u => j t u ^ 3) (3/2 * mu t u * j t u ^ 5) u := by
  refine ((dj h).pow 3).congr_deriv ?_
  push_cast; ring

theorem dj' (h : Wd t u) : HasDerivAt (fun u => 1/2 * mu t u * j t u ^ 3)
    (1/4 * j t u ^ 3 + 3/4 * mu t u ^ 2 * j t u ^ 5) u := by
  refine (((dmu t u).const_mul (1/2)).mul (dj3 h)).congr_deriv ?_
  ring


theorem dp2 (h : Wd t u) : HasDerivAt (fun u => -mu t u * j t u / (1 - t^2))
    (-(1 - (11/27)^2)/2 * j t u ^ 3) u := by
  refine (((dmu t u).neg.mul (dj h)).div_const (1 - t^2)).congr_deriv ?_
  rw [div_eq_iff h.q.ne']
  have e := h.j_sq
  have e2 := W_mu t u
  simp only [Pi.neg_apply]
  linear_combination (1/2 * j t u) * e - (1/2 * j t u ^ 3) * e2

theorem dp2' (h : Wd t u) : HasDerivAt (fun u => -(1 - (11/27:ℝ)^2)/2 * j t u ^ 3)
    (-(1 - (11/27)^2)*(3/4) * (mu t u * j t u ^ 5)) u := by
  refine ((dj3 h).const_mul (-(1 - (11/27:ℝ)^2)/2)).congr_deriv ?_
  ring

/-- integrand of `s f₃` -/
theorem dp3 (h : Wd t u) : HasDerivAt (fun u => -(11/27 - (1+u)/2*t) * j t u / (1 - t^2))
    (1/2 * ((t - 11/27*((1+u)/2)) * j t u ^ 3)) u := by
  have q : HasDerivAt (fun u : ℝ => (1+u)/2) (1/2) u := ((hasDerivAt_id u).const_add 1).div_const 2
  refine ((((q.mul_const t).const_sub (11/27)).neg.mul (dj h)).div_const (1 - t^2)).congr_deriv ?_
  rw [div_eq_iff h.q.ne']
  have e := h.j_sq
  rw [W_eq] at e
  unfold mu
  simp only [Pi.neg_apply]
  linear_combination (-(t/2) * j t u) * e

theorem dp3' (h : Wd t u) : HasDerivAt (fun u => 1/2 * ((t - 11/27*((1+u)/2)) * j t u ^ 3))
    (1/4 * (3 * mu t u * (t - 11/27*((1+u)/2)) * j t u ^ 5 - 11/27 * j t u ^ 3)) u := by
  have q : HasDerivAt (fun u : ℝ => (1+u)/2) (1/2) u := ((hasDerivAt_id u).const_add 1).div_const 2
  refine ((((q.const_mul (11/27)).const_sub t).mul (dj3 h)).const_mul (1/2)).congr_deriv ?_
  ring


/-! ### Continuity -/

theorem cj : ContinuousOn (fun p : ℝ × ℝ => j (11/27 - p.2) p.1) (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) := by
  unfold j iv
  refine ContinuousOn.inv₀ (Continuous.continuousOn ?_) fun p hp => (sqrt_pos.2 (wd hp.1 hp.2).Wp).ne'
  unfold W gramD; fun_prop
theorem cq : ContinuousOn (fun p : ℝ × ℝ => (1 - (11/27 - p.2)^2)⁻¹) (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - (11/27 - p.2)^2)) fun _ hp => (wd hp.1 hp.2).q.ne'
theorem slice {G : ℝ × ℝ → ℝ} (h : ContinuousOn G (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm)) {v : ℝ}
    (hv : v ∈ Set.Icc (-0.02:ℝ) 0.28) : ContinuousOn (fun x => G (v, x)) (Set.Icc 0 axm) :=
  h.comp (f := fun x => (v, x)) (by fun_prop) fun _ hx => ⟨hv, hx⟩

/-- a polynomial in `u, x, 1/√D, 1/(1-t²)` is continuous -/
theorem cpoly {f : ℝ → ℝ → ℝ} (φ : ℝ × ℝ × ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (e : ∀ v x, f v x = φ (v, x, j (11/27 - x) v, (1 - (11/27 - x)^2)⁻¹)) :
    ContinuousOn (Function.uncurry f) (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) := by
  have : Function.uncurry f = φ ∘ fun p : ℝ × ℝ => (p.1, p.2, j (11/27 - p.2) p.1, (1 - (11/27 - p.2)^2)⁻¹) := by
    funext p; exact e p.1 p.2
  rw [this]
  exact hφ.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_snd.prodMk (cj.prodMk cq)))

theorem c10 : ContinuousOn (Function.uncurry fun v x => j (11/27 - x) v) (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  cpoly (fun q => q.2.2.1) (by fun_prop) fun _ _ => rfl
theorem c11 : ContinuousOn (Function.uncurry fun v x => 1/2 * mu (11/27 - x) v * j (11/27 - x) v ^ 3) (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  cpoly (fun q => 1/2 * ((1 + q.1)/2 - 11/27*(11/27 - q.2.1)) * q.2.2.1 ^ 3) (by fun_prop) fun _ _ => rfl
theorem c12 : ContinuousOn (Function.uncurry fun v x => 1/4 * j (11/27 - x) v ^ 3 + 3/4 * mu (11/27 - x) v ^ 2 * j (11/27 - x) v ^ 5)
    (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  cpoly (fun q => 1/4 * q.2.2.1 ^ 3 + 3/4 * ((1 + q.1)/2 - 11/27*(11/27 - q.2.1)) ^ 2 * q.2.2.1 ^ 5) (by fun_prop) fun _ _ => rfl
theorem c20 : ContinuousOn (Function.uncurry fun v x => -mu (11/27 - x) v * j (11/27 - x) v / (1 - (11/27 - x)^2))
    (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  cpoly (fun q => -((1 + q.1)/2 - 11/27*(11/27 - q.2.1)) * q.2.2.1 * q.2.2.2) (by fun_prop) fun _ _ => div_eq_mul_inv _ _
theorem c21 : ContinuousOn (Function.uncurry fun v x => -(1 - (11/27:ℝ)^2)/2 * j (11/27 - x) v ^ 3)
    (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  cpoly (fun q => -(1 - (11/27:ℝ)^2)/2 * q.2.2.1 ^ 3) (by fun_prop) fun _ _ => rfl
theorem c22 : ContinuousOn (Function.uncurry fun v x => -(1 - (11/27:ℝ)^2)*(3/4) * (mu (11/27 - x) v * j (11/27 - x) v ^ 5))
    (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  cpoly (fun q => -(1 - (11/27:ℝ)^2)*(3/4) * (((1 + q.1)/2 - 11/27*(11/27 - q.2.1)) * q.2.2.1 ^ 5)) (by fun_prop) fun _ _ => rfl
theorem c30 : ContinuousOn (Function.uncurry fun v x => -(11/27 - (1+v)/2*(11/27 - x)) * j (11/27 - x) v / (1 - (11/27 - x)^2))
    (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  cpoly (fun q => -(11/27 - (1+q.1)/2*(11/27 - q.2.1)) * q.2.2.1 * q.2.2.2) (by fun_prop) fun _ _ => div_eq_mul_inv _ _
theorem c31 : ContinuousOn (Function.uncurry fun v x => 1/2 * ((11/27 - x - 11/27*((1+v)/2)) * j (11/27 - x) v ^ 3))
    (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  cpoly (fun q => 1/2 * ((11/27 - q.2.1 - 11/27*((1+q.1)/2)) * q.2.2.1 ^ 3)) (by fun_prop) fun _ _ => rfl
theorem c32 : ContinuousOn (Function.uncurry fun v x => 1/4 * (3 * mu (11/27 - x) v * (11/27 - x - 11/27*((1+v)/2)) * j (11/27 - x) v ^ 5 - 11/27 * j (11/27 - x) v ^ 3))
    (Set.Icc (-0.02:ℝ) 0.28 ×ˢ Set.Icc 0 axm) :=
  cpoly (fun q => 1/4 * (3 * ((1 + q.1)/2 - 11/27*(11/27 - q.2.1)) * (11/27 - q.2.1 - 11/27*((1+q.1)/2)) * q.2.2.1 ^ 5 - 11/27 * q.2.2.1 ^ 3)) (by fun_prop) fun _ _ => rfl

theorem inV (a : 0 ≤ u) (b : u ≤ 0.26) : u ∈ Set.Icc (-0.02:ℝ) 0.28 := ⟨by linarith, by linarith⟩

/-! ### The functions as averages -/

/-- `f₁, f₂, f₃` at `x = s/m` -/
noncomputable def F1 (u s : ℝ) : ℝ := dslope (axA1 u) 0 s
noncomputable def F2 (u s : ℝ) : ℝ := dslope (axA2 u) 0 s
noncomputable def F3 (u s : ℝ) : ℝ := dslope (axA3 u) 0 s
theorem F_fA (A : ℝ → ℝ) (x : ℝ) : fA A x = dslope A 0 (axm * x) := rfl

theorem dA {v x : ℝ} (hv : v ∈ Set.Icc (-0.02:ℝ) 0.28) (hx : x ∈ Set.Icc 0 axm) :
    HasDerivAt (axA1 v) (j (11/27 - x) v) x ∧
    HasDerivAt (axA2 v) (-mu (11/27 - x) v * j (11/27 - x) v / (1 - (11/27 - x)^2)) x ∧
    HasDerivAt (axA3 v) (-(11/27 - (1+v)/2*(11/27 - x)) * j (11/27 - x) v / (1 - (11/27 - x)^2)) x := by
  have H := (wd hv hx).tri
  refine ⟨(angDeriv _ _ _ _ _ _ x (ds x) (hasDerivAt_const x (11/27)) (hasDerivAt_const x ((1+v)/2)) H).congr_deriv ?_,
    (angDeriv _ _ _ _ _ _ x (hasDerivAt_const x (11/27)) (hasDerivAt_const x ((1+v)/2)) (ds x) H.rot).congr_deriv ?_,
    (angDeriv _ _ _ _ _ _ x (hasDerivAt_const x ((1+v)/2)) (ds x) (hasDerivAt_const x (11/27)) H.rot.rot).congr_deriv ?_⟩
  · unfold j iv W; simp [div_eq_mul_inv]
  · rw [gramD_rot]; unfold mu j iv W; simp only [div_eq_mul_inv]; ring
  · rw [gramD_rot, gramD_rot]; unfold j iv W; simp only [div_eq_mul_inv]; ring

theorem F1_br {v : ℝ} (hv : v ∈ Set.Icc (-0.02:ℝ) 0.28) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    F1 v s = br (fun x => j (11/27 - x) v) s :=
  br_dslope (fun _ a b => (dA hv ⟨a, b⟩).1) (slice c10 hv) h0 h1
theorem F2_br {v : ℝ} (hv : v ∈ Set.Icc (-0.02:ℝ) 0.28) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    F2 v s = br (fun x => -mu (11/27 - x) v * j (11/27 - x) v / (1 - (11/27 - x)^2)) s :=
  br_dslope (fun _ a b => (dA hv ⟨a, b⟩).2.1) (slice c20 hv) h0 h1
theorem F3_br {v : ℝ} (hv : v ∈ Set.Icc (-0.02:ℝ) 0.28) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    F3 v s = br (fun x => -(11/27 - (1+v)/2*(11/27 - x)) * j (11/27 - x) v / (1 - (11/27 - x)^2)) s :=
  br_dslope (fun _ a b => (dA hv ⟨a, b⟩).2.2) (slice c30 hv) h0 h1

theorem near {F G : ℝ → ℝ} {F' : ℝ} (a : 0 ≤ u) (b : u ≤ 0.26) (h : HasDerivAt G F' u)
    (e : ∀ v ∈ Set.Icc (-0.02:ℝ) 0.28, F v = G v) : HasDerivAt F F' u := by
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show (-0.02:ℝ) < u by linarith) (show u < 0.28 by linarith)] with v hv using e v hv

/-! ### Printed notation -/

/-- `D = (1-T²)(1-K²) - d²` -/
noncomputable def D (T s : ℝ) : ℝ := (1 - T^2) * (1 - (11/27)^2) - dd T s ^ 2
/-- `D₀ = (1-T)(1+T-2K²)` -/
noncomputable def D0 (T : ℝ) : ℝ := (1 - T) * (1 + T - 2 * (11/27)^2)
theorem D_W (T s : ℝ) : D T s = W (11/27 - s) T := by rw [W_eq]; rfl
theorem D_zero (T : ℝ) : D T 0 = D0 T := by unfold D D0 dd; ring
theorem is_D (T s : ℝ) : is T s = 1 / √(D T s) := by rw [D_W, one_div]; rfl
/-- `D₀ ∈ (.48, .585)` -/
theorem D0_range (a : 0 ≤ u) (b : u ≤ 0.26) : 0.48 < D0 ((1+u)/2) ∧ D0 ((1+u)/2) < 0.585 := by
  unfold D0; constructor <;> nlinarith
theorem D_pos (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) : 0 < D ((1+u)/2) s := by
  rw [D_W]; exact (wd (inV a b) ⟨h0, h1⟩).Wp
/-- `D < .626` -/
theorem D_ub (a : 0 ≤ u) : D ((1+u)/2) s < 0.626 := by
  unfold D; nlinarith [sq_nonneg (dd ((1+u)/2) s)]
/-- `μ > .33` -/
theorem mu_gt (a : 0 ≤ u) (h0 : 0 ≤ s) : 0.33 < ms ((1+u)/2) s := by unfold ms; linarith
theorem pow3 {x : ℝ} (h : 0 < x) : (1 / √x) ^ 3 = x ^ (-3/2 : ℝ) := by
  rw [sqrt_eq_rpow, one_div, ← rpow_neg h.le, ← rpow_natCast, ← rpow_mul h.le]; norm_num
theorem pow5 {x : ℝ} (h : 0 < x) : (1 / √x) ^ 5 = x ^ (-5/2 : ℝ) := by
  rw [sqrt_eq_rpow, one_div, ← rpow_neg h.le, ← rpow_natCast, ← rpow_mul h.le]; norm_num
theorem j3 (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) : j (11/27 - s) u ^ 3 = D ((1+u)/2) s ^ (-3/2 : ℝ) := by
  rw [← pow3 (D_pos a b h0 h1), ← is_D]; rfl
theorem j5 (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) : j (11/27 - s) u ^ 5 = D ((1+u)/2) s ^ (-5/2 : ℝ) := by
  rw [← pow5 (D_pos a b h0 h1), ← is_D]; rfl

/-! ### The angles -/

/-- `β₁', β₁'', β₃''` -/
theorem beta_derivs (a : 0 ≤ u) (b : u ≤ 0.26) : ∃ b1' b3' : ℝ → ℝ,
    (∀ u, 0 ≤ u → u ≤ 0.26 → HasDerivAt (fun u => axA1 u 0 - Astar) (b1' u) u ∧
      b1' u = 11/27 / (2 * (1 + (1+u)/2) * √(D0 ((1+u)/2))) ∧ HasDerivAt (fun u => axA3 u 0 - Astar) (b3' u) u) ∧
    HasDerivAt b1' (b1' u / 2 * (((1+u)/2 - (11/27)^2) / D0 ((1+u)/2) - 1 / (1 + (1+u)/2))) u ∧
    HasDerivAt b3' (-(((1+u)/2 - (11/27)^2) / (4 * D0 ((1+u)/2) ^ (3/2 : ℝ)))) u := by
  have jD : ∀ u, j (11/27) u = 1 / √(D0 ((1+u)/2)) := fun u => by
    rw [← D_zero, ← is_D]; unfold is j; rw [sub_zero]
  have p0 : 0 < D0 ((1+u)/2) := by linarith [(D0_range a b).1]
  refine ⟨_, _, fun u a b => ⟨(db1 angDeriv a b).sub_const _, ?_, (db3 angDeriv a b).sub_const _⟩, ?_, ?_⟩
  · rw [jD]
    have := sqrt_pos.2 (show 0 < D0 ((1+u)/2) by linarith [(D0_range a b).1])
    have : (0:ℝ) < 1 + (1+u)/2 := by linarith
    field_simp; norm_num
  · refine (db1' a b).congr_deriv ?_
    have : j (11/27) u ^ 2 = 1 / D0 ((1+u)/2) := by rw [jD, div_pow, one_pow, sq_sqrt p0.le]
    rw [this]; unfold mu; ring
  · refine ((Ax.dj (Rg.K a b)).const_mul (-(1/2))).congr_deriv ?_
    have : j (11/27) u ^ 3 = (D0 ((1+u)/2) ^ (3/2 : ℝ))⁻¹ := by
      rw [jD, pow3 p0, ← rpow_neg p0.le]; norm_num
    rw [this]; unfold mu
    have := rpow_pos_of_pos p0 (3/2)
    field_simp; ring

/-- `f₁' = ½⟨μD^{-3/2}⟩`, `f₁'' = ¼⟨D^{-3/2} + 3μ²D^{-5/2}⟩` -/
theorem f1_brackets (h0 : 0 ≤ s) (h1 : s ≤ axm) : ∃ F' : ℝ → ℝ, ∀ u, 0 ≤ u → u ≤ 0.26 →
    HasDerivAt (fun u => F1 u s) (F' u) u ∧
    F' u = 1/2 * br (fun x => ms ((1+u)/2) x * D ((1+u)/2) x ^ (-3/2 : ℝ)) s ∧
    HasDerivAt F' (1/4 * br (fun x => D ((1+u)/2) x ^ (-3/2 : ℝ) + 3 * ms ((1+u)/2) x ^ 2 * D ((1+u)/2) x ^ (-5/2 : ℝ)) s) u := by
  refine ⟨fun u => br (fun x => 1/2 * mu (11/27 - x) u * j (11/27 - x) u ^ 3) s, fun u a b => ⟨?_, ?_, ?_⟩⟩
  · exact near a b (br_deriv (fun v hv x hx => dj (wd hv hx)) (fun v hv => slice c10 hv) c11 a b h0 h1) fun v hv => F1_br hv h0 h1
  · rw [← br_smul]
    refine br_congr h0 h1 fun x c d => ?_
    rw [j3 a b c d, mul_assoc]; rfl
  · refine (br_deriv (fun v hv x hx => dj' (wd hv hx)) (fun v hv => slice c11 hv) c12 a b h0 h1).congr_deriv ?_
    rw [← br_smul]
    refine br_congr h0 h1 fun x c d => ?_
    rw [j3 a b c d, j5 a b c d]
    unfold ms mu; ring

/-- `f₂' = -½(1-K²)⟨D^{-3/2}⟩`, `f₂'' = -¾(1-K²)⟨μD^{-5/2}⟩` -/
theorem f2_brackets (h0 : 0 ≤ s) (h1 : s ≤ axm) : ∃ F' : ℝ → ℝ, ∀ u, 0 ≤ u → u ≤ 0.26 →
    HasDerivAt (fun u => F2 u s) (F' u) u ∧
    F' u = -(1/2) * (1 - (11/27)^2) * br (fun x => D ((1+u)/2) x ^ (-3/2 : ℝ)) s ∧
    HasDerivAt F' (-(3/4) * (1 - (11/27)^2) * br (fun x => ms ((1+u)/2) x * D ((1+u)/2) x ^ (-5/2 : ℝ)) s) u := by
  refine ⟨fun u => br (fun x => -(1 - (11/27:ℝ)^2)/2 * j (11/27 - x) u ^ 3) s, fun u a b => ⟨?_, ?_, ?_⟩⟩
  · exact near a b (br_deriv (fun v hv x hx => dp2 (wd hv hx)) (fun v hv => slice c20 hv) c21 a b h0 h1) fun v hv => F2_br hv h0 h1
  · rw [← br_smul]
    refine br_congr h0 h1 fun x c d => ?_
    rw [j3 a b c d]; ring
  · refine (br_deriv (fun v hv x hx => dp2' (wd hv hx)) (fun v hv => slice c21 hv) c22 a b h0 h1).congr_deriv ?_
    rw [← br_smul]
    refine br_congr h0 h1 fun x c d => ?_
    rw [j5 a b c d]
    unfold ms mu; ring

/-! ### `f₁`: monotone in `u`, convex in `s` -/

theorem aF_eq (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) : aF ((1+u)/2) s = ms ((1+u)/2) s * D ((1+u)/2) s ^ (-3/2 : ℝ) := by
  rw [← j3 a b h0 h1]; rfl
theorem cF_eq (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    cF ((1+u)/2) s = 1/4 * (D ((1+u)/2) s ^ (-3/2 : ℝ) + 3 * ms ((1+u)/2) s ^ 2 * D ((1+u)/2) s ^ (-5/2 : ℝ)) := by
  rw [← j3 a b h0 h1, ← j5 a b h0 h1]; unfold cF is j; ring
theorem T01 (a : 0 ≤ u) (b : u ≤ 0.26) : (0.5:ℝ) ≤ (1+u)/2 ∧ (1+u)/2 ≤ 0.63 := ⟨by linarith, by linarith⟩
theorem aF_cont (a : 0 ≤ u) (b : u ≤ 0.26) : ContinuousOn (aF ((1+u)/2)) (Set.Icc 0 axm) :=
  fun _ hx => (daF (T01 a b).1 (T01 a b).2 hx.1 hx.2).continuousAt.continuousWithinAt
theorem cF_cont (a : 0 ≤ u) (b : u ≤ 0.26) : ContinuousOn (cF ((1+u)/2)) (Set.Icc 0 axm) :=
  fun _ hx => (dcF (T01 a b).1 (T01 a b).2 hx.1 hx.2).continuousAt.continuousWithinAt

/-- "Both `f₁` derivatives increase in `u`": `f₁' = ½⟨aF⟩`, `f₁'' = ⟨cF⟩` by `aF_eq`, `cF_eq` -/
theorem f1_mono {v : ℝ} (a : 0 ≤ u) (huv : u ≤ v) (b : v ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    br (aF ((1+u)/2)) s ≤ br (aF ((1+v)/2)) s ∧ br (cF ((1+u)/2)) s ≤ br (cF ((1+v)/2)) s := by
  have a' := a.trans huv
  have b' := huv.trans b
  have key : ∀ x, 0 ≤ x → x ≤ axm → 0 ≤ ms ((1+u)/2) x ∧ ms ((1+u)/2) x ≤ ms ((1+v)/2) x ∧
      0 ≤ is ((1+u)/2) x ∧ is ((1+u)/2) x ≤ is ((1+v)/2) x := fun x c d => by
    refine ⟨by linarith [mu_gt a c], by unfold ms; linarith, (is_pos (T01 a b').1 (T01 a b').2 c d).le, ?_⟩
    exact (rg c d a b').mono (rg c d a' b) huv
  constructor
  · refine br_mono (aF_cont a b') (aF_cont a' b) h0 h1 fun x c d => ?_
    obtain ⟨p, q, r, w⟩ := key x c d
    have := p.trans q
    unfold aF; gcongr
  · refine br_mono (cF_cont a b') (cF_cont a' b) h0 h1 fun x c d => ?_
    obtain ⟨p, q, r, w⟩ := key x c d
    have := p.trans q
    unfold cF; gcongr
/-- "and are convex in `s`" -/
theorem f1_convex (a : 0 ≤ u) (b : u ≤ 0.26) :
    ConvexOn ℝ (Set.Icc 0 axm) (br (aF ((1+u)/2))) ∧ ConvexOn ℝ (Set.Icc 0 axm) (br (cF ((1+u)/2))) :=
  ⟨br_convex (aF_cont a b) (aF_convex (T01 a b).1 (T01 a b).2), br_convex (cF_cont a b) (cF_convex (T01 a b).1 (T01 a b).2)⟩

theorem isq (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) : is ((1+u)/2) s ^ 2 = 1 / D ((1+u)/2) s := by
  rw [is_D, div_pow, one_pow, sq_sqrt (D_pos a b h0 h1).le]
/-- the second `s` derivative of `μD^{-3/2}` is `3D^{-5/2}(μ - 2Kd + 5μd²/D) > 0` -/
theorem second_a (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (aF ((1+u)/2)) (aF' ((1+u)/2) s) s ∧
    HasDerivAt (aF' ((1+u)/2)) (3 * D ((1+u)/2) s ^ (-5/2 : ℝ) * (ms ((1+u)/2) s - 2 * (11/27) * dd ((1+u)/2) s
      + 5 * ms ((1+u)/2) s * dd ((1+u)/2) s ^ 2 / D ((1+u)/2) s)) s ∧
    0 < ms ((1+u)/2) s - 2 * (11/27) * dd ((1+u)/2) s + 5 * ms ((1+u)/2) s * dd ((1+u)/2) s ^ 2 / D ((1+u)/2) s := by
  obtain ⟨hT, hT1⟩ := T01 a b
  refine ⟨daF hT hT1 h0 h1, (daF' hT hT1 h0 h1).congr_deriv ?_, ?_⟩
  · rw [isq a b h0 h1, show is ((1+u)/2) s ^ 5 = _ from j5 a b h0 h1]; ring
  · have m := mu_gt a h0
    have d := dd_ub hT h0
    have p := D_pos a b h0 h1
    have : 0 ≤ 5 * ms ((1+u)/2) s * dd ((1+u)/2) s ^ 2 / D ((1+u)/2) s := by
      have : 0 ≤ ms ((1+u)/2) s := by linarith
      positivity
    linarith
/-- the second `s` derivative of `μ²D^{-5/2}` is `2D^{-5/2}(K² - 10Kμd/D + (5/2)μ²/D + (35/2)μ²d²/D²) > 0` -/
theorem second_b (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) : ∃ B' : ℝ → ℝ,
    (∀ s, 0 ≤ s → s ≤ axm → HasDerivAt (fun s => ms ((1+u)/2) s ^ 2 * is ((1+u)/2) s ^ 5) (B' s) s ∧
      ms ((1+u)/2) s ^ 2 * is ((1+u)/2) s ^ 5 = ms ((1+u)/2) s ^ 2 * D ((1+u)/2) s ^ (-5/2 : ℝ)) ∧
    HasDerivAt B' (2 * D ((1+u)/2) s ^ (-5/2 : ℝ) * ((11/27)^2 - 10 * (11/27) * ms ((1+u)/2) s * dd ((1+u)/2) s / D ((1+u)/2) s
      + 5/2 * ms ((1+u)/2) s ^ 2 / D ((1+u)/2) s + 35/2 * ms ((1+u)/2) s ^ 2 * dd ((1+u)/2) s ^ 2 / D ((1+u)/2) s ^ 2)) s ∧
    0 < (11/27)^2 - 10 * (11/27) * ms ((1+u)/2) s * dd ((1+u)/2) s / D ((1+u)/2) s
      + 5/2 * ms ((1+u)/2) s ^ 2 / D ((1+u)/2) s + 35/2 * ms ((1+u)/2) s ^ 2 * dd ((1+u)/2) s ^ 2 / D ((1+u)/2) s ^ 2 := by
  obtain ⟨hT, hT1⟩ := T01 a b
  refine ⟨fun s => 2 * (11/27) * ms ((1+u)/2) s * is ((1+u)/2) s ^ 5 - 5 * ms ((1+u)/2) s ^ 2 * dd ((1+u)/2) s * is ((1+u)/2) s ^ 7,
    fun s h0 h1 => ⟨?_, by rw [show is ((1+u)/2) s ^ 5 = _ from j5 a b h0 h1]⟩, ?_, ?_⟩
  · refine (((dms _ s).pow 2).mul ((dis hT hT1 h0 h1).pow 5)).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; ring
  · have i := dis hT hT1 h0 h1
    refine ((((dms ((1+u)/2) s).const_mul (2 * (11/27))).mul (i.pow 5)).sub
      (((((dms ((1+u)/2) s).pow 2).const_mul 5).mul (ddd ((1+u)/2) s)).mul (i.pow 7))).congr_deriv ?_
    rw [← show is ((1+u)/2) s ^ 5 = _ from j5 a b h0 h1]
    have q := isq a b h0 h1
    simp only [div_eq_mul_inv, one_mul] at q ⊢
    rw [← inv_pow, ← q]
    simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring
  · have m := mu_gt a h0
    have p := D_pos a b h0 h1
    have p1 : D ((1+u)/2) s < 1 := by linarith [D_ub (s := s) a]
    set M := ms ((1+u)/2) s
    set E := D ((1+u)/2) s
    set d := dd ((1+u)/2) s
    have k : 0.33 ^ 2 ≤ M ^ 2 / E := by rw [le_div_iff₀ p]; nlinarith
    have e : (11/27)^2 - 10 * (11/27) * M * d / E + 5/2 * M ^ 2 / E + 35/2 * M ^ 2 * d ^ 2 / E ^ 2
        = 35/2 * (M * d / E - 2/7 * (11/27)) ^ 2 + (5/2 * (M ^ 2 / E) - 3/7 * (11/27)^2) := by field_simp; ring
    rw [e]
    have : 0 < 5/2 * (M ^ 2 / E) - 3/7 * (11/27)^2 := by linarith
    positivity

/-- `2s(1-T²)f₁' = (K-Tt)/√D - K(1-T)/√D₀` -/
theorem f1_closed (a : 0 ≤ u) (b : u ≤ 0.26) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    HasDerivAt (fun u => F1 u s) (1/2 * br (aF ((1+u)/2)) s) u ∧
    2 * s * (1 - ((1+u)/2)^2) * (1/2 * br (aF ((1+u)/2)) s)
      = (11/27 - (1+u)/2 * (11/27 - s)) / √(D ((1+u)/2) s) - 11/27 * (1 - (1+u)/2) / √(D0 ((1+u)/2)) := by
  obtain ⟨F', H⟩ := f1_brackets h0 h1
  obtain ⟨d1, d2, -⟩ := H u a b
  have e : br (aF ((1+u)/2)) s = br (fun x => ms ((1+u)/2) x * D ((1+u)/2) x ^ (-3/2 : ℝ)) s :=
    br_congr h0 h1 fun x c d => aF_eq a b c d
  refine ⟨by rw [e, ← d2]; exact d1, ?_⟩
  obtain ⟨hT, hT1⟩ := T01 a b
  have key : ∀ x, 0 ≤ x → x ≤ axm → HasDerivAt (fun x => (11/27 - (1+u)/2 * (11/27 - x)) * is ((1+u)/2) x)
      ((1 - ((1+u)/2)^2) * aF ((1+u)/2) x) x := fun x c d => by
    refine ((((ds x).const_mul ((1+u)/2)).const_sub (11/27)).mul (dis hT hT1 c d)).congr_deriv ?_
    have q : is ((1+u)/2) x ^ 2 * W (11/27 - x) ((1+u)/2) = 1 := iv_sq (wd (inV a b) ⟨c, d⟩).Wp
    rw [W_eq] at q
    unfold aF ms dd
    linear_combination (-((1+u)/2) * is ((1+u)/2) x) * q
  have := br_dslope key (continuousOn_const.mul (aF_cont a b)) h0 h1
  rw [br_smul] at this
  have k : 2 * s * (1 - ((1+u)/2)^2) * (1/2 * br (aF ((1+u)/2)) s) = s * ((1 - ((1+u)/2)^2) * br (aF ((1+u)/2)) s) := by ring
  rw [k, ← this, ← D_zero, div_eq_mul_one_div _ (√(D _ s)), div_eq_mul_one_div _ (√(D _ 0)), ← is_D, ← is_D]
  have := sub_smul_dslope (fun x => (11/27 - (1+u)/2 * (11/27 - x)) * is ((1+u)/2) x) 0 s
  simp only [sub_zero, smul_eq_mul] at this
  rw [this]; ring

/-- "In millionths the two pairs of upper bounds are `(46812, 47122)` and `(79618, 71572)`":
`f₁(0) - f₁(h) + hf₁'(h)` and `h²f₁'(h)`, at `s = 0` and `s = m`. -/
theorem f1_ends : ∃ q0 qm : ℝ, HasDerivAt (fun u => F1 u 0) q0 0.26 ∧ HasDerivAt (fun u => F1 u axm) qm 0.26 ∧
    F1 0 0 - F1 0.26 0 + 0.26 * q0 ≤ 0.046812 ∧ 0.26 ^ 2 * q0 ≤ 0.047122 ∧
    F1 0 axm - F1 0.26 axm + 0.26 * qm ≤ 0.079618 ∧ 0.26 ^ 2 * qm ≤ 0.071572 := by
  have hm := axm_pos
  have h26 : (0:ℝ) ≤ 0.26 := by norm_num
  obtain ⟨e1, e2, e3, e4⟩ := lift_f1_ends
  refine ⟨_, _, (f1_closed h26 le_rfl le_rfl hm.le).1, (f1_closed h26 le_rfl hm.le le_rfl).1, ?_, ?_, ?_, ?_⟩
  · rw [F1_br (inV le_rfl h26) le_rfl hm.le, F1_br (inV h26 le_rfl) le_rfl hm.le, br_zero, br_zero, br_zero]
    refine le_trans (le_of_eq ?_) e1
    unfold psi1 aF is ms mu j; ring
  · rw [br_zero]
    refine le_trans (le_of_eq ?_) e2
    unfold psi2 aF is ms mu j; ring
  all_goals
    have g : 1/2 * br (aF ((1+0.26)/2)) axm = (G axm - G 0) / axm := by
      rw [← br_smul, ← br_dslope (F := G) (f := fun x => 1/2 * aF ((1+0.26)/2) x)
        (fun x c d => (dG c d).congr_deriv (by unfold aF is ms mu j; ring))
        (continuousOn_const.mul (aF_cont h26 le_rfl)) hm.le le_rfl, dslope_of_ne _ hm.ne', slope_def_field, sub_zero]
    rw [g]
  · unfold F1
    rw [dslope_of_ne _ hm.ne', slope_def_field, sub_zero, dslope_of_ne _ hm.ne', slope_def_field, sub_zero]
    refine le_trans (le_of_eq ?_) ((div_le_iff₀' hm).2 e3)
    unfold Psi1; ring
  · refine le_trans (le_of_eq ?_) ((div_le_iff₀' hm).2 e4)
    unfold Psi2; ring

/-! ### `f₃` -/

/-- `f₃''` is minus one quarter the secant slope of `μD^{-3/2}` from `0` to `s`, and
`f₃'' ≤ K(1-T)(2T-1-K²)/(4D₀^{5/2})` -/
theorem f3_second (h0 : 0 ≤ s) (h1 : s ≤ axm) : ∃ F' : ℝ → ℝ, ∀ u, 0 ≤ u → u ≤ 0.26 →
    HasDerivAt (fun u => F3 u s) (F' u) u ∧ HasDerivAt F' (-(1/4) * dslope (aF ((1+u)/2)) 0 s) u ∧
    -(1/4) * dslope (aF ((1+u)/2)) 0 s
      ≤ 11/27 * (1 - (1+u)/2) * (2 * ((1+u)/2) - 1 - (11/27)^2) / (4 * D0 ((1+u)/2) ^ (5/2 : ℝ)) ∧
    0.0338 * (11/27 * (1 - (1+u)/2) * (2 * ((1+u)/2) - 1 - (11/27)^2) / (4 * D0 ((1+u)/2) ^ (5/2 : ℝ))) ≤ 0.002 := by
  have hm := axm_pos
  refine ⟨fun u => br (fun x => 1/2 * ((11/27 - x - 11/27*((1+u)/2)) * j (11/27 - x) u ^ 3)) s, fun u a b => ?_⟩
  obtain ⟨hT, hT1⟩ := T01 a b
  have cont' : ContinuousOn (aF' ((1+u)/2)) (Set.Icc 0 axm) :=
    fun x hx => (daF' hT hT1 hx.1 hx.2).continuousAt.continuousWithinAt
  have sec : dslope (aF ((1+u)/2)) 0 s = br (aF' ((1+u)/2)) s := br_dslope (fun x c d => daF hT hT1 c d) cont' h0 h1
  have mo : ∀ r, 0 ≤ r → r ≤ axm → aF' ((1+u)/2) 0 ≤ aF' ((1+u)/2) r := fun r c d => by
    have := nonneg_of_deriv (b := axm) (f := fun r => aF' ((1+u)/2) r - aF' ((1+u)/2) 0)
      (fun r c d => (daF' hT hT1 c d).sub_const _) (by simp) (fun r c d => aF2_nonneg hT hT1 c d) c d
    simpa using this
  have tan : aF' ((1+u)/2) 0 ≤ br (aF' ((1+u)/2)) s := by
    have := br_mono (f := fun _ => aF' ((1+u)/2) 0) continuousOn_const cont' h0 h1 mo
    simpa [br] using this
  have p0 : 0 < D0 ((1+u)/2) := by linarith [(D0_range a b).1]
  have hj : is ((1+u)/2) 0 = 1 / √(D0 ((1+u)/2)) := by rw [is_D, D_zero]
  have i5 : is ((1+u)/2) 0 ^ 5 = (D0 ((1+u)/2) ^ (5/2 : ℝ))⁻¹ := by
    rw [hj, pow5 p0, ← rpow_neg p0.le]; norm_num
  have sl : aF' ((1+u)/2) 0 = -(11/27 * (1 - (1+u)/2) * (2*((1+u)/2) - 1 - (11/27)^2)) * is ((1+u)/2) 0 ^ 5 := by
    have q : is ((1+u)/2) 0 ^ 2 * D0 ((1+u)/2) = 1 := by rw [← D_zero, isq a b le_rfl hm.le]; exact one_div_mul_cancel (D_pos a b le_rfl hm.le).ne'
    unfold D0 at q
    unfold aF' ms dd
    linear_combination (-(11/27) * is ((1+u)/2) 0 ^ 3) * q
  have form : 11/27 * (1 - (1+u)/2) * (2 * ((1+u)/2) - 1 - (11/27)^2) / (4 * D0 ((1+u)/2) ^ (5/2 : ℝ)) = -(1/4) * aF' ((1+u)/2) 0 := by
    rw [sl, i5]
    have := rpow_pos_of_pos p0 (5/2)
    field_simp
  refine ⟨near a b (br_deriv (fun v hv x hx => dp3 (wd hv hx)) (fun v hv => slice c30 hv) c31 a b h0 h1) fun v hv => F3_br hv h0 h1, ?_, ?_, ?_⟩
  · refine (br_deriv (fun v hv x hx => dp3' (wd hv hx)) (fun v hv => slice c31 hv) c32 a b h0 h1).congr_deriv ?_
    rw [sec, ← br_smul]
    refine br_congr h0 h1 fun x c d => ?_
    unfold aF' ms dd is mu j; ring
  · rw [form, sec]; linarith
  · rw [form, sl]
    have j0 := is_pos hT hT1 le_rfl hm.le
    have jj : is ((1+u)/2) 0 ≤ 1.444 := by
      have := (jK a b).2.1
      unfold is; rw [sub_zero]; exact this
    have j5 : is ((1+u)/2) 0 ^ 5 ≤ 1.444 ^ 5 := pow_le_pow_left₀ j0.le jj 5
    have bd : 11/27 * (1 - (1+u)/2) * (2*((1+u)/2) - 1 - (11/27)^2) ≤ 0.02 := by nlinarith
    have := mul_le_mul bd j5 (pow_pos j0 5).le (by norm_num)
    norm_num at this ⊢
    linarith

/-! ### The edge -/

/-- `f₄ = s(s/√(1-u) - √(1-u)/2)/√(c(c+s))` -/
noncomputable def F4 (u s : ℝ) : ℝ := s * (s / √(1 - u) - √(1 - u) / 2) / √(16/27 * (16/27 + s))
theorem F4_eq (hu : u < 1) (x : ℝ) : F4 u (axm * x) = f4 u x := by
  have hu' : 0 < 1 - u := by linarith
  have hs := sqrt_pos.2 hu'
  have e : √(2 * ((1 - u) / 2) * (16 / 27) * (16 / 27 + axm * x)) = √(1 - u) * √(16/27 * (16/27 + axm * x)) := by
    rw [← sqrt_mul hu'.le]; congr 1; ring
  unfold F4 f4
  rw [e, ← div_div]
  congr 1
  have hsq : √(1 - u) ^ 2 = 1 - u := sq_sqrt hu'.le
  field_simp
  rw [hsq]

/-- first and second derivative; the second increases in `u` -/
theorem F4_second (h0 : 0 ≤ s) (b : u ≤ 0.26) :
    HasDerivAt (fun u => F4 u s) (s * (s * (1/2 * e u ^ 3) + 1/4 * e u) / √(16/27 * (16/27 + s))) u ∧
    HasDerivAt (fun u => s * (s * (1/2 * e u ^ 3) + 1/4 * e u) / √(16/27 * (16/27 + s)))
      (s * (s * (3/4 * e u ^ 5) + 1/8 * e u ^ 3) / √(16/27 * (16/27 + s))) u ∧
    ∀ v, u ≤ v → v ≤ 0.26 → s * (s * (3/4 * e u ^ 5) + 1/8 * e u ^ 3) / √(16/27 * (16/27 + s))
      ≤ s * (s * (3/4 * e v ^ 5) + 1/8 * e v ^ 3) / √(16/27 * (16/27 + s)) := by
  refine ⟨?_, ?_, fun v huv hv => ?_⟩
  · refine ((((de b).const_mul s).sub ((dsq b).div_const 2)).const_mul s |>.div_const (√(16/27 * (16/27 + s)))).congr_deriv ?_
    ring
  · refine ((((de' b).const_mul s).add ((de b).const_mul (1/4))).const_mul s |>.div_const (√(16/27 * (16/27 + s)))).congr_deriv ?_
    ring
  · have := e_mono huv hv
    have := e_pos b
    gcongr

/-- `a₀`, `a₁` at `h = .26` -/
noncomputable def a0 : ℝ := -(1/2) + 1/2 * √(1 - 0.26) + 0.26 / (4 * √(1 - 0.26))
noncomputable def a1 : ℝ := 1 - 1 / √(1 - 0.26) + 0.26 / (2 * (1 - 0.26) ^ (3/2 : ℝ))
theorem edge_coeffs : 0 < a0 ∧ 0 < a1 := by
  have e : (1 - 0.26 : ℝ) ^ (3/2 : ℝ) = 0.74 * √(1 - 0.26) := by
    rw [sqrt_eq_rpow, show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add (by norm_num), rpow_one]; norm_num
  unfold a0 a1
  rw [e]
  constructor <;> num_bound
/-- "At `λ = 1` the error is `s(a₀+a₁s)/√(c(c+s))`" -/
theorem F4_one (s : ℝ) :
    F4 0 s - F4 0.26 s + 0.26 * (s * (s * (1/2 * e 0.26 ^ 3) + 1/4 * e 0.26) / √(16/27 * (16/27 + s)))
      = s * (a0 + a1 * s) / √(16/27 * (16/27 + s)) := by
  have hs : 0 < √(1 - 0.26 : ℝ) := sqrt_pos.2 (by norm_num)
  have h3 : (1 - 0.26 : ℝ) ^ (3/2 : ℝ) = √(1 - 0.26) ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have e0 : √(1 - 0 : ℝ) = 1 := by simp
  unfold F4 a0 a1 e
  rw [h3, e0]
  generalize √(1 - 0.26 : ℝ) = r at *
  generalize √(16/27 * (16/27 + s)) = q
  field_simp
  ring
/-- "Both coefficients are positive, so substitution at `s = m` suffices." -/
theorem F4_end (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    s * (a0 + a1 * s) / √(16/27 * (16/27 + s)) ≤ axm * (a0 + a1 * axm) / √(16/27 * (16/27 + axm)) ∧
    axm * (a0 + a1 * axm) / √(16/27 * (16/27 + axm)) ≤ 0.024 := by
  obtain ⟨p0, p1⟩ := edge_coeffs
  have hm := axm_pos
  constructor
  · have hc : 0 < 16/27 * (16/27 + s) := by positivity
    have hc1 : 0 < 16/27 * (16/27 + axm) := by positivity
    have hr : s / √(16/27 * (16/27 + s)) ≤ axm / √(16/27 * (16/27 + axm)) := by
      rw [div_le_div_iff₀ (sqrt_pos.2 hc) (sqrt_pos.2 hc1)]
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, mul_pow, sq_sqrt hc1.le, sq_sqrt hc.le]
      have k1 : 0 ≤ (axm - s) * (axm + s) := mul_nonneg (by linarith) (by linarith)
      have k2 : 0 ≤ s * axm * (axm - s) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    rw [mul_div_right_comm, mul_div_right_comm axm]
    exact mul_le_mul hr (by nlinarith) (by positivity) (by positivity)
  · have e : (1 - 0.26 : ℝ) ^ (3/2 : ℝ) = 0.74 * √(1 - 0.26) := by
      rw [sqrt_eq_rpow, show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add (by norm_num), rpow_one]; norm_num
    unfold a0 a1
    rw [e]
    unfold axm
    num_bound

/-! ### The table for the functions themselves -/

theorem chord_div {A : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {C : ℝ} (hd : ∀ v, 0 ≤ v → v ≤ 0.26 → DifferentiableAt ℝ (A v) 0)
    (h : ∀ s, 0 ≤ s → s ≤ axm → ChordErr (fun u => w u * (A u s - A u 0)) (s * C)) (h0 : 0 ≤ s) (h1 : s ≤ axm) :
    ChordErr (fun u => w u * dslope (A u) 0 s) C := by
  intro l hl hl1
  have hl0 : 0 ≤ 0.26 * l := by positivity
  have hl2 : 0.26 * l ≤ 0.26 := by nlinarith
  have pos : ∀ s, 0 < s → s ≤ axm → (1 - l) * (w 0 * dslope (A 0) 0 s) + l * (w 0.26 * dslope (A 0.26) 0 s)
      - w (0.26 * l) * dslope (A (0.26 * l)) 0 s ≤ l * (1 - l) * C := fun s h0 h1 => by
    have k := h s h0.le h1 l hl hl1
    simp only at k
    have q : ∀ v, A v s - A v 0 = s * dslope (A v) 0 s := fun v => by
      have := sub_smul_dslope (A v) 0 s
      simpa using this.symm
    rw [q, q, q] at k
    refine le_of_mul_le_mul_left ?_ h0
    linarith
  rcases h0.eq_or_lt with rfl | h0
  · have c : ∀ v, 0 ≤ v → v ≤ 0.26 → ContinuousAt (dslope (A v) 0) 0 := fun v a b =>
      continuousAt_dslope_same.2 (hd v a b)
    have lim : ContinuousAt (fun s => (1 - l) * (w 0 * dslope (A 0) 0 s) + l * (w 0.26 * dslope (A 0.26) 0 s)
        - w (0.26 * l) * dslope (A (0.26 * l)) 0 s) 0 :=
      ((((c 0 le_rfl (by norm_num)).const_mul _).const_mul _).add (((c 0.26 (by norm_num) le_rfl).const_mul _).const_mul _)).sub
        ((c _ hl0 hl2).const_mul _)
    refine le_of_tendsto (lim.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioc_mem_nhdsGT axm_pos] with y hy using pos y hy.1 hy.2
  · exact pos s h0 h1

/-- **The table of Section 14**, for the functions `f₁, …, f₄` themselves, `s = 0` included -/
theorem table_lift : (∀ l, 0 < l → l < 1 →
      chordJ 0.26 (fun u => axA1 u 0 - Astar) l ≤ 0.002 ∧ chordJ 0.26 (fun u => axA2 u 0 - Astar) l ≤ 0.002 ∧
      chordJ 0.26 (fun u => axA3 u 0 - Astar) l ≤ -0.006 ∧ chordJ 0.26 (fun u => u * (axA1 u 0 - Astar)) l ≤ 0.014) ∧
    ∀ s, 0 ≤ s → s ≤ axm → ∀ l, 0 < l → l < 1 →
      chordJ 0.26 (fun u => F1 u s) l ≤ 0.080 ∧ chordJ 0.26 (fun u => F2 u s) l ≤ -0.020 ∧
      chordJ 0.26 (fun u => F3 u s) l ≤ 0.002 ∧ chordJ 0.26 (fun u => F4 u s) l ≤ 0.024 ∧
      chordJ 0.26 (fun u => u * F1 u s) l ≤ 0.072 ∧ chordJ 0.26 (fun u => u * F2 u s) l ≤ -0.050 := by
  have H := liftTable angDeriv
  have sh : ∀ {P : ℝ → ℝ} {C : ℝ}, ChordErr P C → ChordErr (fun u => P u - Astar) C := fun h l a b => by
    have := h l a b; simp only; linarith
  have shu : ∀ {P : ℝ → ℝ} {C : ℝ}, ChordErr (fun u => u * P u) C → ChordErr (fun u => u * (P u - Astar)) C := fun h l a b => by
    have := h l a b; simp only at this ⊢; linarith
  refine ⟨fun l a b => ⟨chordErr_iff.1 (sh H.b1) l a b, chordErr_iff.1 (sh H.b2) l a b, chordErr_iff.1 (sh H.b3) l a b,
    chordErr_iff.1 (shu H.ub1) l a b⟩, fun s h0 h1 l a b => ?_⟩
  have m0 : (0:ℝ) ∈ Set.Icc 0 axm := ⟨le_rfl, axm_pos.le⟩
  have d1 : ∀ v, 0 ≤ v → v ≤ 0.26 → DifferentiableAt ℝ (axA1 v) 0 := fun v a b => (dA (inV a b) m0).1.differentiableAt
  have d2 : ∀ v, 0 ≤ v → v ≤ 0.26 → DifferentiableAt ℝ (axA2 v) 0 := fun v a b => (dA (inV a b) m0).2.1.differentiableAt
  have d3 : ∀ v, 0 ≤ v → v ≤ 0.26 → DifferentiableAt ℝ (axA3 v) 0 := fun v a b => (dA (inV a b) m0).2.2.differentiableAt
  have one : ∀ {A : ℝ → ℝ → ℝ} {C : ℝ}, (∀ v, 0 ≤ v → v ≤ 0.26 → DifferentiableAt ℝ (A v) 0) →
      (∀ s, 0 ≤ s → s ≤ axm → ChordErr (fun u => A u s - A u 0) (s * C)) → ChordErr (fun u => dslope (A u) 0 s) C := fun hd h => by
    have := chord_div (w := fun _ => 1) hd (fun s a b => by simpa using h s a b) h0 h1
    simpa using this
  refine ⟨chordErr_iff.1 (one d1 H.f1) l a b, chordErr_iff.1 (one d2 H.f2) l a b, chordErr_iff.1 (one d3 H.f3) l a b, ?_,
    chordErr_iff.1 (chord_div (w := fun u => u) d1 H.uf1 h0 h1) l a b, chordErr_iff.1 (chord_div (w := fun u => u) d2 H.uf2 h0 h1) l a b⟩
  -- the edge, from the value at `λ = 1`
  refine chordErr_iff.1 ?_ l a b
  refine (chord_mono (fun u _ b => (F4_second h0 b).1) (fun u _ b => (F4_second h0 b).2.1)
    fun u hu v hv huv => (F4_second h0 hu.2).2.2 v huv hv.2).mono ?_
  rw [F4_one s]
  exact (F4_end h0 h1).1.trans (F4_end h0 h1).2

end KeplerHand.Ax.Lft
