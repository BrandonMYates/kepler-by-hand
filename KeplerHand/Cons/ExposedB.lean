module

public import KeplerHand.Contracts.Cons
public import KeplerHand.Numerics.Tactic

/-! Lemma 24.1, scalar part: `ρ₀`, `b`, `κ`, the periodic concave function `ε`, right triangles. -/

@[expose] public section

open Real Set
namespace KeplerHand.Cons.Exposed
noncomputable section

local notation "b" => bfun

/-- `ρ₀ = A/2`, `sin ρ₀ = 1/√3` -/
def rho0 : ℝ := Astar / 2
/-- `1 - cos R` as a function of `cot R` -/
def F (c : ℝ) : ℝ := 1 - c / √(1 + c ^ 2)
/-- `κ = σ/(6ρ₀)` -/
def kap : ℝ := sig / (6 * rho0)
/-- `ε` on `[0, ρ₀]` -/
def eps0 (t : ℝ) : ℝ := b t - kap * t
/-- `ε` continued with period `ρ₀` -/
def eps (t : ℝ) : ℝ := eps0 (rho0 * Int.fract (t / rho0))

theorem cos_rho0 : cos rho0 = √(2 / 3) := by
  have h := Real.cos_sq rho0
  have e : 2 * rho0 = Astar := by unfold rho0; ring
  rw [e, Astar, Real.cos_arccos (by norm_num) (by norm_num)] at h
  have h0 : 0 ≤ cos rho0 := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;>
    · have := Real.arccos_nonneg (1 / 3); have := Real.arccos_le_pi (1 / 3)
      unfold rho0 Astar; linarith [Real.pi_pos]
  rw [← Real.sqrt_sq h0, h]; norm_num

theorem rho0_pos : 0 < rho0 := by
  have : 0 < arccos (1 / 3) := Real.arccos_pos.2 (by norm_num)
  unfold rho0 Astar; linarith

theorem rho0_lt : rho0 < π / 2 := by
  have : arccos (1 / 3) < π / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
  unfold rho0 Astar; linarith [Real.pi_pos]

theorem sin_rho0 : sin rho0 = 1 / √3 := by
  have h := Real.sin_sq_add_cos_sq rho0
  rw [cos_rho0, Real.sq_sqrt (by norm_num)] at h
  have h0 : 0 ≤ sin rho0 := Real.sin_nonneg_of_nonneg_of_le_pi rho0_pos.le
    (by linarith [rho0_lt, Real.pi_pos])
  rw [← Real.sqrt_sq h0, show sin rho0 ^ 2 = 1 / 3 by linarith, Real.sqrt_div (by norm_num),
    Real.sqrt_one]

theorem tan_rho0 : tan rho0 = √(1 / 2) := by
  rw [Real.tan_eq_sin_div_cos, cos_rho0, sin_rho0, ← Real.sqrt_one, ← Real.sqrt_div (by norm_num),
    ← Real.sqrt_div (by norm_num), Real.sqrt_one]
  norm_num

theorem sqrt23 : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)

theorem b_zero : b 0 = 0 := by simp [bfun]

/-- `b(ρ₀) = σ/6` -/
theorem b_rho0 : b rho0 = sig / 6 := by
  have h : √(2 / 3 : ℝ) * √(1 / 2) = 1 / √3 := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_one, ← Real.sqrt_div (by norm_num),
      Real.sqrt_one]; norm_num
  have h' : Real.arctan (1 / √3) = π / 6 := by
    rw [← Real.tan_pi_div_six, Real.arctan_tan] <;> linarith [Real.pi_pos]
  rw [bfun, tan_rho0, h, h', sig, rho0]; ring

theorem b_eq_kap : b rho0 = kap * rho0 := by
  rw [b_rho0, kap]; field_simp [rho0_pos.ne']

/-- `b'(t) = 1 - √(2/3)/(1 - (1/3) sin² t)` -/
theorem hasDerivAt_b {t : ℝ} (h0 : 0 ≤ t) (h : t < π / 2) :
    HasDerivAt b (1 - √(2 / 3) / (1 - 1 / 3 * sin t ^ 2)) t := by
  have hc : cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩).ne'
  have h1 : HasDerivAt bfun _ t :=
    (hasDerivAt_id t).sub (((Real.hasDerivAt_tan hc).const_mul √(2 / 3)).arctan)
  convert h1 using 1
  have e : (1 : ℝ) + (√(2 / 3) * tan t) ^ 2 = (1 - 1 / 3 * sin t ^ 2) / cos t ^ 2 := by
    rw [mul_pow, sqrt23, Real.tan_eq_sin_div_cos]; field_simp
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [e]
  have : (1 - 1 / 3 * sin t ^ 2) ≠ 0 := by nlinarith [Real.sin_sq_le_one t]
  field_simp

theorem mem_dom {t : ℝ} (h : t ∈ Icc 0 rho0) : 0 ≤ t ∧ t < π / 2 := ⟨h.1, h.2.trans_lt rho0_lt⟩

/-- `b` is concave on `[0, ρ₀]` because `b'` decreases -/
theorem b_concave : ConcaveOn ℝ (Icc 0 rho0) b := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
  · exact fun t ht => (hasDerivAt_b (mem_dom ht).1 (mem_dom ht).2).continuousAt.continuousWithinAt
  · intro t ht; rw [interior_Icc] at ht
    exact (hasDerivAt_b ht.1.le (ht.2.trans rho0_lt)).differentiableAt.differentiableWithinAt
  · intro s hs t ht hst
    rw [interior_Icc] at hs ht
    rw [(hasDerivAt_b hs.1.le (hs.2.trans rho0_lt)).deriv,
      (hasDerivAt_b ht.1.le (ht.2.trans rho0_lt)).deriv]
    have h1 : sin s ≤ sin t := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hs.1, Real.pi_pos]) (ht.2.trans rho0_lt).le hst
    have h0 : 0 ≤ sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le
      (by linarith [hs.2, rho0_lt, Real.pi_pos])
    have h2 : sin s ^ 2 ≤ sin t ^ 2 := by gcongr
    have h3 := Real.sin_sq_le_one t
    have : √(2 / 3) / (1 - 1 / 3 * sin s ^ 2) ≤ √(2 / 3) / (1 - 1 / 3 * sin t ^ 2) := by
      apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) <;> linarith
    linarith

theorem F_sqrt2 : F √2 = 1 - cos rho0 := by
  rw [F, cos_rho0, Real.sq_sqrt (by norm_num), ← Real.sqrt_div (by norm_num)]; norm_num

/-- `b'(0) = 1 - cos ρ₀` -/
theorem b_deriv_zero : deriv b 0 = 1 - cos rho0 := by
  rw [(hasDerivAt_b le_rfl (by linarith [Real.pi_pos])).deriv, cos_rho0]; simp

/-- a concave function lies under its tangent at `0`: `b(t) ≤ (1 - cos ρ₀) t` -/
theorem b_le {t : ℝ} (ht : t ∈ Icc 0 rho0) : b t ≤ (1 - cos rho0) * t := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, b_zero]
  have h1 := b_concave.slope_le_of_hasDerivAt (left_mem_Icc.2 rho0_pos.le) ht h
    (hasDerivAt_b le_rfl (by linarith [Real.pi_pos]))
  rw [slope_def_field, b_zero, sub_zero, sub_zero, div_le_iff₀ h] at h1
  simpa [cos_rho0] using h1

/-- `κ ≤ 1 - cos ρ₀` -/
theorem kap_le : kap ≤ 1 - cos rho0 := by
  have := b_le (right_mem_Icc.2 rho0_pos.le)
  rw [b_eq_kap] at this
  exact le_of_mul_le_mul_right this rho0_pos

theorem eps0_concave : ConcaveOn ℝ (Icc 0 rho0) eps0 := by
  have h : ConvexOn ℝ (Icc 0 rho0) fun t => kap * t := by
    refine ⟨convex_Icc _ _, fun x _ y _ a c _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]; ring
  exact b_concave.sub h

theorem eps0_zero : eps0 0 = 0 := by simp [eps0, b_zero]
theorem eps0_rho0 : eps0 rho0 = 0 := by simp [eps0, b_eq_kap]

/-- concavity with `f 0 = 0` gives subadditivity -/
theorem conc_sub {f : ℝ → ℝ} {r s t : ℝ} (hf : ConcaveOn ℝ (Icc 0 r) f) (h0 : f 0 = 0)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t ≤ r) : f (s + t) ≤ f s + f t := by
  rcases (add_nonneg hs ht).eq_or_lt with h1 | h1
  · have : s = 0 := by linarith
    have : t = 0 := by linarith
    subst_vars; simp [h0]
  have hm : s + t ∈ Icc 0 r := ⟨h1.le, h⟩
  have h00 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, h1.le.trans h⟩
  have key : ∀ x, 0 ≤ x → x ≤ s + t → x / (s + t) * f (s + t) ≤ f x := by
    intro x hx hx'
    have := hf.2 hm h00 (div_nonneg hx h1.le) (sub_nonneg.2 ((div_le_one h1).2 hx')) (by ring)
    simpa [h0, div_mul_cancel₀ _ h1.ne'] using this
  have a := key s hs (by linarith)
  have c := key t ht (by linarith)
  have : s / (s + t) * f (s + t) + t / (s + t) * f (s + t) = f (s + t) := by
    field_simp
  linarith

theorem eps0_nonneg {t : ℝ} (ht : t ∈ Icc 0 rho0) : 0 ≤ eps0 t := by
  have := conc_sub (f := eps0) eps0_concave eps0_zero ht.1 (sub_nonneg.2 ht.2) (by simp)
  have h := eps0_concave.2 (left_mem_Icc.2 rho0_pos.le) (right_mem_Icc.2 rho0_pos.le)
    (sub_nonneg.2 ((div_le_one rho0_pos).2 ht.2)) (div_nonneg ht.1 rho0_pos.le) (by ring)
  simpa [eps0_zero, eps0_rho0, div_mul_cancel₀ _ rho0_pos.ne'] using h

theorem eps_nonneg (t : ℝ) : 0 ≤ eps t := by
  refine eps0_nonneg ⟨mul_nonneg rho0_pos.le (Int.fract_nonneg _), ?_⟩
  nlinarith [Int.fract_lt_one (t / rho0), rho0_pos]

theorem eps_zero : eps 0 = 0 := by simp [eps, eps0_zero]

theorem eps_periodic : Function.Periodic eps rho0 := by
  intro t
  rw [eps, eps, add_div, div_self rho0_pos.ne', Int.fract_add_one]

theorem eps_eq (k : ℤ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < rho0) : eps (k * rho0 + s) = eps0 s := by
  have : Int.fract ((k * rho0 + s) / rho0) = s / rho0 := by
    rw [add_div, mul_div_cancel_right₀ _ rho0_pos.ne', Int.fract_intCast_add, Int.fract_eq_self]
    exact ⟨div_nonneg h0 rho0_pos.le, (div_lt_one rho0_pos).2 h1⟩
  rw [eps, this, mul_div_cancel₀ _ rho0_pos.ne']

theorem decomp (t : ℝ) : ∃ (k : ℤ) (s : ℝ), 0 ≤ s ∧ s < rho0 ∧ t = k * rho0 + s := by
  refine ⟨⌊t / rho0⌋, rho0 * Int.fract (t / rho0), mul_nonneg rho0_pos.le (Int.fract_nonneg _), ?_, ?_⟩
  · nlinarith [Int.fract_lt_one (t / rho0), rho0_pos]
  · have := Int.floor_add_fract (t / rho0)
    have h2 : t = rho0 * (t / rho0) := by field_simp [rho0_pos.ne']
    conv_lhs => rw [h2, ← this]
    ring

/-- `ε(s+t) ≤ ε(s) + ε(t)` -/
theorem eps_add (s t : ℝ) : eps (s + t) ≤ eps s + eps t := by
  obtain ⟨k, x, hx0, hx1, rfl⟩ := decomp s
  obtain ⟨l, y, hy0, hy1, rfl⟩ := decomp t
  rw [eps_eq k hx0 hx1, eps_eq l hy0 hy1]
  rcases lt_or_ge (x + y) rho0 with h | h
  · rw [show (k * rho0 + x + (l * rho0 + y) : ℝ) = ((k + l : ℤ) : ℝ) * rho0 + (x + y) by
      push_cast; ring, eps_eq _ (add_nonneg hx0 hy0) h]
    exact conc_sub eps0_concave eps0_zero hx0 hy0 h.le
  · rw [show (k * rho0 + x + (l * rho0 + y) : ℝ) = ((k + l + 1 : ℤ) : ℝ) * rho0 + (x + y - rho0) by
      push_cast; ring, eps_eq _ (by linarith) (by linarith)]
    have hc : ConcaveOn ℝ (Icc 0 rho0) fun x => eps0 (rho0 - x) := by
      refine ⟨convex_Icc _ _, fun p hp q hq a c ha hc hac => ?_⟩
      have := eps0_concave.2 (x := rho0 - p) (y := rho0 - q) ⟨by linarith [hp.2], by linarith [hp.1]⟩
        ⟨by linarith [hq.2], by linarith [hq.1]⟩ ha hc hac
      convert this using 2
      simp only [smul_eq_mul]
      linear_combination (-rho0) * hac
    have := conc_sub hc (by simp [eps0_rho0]) (s := rho0 - x) (t := rho0 - y) (by linarith)
      (by linarith) (by linarith)
    simp only [sub_sub_cancel] at this
    convert this using 2; ring

theorem eps_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) : eps (∑ i ∈ S, f i) ≤ ∑ i ∈ S, eps (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [eps_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; linarith [eps_add (f a) (∑ i ∈ S, f i)]

/-- `κ t + ε(t) = b(t)` for `t < ρ₀` -/
theorem kap_eps_small {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ rho0) : kap * t + eps t = b t := by
  rcases h1.eq_or_lt with rfl | h1
  · have := eps_periodic 0; rw [zero_add, eps_zero] at this; rw [this, b_eq_kap, add_zero]
  · have := eps_eq 0 h0 h1
    simp only [Int.cast_zero, zero_mul, zero_add] at this
    rw [this, eps0]; ring

/-- a sector with `R ≥ ρ₀` throughout: `κ t + ε(t) ≤ (1 - cos ρ₀) t` -/
theorem kap_eps_le {t : ℝ} (h : 0 ≤ t) : kap * t + eps t ≤ (1 - cos rho0) * t := by
  obtain ⟨k, s, h0, h1, rfl⟩ := decomp t
  have hk : 0 ≤ k := by
    by_contra hk
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith [rho0_pos]
  have hk' : (0 : ℝ) ≤ k * rho0 := mul_nonneg (by exact_mod_cast hk) rho0_pos.le
  rw [eps_eq k h0 h1, eps0]
  have := b_le ⟨h0, h1.le⟩
  nlinarith [kap_le, mul_le_mul_of_nonneg_right kap_le hk']

/-- a long right triangle: `κ t + ε(t) ≤ b(ρ₀) + (1 - cos ρ₀)(t - ρ₀)` for `t ≥ ρ₀` -/
theorem kap_eps_le' {t : ℝ} (h : rho0 ≤ t) :
    kap * t + eps t ≤ b rho0 + (1 - cos rho0) * (t - rho0) := by
  have := kap_eps_le (sub_nonneg.2 h)
  have e := eps_periodic (t - rho0)
  rw [sub_add_cancel] at e
  rw [e, b_eq_kap]; linarith

theorem Ggap_pos : 0 < 2 * π - 5 * Astar := by unfold Astar; num_bound
theorem Ggap_lt : 2 * π - 5 * Astar < rho0 := by unfold rho0 Astar; num_bound

/-- the angles add to `2π = 10ρ₀ + (2π - 5A)`: the bound of (eq:cellarea) -/
theorem kap_eps_two_pi : kap * (2 * π) + eps (2 * π) = 5 / 3 * sig + b (2 * π - 5 * Astar) := by
  have h := eps_eq 10 Ggap_pos.le Ggap_lt
  have e : ((10 : ℤ) : ℝ) * rho0 + (2 * π - 5 * Astar) = 2 * π := by unfold rho0; push_cast; ring
  rw [e] at h
  have h2 := b_rho0; rw [b_eq_kap] at h2
  rw [h, eps0]
  have : 2 * π = 10 * rho0 + (2 * π - 5 * Astar) := by unfold rho0; ring
  linear_combination kap * this + 10 * h2

end
end KeplerHand.Cons.Exposed
