module

public import KeplerHand.VolLong.Sweep

/-! Chapter 23, section 7, "Convexity": on the box, `1/W`, `Ω/W`, `D_e`, `θ_e/W` are convex in the squared
lengths, and `w² D_e` is convex in `(w, s)`.

* `W²` is the product of the squared heights `s₀`, `R` (distance of `k` from the line of the edge) and `V`
  (distance of `l` from the plane). Each is a minimum of affine functions, so `log W²` is concave. This is the
  statement that `log det` of the Gram matrix is concave.
* `C_{r,t}` is affine in `s`, so its minimum `rho` over `r` is concave. -/

@[expose] public section

open Real intervalIntegral Set
namespace KeplerHand.Vol.Long

abbrev E6 := Fin 6 → ℝ

/-! ### Integrals of convex functions -/

theorem convexOn_integral {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} (hS : Convex ℝ S)
    {f : ℝ → E → ℝ} (hf : ∀ t ∈ Icc (0:ℝ) 1, ConvexOn ℝ S (f t))
    (hi : ∀ s ∈ S, ContinuousOn (fun t => f t s) (Icc 0 1)) :
    ConvexOn ℝ S (fun s => ∫ t in (0:ℝ)..1, f t s) := by
  have ii : ∀ s ∈ S, IntervalIntegrable (fun t => f t s) MeasureTheory.volume 0 1 := fun s hs =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hi s hs)
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((ii x hx).const_mul a) ((ii y hy).const_mul b)]
  refine integral_mono_on zero_le_one (ii _ (hS hx hy ha hb hab))
    (((ii x hx).const_mul a).add ((ii y hy).const_mul b)) (fun t ht => ?_)
  exact (hf t ht).2 hx hy ha hb hab

/-- `exp(-½ log ·)` and its relatives: `x^{-p}` of a positive concave function is convex, in the form
of a weighted product. -/
theorem convexOn_exp_neg_log {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {g : E → ℝ} (hg : ConcaveOn ℝ S g) : ConvexOn ℝ S (fun s => exp (-g s)) :=
  ⟨hg.1, fun x hx y hy a b ha hb hab => by
    have h1 := hg.2 hx hy ha hb hab
    have h2 := convexOn_exp.2 (mem_univ (-g x)) (mem_univ (-g y)) ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    refine le_trans (exp_le_exp.2 ?_) h2
    linarith⟩

theorem concaveOn_log {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {g : E → ℝ}
    (hg : ConcaveOn ℝ S g) (hp : ∀ s ∈ S, 0 < g s) : ConcaveOn ℝ S (fun s => log (g s)) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hg.2 hx hy ha hb hab
  have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (hp x hx) (hp y hy) ha hb hab
  refine h2.trans (log_le_log ?_ h1)
  exact (convex_Ioi (0:ℝ)) (hp x hx) (hp y hy) ha hb hab

/-- A function that is at each point the least value of affine functions is concave. -/
theorem concaveOn_of_min {ι : Type*} {S : Set E6} (hS : Convex ℝ S) {g : E6 → ℝ} (C : ι → E6 →ₗ[ℝ] ℝ)
    (hle : ∀ s ∈ S, ∀ i, g s ≤ C i s) (hex : ∀ s ∈ S, ∃ i, g s = C i s) : ConcaveOn ℝ S g := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨i, hi⟩ := hex _ (hS hx hy ha hb hab)
  rw [hi, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  have := hle x hx i
  have := hle y hy i
  gcongr

/-! ### In the coordinates of one edge -/

theorem convex_Box : Convex ℝ Box := by
  intro x hx y hy a b ha hb hab i
  have h1 := hx i
  have h2 := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

theorem Box.boxV {v : E6} (h : v ∈ Box) : BoxV (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) :=
  ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

/-- the linear form `∑ cᵢ sᵢ` -/
noncomputable def lin (c : E6) : E6 →ₗ[ℝ] ℝ := ∑ i, c i • LinearMap.proj i
theorem lin_apply (c v : E6) : lin c v = c 0 * v 0 + c 1 * v 1 + c 2 * v 2 + c 3 * v 3 + c 4 * v 4
    + c 5 * v 5 := by
  simp [lin, Fin.sum_univ_six]

theorem rho_concave (t : ℝ) :
    ConcaveOn ℝ Box (fun v => rho t (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  have e : ∀ r (v : E6), lin ![-(r * (1 - r)), (1 - t) * (1 - r), (1 - t) * r, t * (1 - r), t * r,
      -(t * (1 - t))] v = Cq r t (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
    intro r v; rw [lin_apply]; unfold Cq; simp; ring
  refine concaveOn_of_min convex_Box (fun r : ℝ => lin ![-(r * (1 - r)), (1 - t) * (1 - r),
    (1 - t) * r, t * (1 - r), t * r, -(t * (1 - t))]) ?_ ?_
  · intro v hv r
    rw [e]; exact rho_le_Cq (by linarith [(hv 0).1]) ..
  · intro v hv
    refine ⟨r₀ t (v 0) (v 1) (v 2) (v 3) (v 4), ?_⟩
    rw [e, Cq_eq (by linarith [(hv 0).1])]; ring

/-- squared distance of `l` from the plane `O O' k` -/
noncomputable def hV (X P Q A B Z : ℝ) : ℝ := fR X A B - fH X P Q A B Z ^ 2 / fR X P Q

theorem hV_pos {X P Q A B Z : ℝ} (h : BoxV X P Q A B Z) : 0 < hV X P Q A B Z := by
  have hR := fR_pos h
  have hM := fM_pos h
  have : hV X P Q A B Z = fM X P Q A B Z / fR X P Q := by unfold hV fM; field_simp
  rw [this]; positivity

theorem hV_concave :
    ConcaveOn ℝ Box (fun v => hV (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  -- `|l - (O + r (O'-O) + m (k-O))|²`
  let c : ℝ × ℝ → E6 := fun q => ![-(q.1 * (1 - q.1 - q.2)), -(q.2 * (1 - q.1 - q.2)), -(q.1 * q.2),
    1 - q.1 - q.2, q.1, q.2]
  have e : ∀ (q : ℝ × ℝ) (v : E6), v 0 ≠ 0 → fR (v 0) (v 1) (v 2) ≠ 0 →
      lin (c q) v = hV (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
        + fR (v 0) (v 1) (v 2) * (q.2 - fH (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) / fR (v 0) (v 1) (v 2)) ^ 2
        + v 0 * (q.1 - ((v 0 + v 3 - v 4) - q.2 * (v 0 + v 1 - v 2)) / (2 * v 0)) ^ 2 := by
    intro q v h0 h1
    rw [lin_apply]
    have e1 : hV (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
        + fR (v 0) (v 1) (v 2) * (q.2 - fH (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) / fR (v 0) (v 1) (v 2)) ^ 2
        = fR (v 0) (v 3) (v 4) - 2 * q.2 * fH (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
          + q.2 ^ 2 * fR (v 0) (v 1) (v 2) := by
      unfold hV; field_simp; ring
    rw [e1]; simp only [c, fR, fH]; simp; field_simp; ring
  refine concaveOn_of_min convex_Box (fun q => lin (c q)) ?_ ?_
  · intro v hv q
    have hR := fR_pos (Box.boxV hv)
    have h0 : 0 < v 0 := by linarith [(hv 0).1]
    rw [e q v h0.ne' hR.ne']
    have h1 := mul_nonneg hR.le (sq_nonneg
      (q.2 - fH (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) / fR (v 0) (v 1) (v 2)))
    have h2 := mul_nonneg h0.le (sq_nonneg
      (q.1 - ((v 0 + v 3 - v 4) - q.2 * (v 0 + v 1 - v 2)) / (2 * v 0)))
    linarith
  · intro v hv
    have hR := fR_pos (Box.boxV hv)
    have h0 : 0 < v 0 := by linarith [(hv 0).1]
    set m := fH (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) / fR (v 0) (v 1) (v 2) with hm
    refine ⟨(((v 0 + v 3 - v 4) - m * (v 0 + v 1 - v 2)) / (2 * v 0), m), ?_⟩
    rw [e _ v h0.ne' hR.ne', ← hm]; ring

theorem fR_concave : ConcaveOn ℝ Box (fun v => fR (v 0) (v 1) (v 2)) := by
  have := rho_concave 0
  have e : (fun v : E6 => rho 0 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) = fun v => fR (v 0) (v 1) (v 2) := by
    funext v; unfold rho; ring
  rwa [e] at this

theorem coord_concave (i : Fin 6) : ConcaveOn ℝ Box (fun v => v i) :=
  ⟨convex_Box, fun x _ y _ a b _ _ _ => by simp⟩

/-- `log W²` is concave. -/
theorem logW2_concave :
    ConcaveOn ℝ Box (fun v => log (W2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))) := by
  have h1 := concaveOn_log (coord_concave 0) (fun v hv => by linarith [(hv 0).1])
  have h2 := concaveOn_log fR_concave (fun v hv => fR_pos (Box.boxV hv))
  have h3 := concaveOn_log hV_concave (fun v hv => hV_pos (Box.boxV hv))
  refine ((h1.add h2).add h3).congr (fun v hv => ?_)
  have b := Box.boxV hv
  have p1 : 0 < v 0 := by linarith [(hv 0).1]
  have p2 := fR_pos b
  have p3 := hV_pos b
  simp only [Pi.add_apply]
  rw [← log_mul p1.ne' p2.ne', ← log_mul (mul_pos p1 p2).ne' p3.ne', W2_eq p1.ne']
  congr 1; unfold hV fM; field_simp

theorem exp_neg_half_log {x : ℝ} (hx : 0 < x) : exp (-(1 / 2 * log x)) = 1 / √x := by
  rw [exp_neg, sqrt_eq_rpow, rpow_def_of_pos hx, mul_comm, one_div (exp _)]

theorem invW_convex : ConvexOn ℝ Box (fun v => 1 / Ws v) := by
  have h := convexOn_exp_neg_log (logW2_concave.smul (show (0:ℝ) ≤ 1 / 2 by norm_num))
  refine h.congr (fun v hv => ?_)
  simp only [smul_eq_mul]
  exact exp_neg_half_log (W2_pos (Box.boxV hv))

/-! ### `w² D_e` and `θ_e / W` -/

/-- `w² D_e(s)` is convex in `(w, s)`. -/
theorem sqD_convex : ConvexOn ℝ (univ ×ˢ Box)
    (fun q : ℝ × E6 => q.1 ^ 2 * fD (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5)) := by
  have hS : Convex ℝ ((univ : Set ℝ) ×ˢ Box) := convex_univ.prod convex_Box
  have h := convexOn_integral hS
    (f := fun t q => q.1 ^ 2 * (1 / rho t (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5))) ?_ ?_
  · refine h.congr (fun q hq => ?_)
    simp only
    rw [intervalIntegral.integral_const_mul, fD_eq_integral (Box.boxV hq.2)]
  · intro t _
    refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
    have c := (rho_concave t).2 hx.2 hy.2 ha hb hab
    have p1 := rho_pos (Box.boxV hx.2) t
    have p2 := rho_pos (Box.boxV hy.2) t
    have p3 := rho_pos (Box.boxV (hS hx hy ha hb hab).2) t
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at c p3 ⊢
    generalize rho t (x.2 0) (x.2 1) (x.2 2) (x.2 3) (x.2 4) (x.2 5) = r1 at *
    generalize rho t (y.2 0) (y.2 1) (y.2 2) (y.2 3) (y.2 4) (y.2 5) = r2 at *
    generalize rho t ((a • x.2 + b • y.2) 0) ((a • x.2 + b • y.2) 1) ((a • x.2 + b • y.2) 2)
      ((a • x.2 + b • y.2) 3) ((a • x.2 + b • y.2) 4) ((a • x.2 + b • y.2) 5) = r3 at *
    -- tangent of `w²/r` at the mean point
    set w := a * x.1 + b * y.1 with hw
    have k : ∀ {u r : ℝ}, 0 < r → 2 * (w / r3) * u - (w / r3) ^ 2 * r ≤ u ^ 2 * (1 / r) := by
      intro u r hr
      have : u ^ 2 * (1 / r) - (2 * (w / r3) * u - (w / r3) ^ 2 * r) = r * (u / r - w / r3) ^ 2 := by
        field_simp; ring
      nlinarith [mul_nonneg hr.le (sq_nonneg (u / r - w / r3))]
    have k1 := mul_le_mul_of_nonneg_left (k (u := x.1) p1) ha
    have k2 := mul_le_mul_of_nonneg_left (k (u := y.1) p2) hb
    have k3 := mul_le_mul_of_nonneg_left c (sq_nonneg (w / r3))
    have e : w ^ 2 * (1 / r3) = 2 * (w / r3) * w - (w / r3) ^ 2 * r3 := by field_simp; ring
    rw [e]
    have e' : 2 * (w / r3) * w = a * (2 * (w / r3) * x.1) + b * (2 * (w / r3) * y.1) := by
      nth_rewrite 2 [hw]; ring
    rw [e']; linarith
  · intro q hq
    exact (continuousOn_const.mul (continuousOn_const.div (continuous_rho ..).continuousOn
      (fun t _ => (rho_pos (Box.boxV hq.2) t).ne')))

/-- `θ_e / W = D_e / √s_e` is convex. -/
theorem thW_convex : ConvexOn ℝ Box
    (fun v => fD (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) / √(v 0)) := by
  have h := convexOn_integral convex_Box
    (f := fun t v => 1 / rho t (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) * (1 / √(v 0))) ?_ ?_
  · refine h.congr (fun v hv => ?_)
    simp only
    rw [intervalIntegral.integral_mul_const, fD_eq_integral (Box.boxV hv), mul_one_div]
  · intro t _
    have h1 := concaveOn_log (coord_concave 0) (fun v hv => by linarith [(hv 0).1])
    have h2 := concaveOn_log (rho_concave t) (fun v hv => rho_pos (Box.boxV hv) t)
    refine (convexOn_exp_neg_log
      (h2.add (h1.smul (show (0:ℝ) ≤ 1 / 2 by norm_num)))).congr (fun v hv => ?_)
    have p1 : 0 < v 0 := by linarith [(hv 0).1]
    simp only [Pi.add_apply, smul_eq_mul]
    rw [neg_add, exp_add, exp_neg_half_log p1, exp_neg, exp_log (rho_pos (Box.boxV hv) t), one_div, one_div]
  · intro v hv
    exact ((continuousOn_const.div (continuous_rho ..).continuousOn
      (fun t _ => (rho_pos (Box.boxV hv) t).ne'))).mul continuousOn_const

/-! ### The solid angle -/

/-- `x ↦ x^{-3/2}` is convex. -/
theorem inv_mul_sqrt_convex : ConvexOn ℝ (Ioi 0) (fun x : ℝ => 1 / (x * √x)) := by
  have h := convexOn_exp_neg_log
    (strictConcaveOn_log_Ioi.concaveOn.smul (show (0:ℝ) ≤ 3 / 2 by norm_num))
  refine h.congr (fun x hx => ?_)
  have hx' : 0 < x := hx
  simp only [smul_eq_mul]
  rw [show -(3 / 2 * log x) = -log x + -(1 / 2 * log x) by ring, exp_add, exp_neg_half_log hx',
    exp_neg, exp_log hx']
  field_simp

theorem J_convex : ConvexOn ℝ Box
    (fun v => ∫ w in (0:ℝ)..1, Jq w (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  refine convexOn_integral convex_Box
    (f := fun w v => Jq w (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) ?_ ?_
  · intro w _
    unfold Jq
    refine convexOn_integral convex_Box (f := fun u v => u / (Nq u w (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      * √(Nq u w (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)))) ?_ ?_
    · intro u hu
      refine ⟨convex_Box, fun x hx y hy a b ha hb hab => ?_⟩
      have e : Nq u w ((a • x + b • y) 0) ((a • x + b • y) 1) ((a • x + b • y) 2) ((a • x + b • y) 3)
          ((a • x + b • y) 4) ((a • x + b • y) 5) = a • Nq u w (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
            + b • Nq u w (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; unfold Nq; ring
      have n1 : Nq u w (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∈ Ioi (0:ℝ) := Nq_pos (Box.boxV hx) u w
      have n2 : Nq u w (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) ∈ Ioi (0:ℝ) := Nq_pos (Box.boxV hy) u w
      have h := inv_mul_sqrt_convex.2 n1 n2 ha hb hab
      have h' := mul_le_mul_of_nonneg_left h hu.1
      simp only [e]
      simp only [smul_eq_mul] at h' ⊢
      refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_)) <;> ring
    · intro v hv
      have hc : Continuous (fun u => Nq u w (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
        unfold Nq; fun_prop
      exact continuousOn_id.div (hc.mul hc.sqrt).continuousOn (fun u _ =>
        (mul_pos (Nq_pos (Box.boxV hv) u w) (Real.sqrt_pos.2 (Nq_pos (Box.boxV hv) u w))).ne')
  · intro v hv
    have b := Box.boxV hv
    have hX : 0 < v 0 := by linarith [(hv 0).1]
    have hcq : Continuous (fun w => qq w (v 1) (v 3) (v 5)) := by unfold qq; fun_prop
    have hcT : Continuous (fun w => Tq w (v 0) (v 1) (v 2) (v 3) (v 4)) := by unfold Tq; fun_prop
    simp only [Jq_eq b]
    exact (((continuous_const.mul hcq.sqrt).sub hcT).continuousOn.div
      ((continuous_const.mul (continuous_rho ..)).mul hcq.sqrt).continuousOn
      (fun w _ => (mul_pos (mul_pos hX (rho_pos b w)) (Real.sqrt_pos.2 (qq_pos b w))).ne'))

/-! ### Back to the six edges -/

theorem rot_mem (i : Fin 6) {s : E6} (h : s ∈ Box) : rot i s ∈ Box := by
  intro j; fin_cases i <;> fin_cases j <;> simp [rot] <;> first
    | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5
theorem rot_add (i : Fin 6) (a b : ℝ) (x y : E6) :
    rot i (a • x + b • y) = a • rot i x + b • rot i y := by
  funext j; fin_cases i <;> fin_cases j <;> simp [rot]
theorem rot_zero (i : Fin 6) (s : E6) : rot i s 0 = s i := by fin_cases i <;> rfl

theorem fR_symm {X : ℝ} (hX : X ≠ 0) (P Q : ℝ) : fR X Q P = fR X P Q := by
  unfold fR; field_simp; ring
theorem ang6_s1 {X : ℝ} (hX : X ≠ 0) (P Q A B Z : ℝ) : ang6 X Q P B A Z = ang6 X P Q A B Z := by
  have : fH X Q P B A Z = fH X P Q A B Z := by unfold fH; field_simp; ring
  unfold ang6; rw [fR_symm hX P Q, fR_symm hX A B, this]
theorem ang6_s2 (X P Q A B Z : ℝ) : ang6 X A B P Q Z = ang6 X P Q A B Z := by
  have : fH X A B P Q Z = fH X P Q A B Z := by unfold fH; ring
  unfold ang6; rw [this, mul_comm (fR X A B)]

/-- lists of lengths as seen from the corners `A, B, C, D`: three edges at the corner are `0, 1, 3` -/
def cor (i : Fin 4) (s : E6) : E6 :=
  match i with
  | 0 => ![s 0, s 1, s 2, s 3, s 4, s 5]
  | 1 => ![s 1, s 2, s 0, s 5, s 3, s 4]
  | 2 => ![s 0, s 2, s 1, s 4, s 3, s 5]
  | 3 => ![s 3, s 4, s 0, s 5, s 1, s 2]
theorem cor_mem (i : Fin 4) {s : E6} (h : s ∈ Box) : cor i s ∈ Box := by
  intro j; fin_cases i <;> fin_cases j <;> simp [cor] <;> first
    | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5
theorem cor_add (i : Fin 4) (a b : ℝ) (x y : E6) :
    cor i (a • x + b • y) = a • cor i x + b • cor i y := by
  funext j; fin_cases i <;> fin_cases j <;> simp [cor]

theorem Ws_pos {s : E6} (h : s ∈ Box) : 0 < Ws s := Real.sqrt_pos.2 (W2_pos (Box.boxV h))

/-- half the sum of the four solid angles over `W` -/
theorem solid_eq {s : E6} (h : s ∈ Box) : solid s = 1 / 2 * ∑ i : Fin 4,
    ∫ w in (0:ℝ)..1, Jq w (cor i s 0) (cor i s 1) (cor i s 2) (cor i s 3) (cor i s 4) (cor i s 5) := by
  have sc : ∀ v : E6, v ∈ Box →
      (∫ w in (0:ℝ)..1, Jq w (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
        = (ang6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) + ang6 (v 1) (v 0) (v 2) (v 3) (v 5) (v 4)
          + ang6 (v 3) (v 0) (v 4) (v 1) (v 5) (v 2) - π) / Ws v := by
    intro v hv
    have b := Box.boxV hv
    exact (solid_corner b ⟨b.hP, b.hX, b.hQ, b.hA, b.hZ, b.hB⟩
      ⟨b.hA, b.hX, b.hB, b.hP, b.hZ, b.hQ⟩).symm
  have nz : ∀ i, s i ≠ 0 := fun i => by linarith [(h i).1]
  have hW : ∀ i : Fin 4, Ws (cor i s) = Ws s := by
    intro i; unfold Ws; congr 1; fin_cases i <;> simp [cor] <;> unfold W2 <;> ring
  rw [Finset.sum_congr rfl (fun i _ => sc _ (cor_mem i h))]
  simp only [hW]
  rw [← Finset.sum_div]
  unfold solid
  rw [← mul_div_assoc]
  congr 1
  simp only [Fin.sum_univ_six, Fin.sum_univ_four, th, rot, cor, Matrix.cons_val]
  rw [ang6_s1 (nz 1) (s 0) (s 2) (s 3) (s 5) (s 4),
    ang6_s1 (nz 0) (s 1) (s 2) (s 3) (s 4) (s 5),
    ang6_s1 (nz 3) (s 0) (s 4) (s 1) (s 5) (s 2),
    ang6_s1 (nz 2) (s 0) (s 1) (s 4) (s 5) (s 3),
    ang6_s1 (nz 4) (s 0) (s 3) (s 2) (s 5) (s 1),
    ang6_s1 (nz 5) (s 1) (s 3) (s 2) (s 4) (s 0)]
  ring

theorem solid_convex : ConvexOn ℝ Box solid := by
  have h : ∀ i : Fin 4, ConvexOn ℝ Box (fun s => ∫ w in (0:ℝ)..1,
      Jq w (cor i s 0) (cor i s 1) (cor i s 2) (cor i s 3) (cor i s 4) (cor i s 5)) := by
    intro i
    refine ⟨convex_Box, fun x hx y hy a b ha hb hab => ?_⟩
    have := J_convex.2 (cor_mem i hx) (cor_mem i hy) ha hb hab
    rw [← cor_add] at this
    exact this
  have h2 := (((h 0).add (h 1)).add ((h 2).add (h 3))).smul (show (0:ℝ) ≤ 1 / 2 by norm_num)
  refine h2.congr (fun s hs => ?_)
  rw [solid_eq hs, Fin.sum_univ_four]
  simp only [Pi.add_apply, smul_eq_mul]; ring

end KeplerHand.Vol.Long
