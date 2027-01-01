module

public import KeplerHand.VolLong.Convex

/-! Chapter 23, section 7, "Lower bounds": tangent planes at the base point and Jensen's inequality.

* `fD_line`: the directional derivative of `D_e` used for the corners ("take one directional derivative along `s-β`").
* `shortBd_le`: the tangent plane of `w² D_e` at `(w₀, β)` for a short edge.
* `tanTh_le`: the tangent plane of `θ/W` at `β`.
* `long_le`: for a long edge the midpoint of `e` in (sweep), and Jensen. -/

@[expose] public section

open Real intervalIntegral Set
namespace KeplerHand.Vol.Long

theorem dfD_deriv {R T H : ℝ → ℝ} {R' T' H' t : ℝ} (hR : HasDerivAt R R' t) (hT : HasDerivAt T T' t)
    (hH : HasDerivAt H H' t) (r0 : 0 < R t) (t0 : 0 < T t) (m0 : 0 < R t * T t - H t ^ 2) :
    HasDerivAt (fun τ => arccos (H τ / √(R τ * T τ)) / √(R τ * T τ - H τ ^ 2))
      (dfD (R t) (T t) (H t) (arccos (H t / √(R t * T t))) R' T' H') t := by
  have p0 : 0 < R t * T t := mul_pos r0 t0
  have sp := Real.sqrt_pos.2 p0
  have sm := Real.sqrt_pos.2 m0
  have e : 1 - (H t / √(R t * T t)) ^ 2 = (R t * T t - H t ^ 2) / (R t * T t) := by
    rw [div_pow, sq_sqrt p0.le]; field_simp
  have hu : 0 < 1 - (H t / √(R t * T t)) ^ 2 := by rw [e]; positivity
  have h1 : HasDerivAt (fun τ => √(R τ * T τ)) _ t := (hR.mul hT).sqrt p0.ne'
  have h2 : HasDerivAt (fun τ => √(R τ * T τ - H τ ^ 2)) _ t :=
    ((hR.mul hT).sub (hH.pow 2)).sqrt m0.ne'
  have h3 : HasDerivAt (fun τ => H τ / √(R τ * T τ)) _ t := hH.div h1 sp.ne'
  have h4 : HasDerivAt (fun τ => arccos (H τ / √(R τ * T τ))) _ t :=
    (Real.hasDerivAt_arccos (by nlinarith) (by nlinarith)).comp t h3
  refine (h4.div h2 sm.ne').congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  rw [e, sqrt_div m0.le]
  have q1 := sq_sqrt p0.le
  have q2 := sq_sqrt m0.le
  unfold dfD
  generalize arccos (H t / √(R t * T t)) = θ at *
  generalize √(R t * T t - H t ^ 2) = m at *
  have q3 : R t * T t - H t ^ 2 = m ^ 2 := q2.symm
  rw [q3]
  generalize √(R t * T t) = n at *
  have e5 : R' / R t + T' / T t = (R' * T t + R t * T') / n ^ 2 := by rw [q1]; field_simp
  rw [e5]
  have e6 : (2 - 1 : ℕ) = 1 := rfl
  simp only [e6, pow_one, Nat.cast_ofNat]
  field_simp

/-- `D_e` along a line. -/
theorem fD_line {v : E6} (hv : v ∈ Box) (d : E6) :
    HasDerivAt (fun τ : ℝ => fD ((v + τ • d) 0) ((v + τ • d) 1) ((v + τ • d) 2) ((v + τ • d) 3)
      ((v + τ • d) 4) ((v + τ • d) 5))
      (dfD (fR (v 0) (v 1) (v 2)) (fR (v 0) (v 3) (v 4)) (fH (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
        (ang6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
        (dfR (v 0) (v 1) (v 2) (d 0) (d 1) (d 2)) (dfR (v 0) (v 3) (v 4) (d 0) (d 3) (d 4))
        (dfH (v 0) (v 1) (v 2) (v 3) (v 4) (d 0) (d 1) (d 2) (d 3) (d 4) (d 5))) 0 := by
  have b := Box.boxV hv
  have hX : 0 < v 0 := by linarith [(hv 0).1]
  have hc : ∀ i, HasDerivAt (fun τ : ℝ => (v + τ • d) i) (d i) 0 := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (d i)).const_add (v i)
  have z : ∀ i, (v + (0:ℝ) • d) i = v i := by intro i; simp
  have hfR : ∀ {x p q : ℝ → ℝ} {x' p' q' : ℝ}, HasDerivAt x x' 0 → HasDerivAt p p' 0 →
      HasDerivAt q q' 0 → x 0 ≠ 0 →
      HasDerivAt (fun τ => fR (x τ) (p τ) (q τ)) (dfR (x 0) (p 0) (q 0) x' p' q') 0 := by
    intro x p q x' p' q' h1 h2 h3 h0
    refine (h2.sub ((((h1.add h2).sub h3).pow 2).div (h1.const_mul 4) (by simpa using h0))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    unfold dfR; field_simp; norm_num; ring
  have r1 := hfR (hc 0) (hc 1) (hc 2) (by rw [z]; exact hX.ne')
  have r2 := hfR (hc 0) (hc 3) (hc 4) (by rw [z]; exact hX.ne')
  have r3 : HasDerivAt (fun τ : ℝ => fH ((v + τ • d) 0) ((v + τ • d) 1) ((v + τ • d) 2)
      ((v + τ • d) 3) ((v + τ • d) 4) ((v + τ • d) 5))
      (dfH (v 0) (v 1) (v 2) (v 3) (v 4) (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)) 0 := by
    refine ((((hc 1).add (hc 3)).sub (hc 5)).div_const 2 |>.sub
      ((((((hc 0).add (hc 1)).sub (hc 2)).mul (((hc 0).add (hc 3)).sub (hc 4)))).div
        ((hc 0).const_mul 4) (by rw [z]; simpa using hX.ne'))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, add_zero, smul_eq_mul,
      zero_mul]
    unfold dfH; field_simp; ring
  simp only [z] at r1 r2
  have h := dfD_deriv r1 r2 r3 (by simp only [z]; exact fR_pos b) (by simp only [z]; exact fR_pos' b)
    (by simp only [z]; exact fM_pos b)
  simp only [z] at h
  exact h

theorem De_line (i : Fin 6) {β : E6} (hβ : β ∈ Box) (d : E6) :
    HasDerivAt (fun τ : ℝ => De i (β + τ • d)) (dDe i β d) 0 := by
  have h := fD_line (rot_mem i hβ) (rot i d)
  have e : ∀ τ : ℝ, rot i (β + τ • d) = rot i β + τ • rot i d := fun τ => by
    have := rot_add i 1 τ β d
    simpa using this
  unfold De dDe
  simp only [e]
  exact h

theorem dDe_lin (i : Fin 6) (β : E6) (a b : ℝ) (x y : E6) :
    dDe i β (a • x + b • y) = a * dDe i β x + b * dDe i β y := by
  unfold dDe
  rw [rot_add]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold dfD dfR dfH
  ring

/-- The tangent inequality on a segment. -/
theorem tangent_le {φ : ℝ → ℝ} {φ' : ℝ} (hc : ConvexOn ℝ (Icc 0 1) φ) (hd : HasDerivAt φ φ' 0) :
    φ 0 + φ' ≤ φ 1 := by
  have := hc.le_slope_of_hasDerivAt (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_lt_one hd
  rw [slope_def_field] at this
  linarith

theorem ang6_nonneg (X P Q A B Z : ℝ) : 0 ≤ ang6 X P Q A B Z := arccos_nonneg _
theorem De_nonneg (i : Fin 6) (s : E6) : 0 ≤ De i s :=
  div_nonneg (ang6_nonneg ..) (Real.sqrt_nonneg _)

theorem seg_mem {β s : E6} (hβ : β ∈ Box) (hs : s ∈ Box) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) :
    β + τ • (s - β) ∈ Box := convex_Box.add_smul_sub_mem hβ hs hτ

/-- `w² ≥ w₀² (…)²` : `y(P-y)(P+y)²` decreases on `[2,P]`. -/
theorem w_ge {y : ℝ} (h1 : 2 ≤ y) (h2 : y ≤ 2.52) :
    0.26 * ((2.52 ^ 2 - y ^ 2) / (2.52 ^ 2 - 4)) ^ 2 ≤ 2.52 / y - 1 := by
  have hy : 0 < y := by linarith
  have e : 2.52 / y - 1 = (2.52 - y) / y := by field_simp
  rw [e, le_div_iff₀ hy, div_pow, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  have h3 : 0 ≤ 2.52 - y := by linarith
  have key : 0.26 * y * (2.52 - y) * (2.52 + y) ^ 2 ≤ (2.52 ^ 2 - 4) ^ 2 := by
    obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ y = 2 + t := ⟨y - 2, by linarith, by ring⟩
    nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  have := mul_le_mul_of_nonneg_left key h3
  linarith

/-- Short edges: the tangent plane of `w² D_e` at `(w₀, β)`. -/
theorem shortBd_le (i : Fin 6) {β s : E6} (hβ : β ∈ Box) (hs : s ∈ Box) (h2 : s i ≤ 2.52 ^ 2) :
    shortBd i β s ≤ max (2.52 - √(s i)) 0 * (De i s / √(s i)) := by
  have h4 := (hs i).1
  have hy : 2 ≤ √(s i) := Real.le_sqrt_of_sq_le (by linarith)
  have hy' : √(s i) ≤ 2.52 := Real.sqrt_le_iff.2 ⟨by norm_num, h2⟩
  have hsq : √(s i) ^ 2 = s i := Real.sq_sqrt (by linarith)
  set w₀ := √(0.26 : ℝ) with hw
  have hw2 : w₀ ^ 2 = 0.26 := Real.sq_sqrt (by norm_num)
  set u := (2.52 ^ 2 - s i) / (2.52 ^ 2 - 4) with hu
  let g : ℝ → ℝ × E6 := fun τ => (w₀ + τ * (w₀ * u - w₀), β + τ • (s - β))
  have hconv : ConvexOn ℝ (Icc 0 1) (fun τ : ℝ => (w₀ + τ * (w₀ * u - w₀)) ^ 2 * De i (β + τ • (s - β))) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have m1 : (w₀ + x * (w₀ * u - w₀), rot i (β + x • (s - β))) ∈ (univ : Set ℝ) ×ˢ Box :=
      ⟨mem_univ _, rot_mem i (seg_mem hβ hs hx)⟩
    have m2 : (w₀ + y * (w₀ * u - w₀), rot i (β + y • (s - β))) ∈ (univ : Set ℝ) ×ˢ Box :=
      ⟨mem_univ _, rot_mem i (seg_mem hβ hs hy)⟩
    have h := sqD_convex.2 m1 m2 ha hb hab
    have e1 : a • (w₀ + x * (w₀ * u - w₀)) + b • (w₀ + y * (w₀ * u - w₀))
        = w₀ + (a • x + b • y) * (w₀ * u - w₀) := by
      have : b = 1 - a := by linarith
      subst this; simp only [smul_eq_mul]; ring
    have e2 : a • rot i (β + x • (s - β)) + b • rot i (β + y • (s - β))
        = rot i (β + (a • x + b • y) • (s - β)) := by
      rw [← rot_add]; congr 1
      have : b = 1 - a := by linarith
      subst this; funext j; simp; ring
    simp only [Prod.smul_mk, Prod.mk_add_mk] at h
    rw [e1, e2] at h
    exact h
  have hder : HasDerivAt (fun τ : ℝ => (w₀ + τ * (w₀ * u - w₀)) ^ 2 * De i (β + τ • (s - β)))
      (2 * w₀ * (w₀ * u - w₀) * De i β + w₀ ^ 2 * dDe i β (s - β)) 0 := by
    have a1 : HasDerivAt (fun τ : ℝ => (w₀ + τ * (w₀ * u - w₀)) ^ 2) (2 * w₀ * (w₀ * u - w₀)) 0 := by
      refine ((((hasDerivAt_id (0:ℝ)).mul_const (w₀ * u - w₀)).const_add w₀).pow 2).congr_deriv ?_
      simp
    refine (a1.mul (De_line i hβ (s - β))).congr_deriv ?_
    simp
  have h := tangent_le hconv hder
  simp only [zero_mul, add_zero, zero_smul, one_mul, one_smul, add_sub_cancel] at h
  have e3 : shortBd i β s = w₀ ^ 2 * De i β + (2 * w₀ * (w₀ * u - w₀) * De i β
      + w₀ ^ 2 * dDe i β (s - β)) := by
    have : 1 - 2 * (s i - 4) / (2.52 ^ 2 - 4) = 2 * u - 1 := by rw [hu]; norm_num; ring
    unfold shortBd; rw [this, ← hw2]; ring
  rw [e3]
  refine h.trans ?_
  have hD := De_nonneg i s
  have hw3 := w_ge hy hy'
  rw [hsq, ← hu] at hw3
  rw [max_eq_left (by linarith), mul_pow, hw2]
  calc _ ≤ (2.52 / √(s i) - 1) * De i s := by gcongr
    _ = _ := by field_simp

theorem th_div (i : Fin 6) {s : E6} (hs : s ∈ Box) : th i s / Ws s = De i s / √(s i) := by
  have b := Box.boxV (rot_mem i hs)
  have hX : 0 < s i := by linarith [(hs i).1]
  have hm := Real.sqrt_pos.2 (fM_pos b)
  have hW : Ws s = √(s i) * √(fM (rot i s 0) (rot i s 1) (rot i s 2) (rot i s 3) (rot i s 4) (rot i s 5)) := by
    rw [← rot_zero i s, ← sqrt_W2 b]
    unfold Ws; congr 1
    fin_cases i <;> simp [rot] <;> unfold W2 <;> ring
  have := Real.sqrt_pos.2 hX
  rw [hW]; unfold De th fD; field_simp

/-- The tangent plane of `θ/W` at `β`, for the edge `x`. -/
theorem tanTh_le {β s : E6} (hβ : β ∈ Box) (hs : s ∈ Box) : tanTh β s ≤ th 0 s / Ws s := by
  have hX : 0 < β 0 := by linarith [(hβ 0).1]
  have r0 : ∀ v : E6, De 0 v = fD (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := fun v => rfl
  have hconv : ConvexOn ℝ (Icc 0 1)
      (fun τ : ℝ => De 0 (β + τ • (s - β)) / √((β + τ • (s - β)) 0)) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have h := thW_convex.2 (seg_mem hβ hs hx) (seg_mem hβ hs hy) ha hb hab
    have e2 : a • (β + x • (s - β)) + b • (β + y • (s - β)) = β + (a • x + b • y) • (s - β) := by
      have : b = 1 - a := by linarith
      subst this; funext j; simp; ring
    rw [e2] at h
    exact h
  have hd0 : HasDerivAt (fun τ : ℝ => (β + τ • (s - β)) 0) (s 0 - β 0) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (s 0 - β 0)).const_add (β 0)
  have hsX := Real.sqrt_pos.2 hX
  have hder := (De_line 0 hβ (s - β)).div (hd0.sqrt (by simpa using hX.ne')) (by simpa using hsX.ne')
  have h := tangent_le hconv hder
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, zero_smul, add_zero, one_smul, add_sub_cancel] at h
  rw [th_div 0 hs]
  refine le_trans (le_of_eq ?_) h
  unfold tanTh
  have hsq := Real.sq_sqrt hX.le
  generalize √(β 0) = n at *
  rw [← hsq]; field_simp; ring

/-- Jensen in (sweep) with the midpoint of `e` for every `t`. -/
theorem fD_ge {X P Q A B Z μ : ℝ} (h : BoxV X P Q A B Z) (hμ : 0 < μ)
    (hm : (P + Q + A + B) / 4 - (X / 4 + Z / 6) ≤ μ) : 1 / μ ≤ fD X P Q A B Z := by
  have hX : 0 < X := by linarith [h.hX.1]
  have hcC : Continuous (fun t => Cq (1 / 2) t X P Q A B Z) := by unfold Cq; fun_prop
  have hint : ∫ t in (0:ℝ)..1, Cq (1 / 2) t X P Q A B Z = (P + Q + A + B) / 4 - (X / 4 + Z / 6) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((P + Q) / 2 - X / 4) * t
        + ((A + B - P - Q) / 2 - Z) / 2 * t ^ 2 + Z / 3 * t ^ 3) (Cq (1 / 2) t X P Q A B Z) t := by
      intro t
      have hid := hasDerivAt_id t
      refine (((hid.const_mul ((P + Q) / 2 - X / 4)).add
        ((hid.pow 2).const_mul (((A + B - P - Q) / 2 - Z) / 2))).add
        ((hid.pow 3).const_mul (Z / 3))).congr_deriv ?_
      simp; unfold Cq; ring
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcC.intervalIntegrable _ _)]; ring
  rw [fD_eq_integral h]
  have h1 : ∫ t in (0:ℝ)..1, (2 / μ - Cq (1 / 2) t X P Q A B Z * (1 / μ ^ 2))
      ≤ ∫ t in (0:ℝ)..1, 1 / rho t X P Q A B Z := by
    refine integral_mono_on zero_le_one
      ((continuous_const.sub (hcC.mul continuous_const)).intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable (continuousOn_const.div (continuous_rho ..).continuousOn
        (fun t _ => (rho_pos h t).ne'))) (fun t _ => ?_)
    have hr := rho_pos h t
    have hC := mul_le_mul_of_nonneg_right (rho_le_Cq hX (1 / 2) t P Q A B Z)
      (show 0 ≤ 1 / μ ^ 2 by positivity)
    have : 1 / rho t X P Q A B Z - (2 / μ - rho t X P Q A B Z * (1 / μ ^ 2))
        = rho t X P Q A B Z * (1 / rho t X P Q A B Z - 1 / μ) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg hr.le (sq_nonneg (1 / rho t X P Q A B Z - 1 / μ))]
  have hc2 : Continuous (fun t => Cq (1 / 2) t X P Q A B Z * (1 / μ ^ 2)) := hcC.mul continuous_const
  rw [intervalIntegral.integral_sub (by simp) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, hint] at h1
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h1
  refine le_trans ?_ h1
  have h2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ 1 / μ ^ 2 by positivity)
  have h3 : μ * (1 / μ ^ 2) = 1 / μ := by field_simp
  have h4 : 2 / μ = 1 / μ + 1 / μ := by ring
  rw [h4]; linarith

/-- Long edges. -/
theorem long_le (i : Fin 6) {s : E6} (hs : s ∈ Box) {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hκμ : κ * (2.52 * μ) ≤ 1)
    (hm : (rot i s 1 + rot i s 2 + rot i s 3 + rot i s 4) / 4 - (rot i s 0 / 4 + rot i s 5 / 6) ≤ μ) :
    κ * max (2.52 ^ 2 - s i) 0 / (2 * 2.52) ≤ max (2.52 - √(s i)) 0 * (De i s / √(s i)) := by
  have hD : 1 / μ ≤ De i s := fD_ge (Box.boxV (rot_mem i hs)) hμ hm
  have h4 := (hs i).1
  have hy : 2 ≤ √(s i) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : √(s i) ^ 2 = s i := Real.sq_sqrt (by linarith)
  rcases le_total (√(s i)) 2.52 with h | h
  · have h1 : 0 ≤ 2.52 - √(s i) := by linarith
    have h2 : 0 ≤ 2.52 ^ 2 - s i := by rw [← hsq]; nlinarith
    rw [max_eq_left h1, max_eq_left h2]
    have h5 : κ ≤ De i s / √(s i) := by
      rw [le_div_iff₀ (by linarith)]
      have h6 : κ * 2.52 ≤ 1 / μ := by rw [le_div_iff₀ hμ]; linarith
      nlinarith
    calc κ * (2.52 ^ 2 - s i) / (2 * 2.52) ≤ (2.52 - √(s i)) * κ := by
          have h7 : 2.52 ^ 2 - s i = (2.52 - √(s i)) * (2.52 + √(s i)) := by linear_combination hsq
          rw [div_le_iff₀ (by norm_num), h7]
          nlinarith [mul_nonneg hκ (mul_nonneg h1 h1)]
      _ ≤ _ := by gcongr
  · have h2 : 2.52 ^ 2 - s i ≤ 0 := by rw [← hsq]; nlinarith
    rw [max_eq_right h2]
    simp only [mul_zero, zero_div]
    exact mul_nonneg (le_max_right _ _) (div_nonneg (De_nonneg i s) (Real.sqrt_nonneg _))

end KeplerHand.Vol.Long
