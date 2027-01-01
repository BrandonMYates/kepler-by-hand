module

public import KeplerHand.Contracts.Trig

/-! Proofs of the angle contracts of `Contracts/Trig.lean`: angles, derivatives, signed angles,
and the parametrization of triangles on a circle of fixed height. -/

@[expose] public section

open Real
namespace KeplerHand

theorem TriDots.sq₁ {a b c : ℝ} (h : TriDots a b c) : 0 < 1 - a ^ 2 := by
  nlinarith [h.lo₁, h.hi₁]
theorem TriDots.sq₂ {a b c : ℝ} (h : TriDots a b c) : 0 < 1 - b ^ 2 := by
  nlinarith [h.lo₂, h.hi₂]
theorem TriDots.sq₃ {a b c : ℝ} (h : TriDots a b c) : 0 < 1 - c ^ 2 := by
  nlinarith [h.lo₃, h.hi₃]
theorem TriDots.sqrt_pos {a b c : ℝ} (h : TriDots a b c) : 0 < √(gramD a b c) :=
  Real.sqrt_pos.2 h.pos
theorem TriDots.gramM2_pos {a b c : ℝ} (h : TriDots a b c) : 0 < gramM2 a b c := by
  have h1 := sub_pos.2 h.hi₁
  have h2 := sub_pos.2 h.hi₂
  have h3 := sub_pos.2 h.hi₃
  unfold gramM2; positivity

theorem triDotsOfLe : TriDotsOfLe := by
  intro a b c ha hb hc hD
  rw [abs_le] at ha hb hc
  have key : ∀ x y z : ℝ, -1 ≤ x → x ≤ 1 → 0 < gramD x y z → -1 < x ∧ x < 1 := by
    intro x y z h1 h2 h
    unfold gramD at h
    constructor
    · rcases h1.lt_or_eq with h | h'
      · exact h
      · subst h'; nlinarith [sq_nonneg (y + z)]
    · rcases h2.lt_or_eq with h | h'
      · exact h
      · subst h'; nlinarith [sq_nonneg (y - z)]
  have h1 := key a b c ha.1 ha.2 hD
  have h2 := key b c a hb.1 hb.2 (by rw [gramD_rot]; exact hD)
  have h3 := key c a b hc.1 hc.2 (by rw [gramD_rot, gramD_rot]; exact hD)
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hD⟩

/-- `1 - u² = D / ((1-b²)(1-c²))` for the cosine `u`. -/
theorem one_sub_cos_sq {a b c : ℝ} (hb : 0 < 1 - b ^ 2) (hc : 0 < 1 - c ^ 2) :
    1 - ((a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2))) ^ 2
      = gramD a b c / ((1 - b ^ 2) * (1 - c ^ 2)) := by
  rw [div_pow, mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le, gramD_eq]
  field_simp

theorem cos_arg_lt {a b c : ℝ} (h : TriDots a b c) :
    -1 < (a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2)) ∧
      (a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2)) < 1 := by
  have h1 := one_sub_cos_sq (a := a) h.sq₂ h.sq₃
  have h2 : 0 < gramD a b c / ((1 - b ^ 2) * (1 - c ^ 2)) :=
    div_pos h.pos (mul_pos h.sq₂ h.sq₃)
  rw [← h1] at h2
  constructor <;> nlinarith

theorem sqrt_one_sub_cos_sq {a b c : ℝ} (h : TriDots a b c) :
    √(1 - ((a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2))) ^ 2)
      = √(gramD a b c) / (√(1 - b ^ 2) * √(1 - c ^ 2)) := by
  rw [one_sub_cos_sq h.sq₂ h.sq₃, Real.sqrt_div h.pos.le, Real.sqrt_mul h.sq₂.le]

theorem angRange : AngRange := by
  intro a b c h
  have := cos_arg_lt h
  exact ⟨Real.arccos_pos.2 this.2, by
    unfold ang
    refine lt_of_le_of_ne (Real.arccos_le_pi _) (fun h' => ?_)
    have := Real.arccos_eq_pi.1 h'
    linarith⟩

theorem cosAng : CosAng := fun _ _ _ h =>
  Real.cos_arccos (cos_arg_lt h).1.le (cos_arg_lt h).2.le

theorem sinAng : SinAng := fun a b c h => by
  unfold ang; rw [Real.sin_arccos, sqrt_one_sub_cos_sq h]

theorem angArctan : AngArctan := by
  intro a b c h
  have hr := angRange a b c h
  have hp : 0 < √(1 - b ^ 2) * √(1 - c ^ 2) :=
    mul_pos (Real.sqrt_pos.2 h.sq₂) (Real.sqrt_pos.2 h.sq₃)
  have ht : tan (π / 2 - ang a b c) = (a - b * c) / √(gramD a b c) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      cosAng a b c h, sinAng a b c h]
    have := h.sqrt_pos.ne'
    have h1 := (Real.sqrt_pos.2 h.sq₂).ne'
    have h2 := (Real.sqrt_pos.2 h.sq₃).ne'
    field_simp
  rw [← ht, Real.arctan_tan (by linarith) (by linarith)]; ring

theorem cosineRule : CosineRule := by
  intro b c Z hb hc hZ hZ' t
  have hb' : 0 < 1 - b ^ 2 := by rw [abs_lt] at hb; nlinarith
  have hc' : 0 < 1 - c ^ 2 := by rw [abs_lt] at hc; nlinarith
  have hs := Real.sin_pos_of_pos_of_lt_pi hZ hZ'
  have hp := Real.sqrt_pos.2 hb'
  have hq := Real.sqrt_pos.2 hc'
  have ht : t - b * c = √(1 - b ^ 2) * √(1 - c ^ 2) * cos Z := by simp only [t]; ring
  have hD : gramD t b c = (√(1 - b ^ 2) * √(1 - c ^ 2) * sin Z) ^ 2 := by
    rw [gramD_eq, ht]
    simp only [mul_pow, Real.sq_sqrt hb'.le, Real.sq_sqrt hc'.le]
    rw [Real.sin_sq]; ring
  have hD0 : 0 < gramD t b c := by rw [hD]; positivity
  have ht2 : 0 < 1 - t ^ 2 := by
    have h1 : gramD t b c = (1 - t ^ 2) * (1 - b ^ 2) - (c - t * b) ^ 2 := by unfold gramD; ring
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg (c - t * b), mul_nonneg (neg_nonneg.2 hneg) hb'.le]
  rw [abs_lt] at hb hc
  refine ⟨⟨by nlinarith, by nlinarith, hb.1, hb.2, hc.1, hc.2, hD0⟩, ?_, ?_⟩
  · unfold ang
    rw [ht, mul_div_cancel_left₀ _ (by positivity), Real.arccos_cos hZ.le hZ'.le]
  · rw [hD, Real.sqrt_sq (by positivity)]

theorem angAntitone : AngAntitone := by
  intro a a' b c h
  unfold ang
  apply Real.antitone_arccos
  gcongr

theorem angContinuous : AngContinuous := by
  intro a b c hb hc
  have hb' : 0 < 1 - b ^ 2 := by rw [abs_lt] at hb; nlinarith
  have hc' : 0 < 1 - c ^ 2 := by rw [abs_lt] at hc; nlinarith
  have hp := Real.sqrt_pos.2 hb'
  have hq := Real.sqrt_pos.2 hc'
  have hu : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      (p.1 - p.2.1 * p.2.2) / (√(1 - p.2.1 ^ 2) * √(1 - p.2.2 ^ 2))) (a, b, c) :=
    have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1 - p.2.1 * p.2.2) (a, b, c) := by fun_prop
    have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      √(1 - p.2.1 ^ 2) * √(1 - p.2.2 ^ 2)) (a, b, c) := by fun_prop
    h1.div h2 (mul_pos hp hq).ne'
  exact ContinuousAt.comp (g := arccos) Real.continuous_arccos.continuousAt hu

theorem angSmooth : AngSmooth := by
  intro n a b c h
  have hp := Real.sqrt_pos.2 h.sq₂
  have hq := Real.sqrt_pos.2 h.sq₃
  have hu := cos_arg_lt h
  have h1 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ => √(1 - p.2.1 ^ 2)) (a, b, c) :=
    ContDiffAt.sqrt (by fun_prop) h.sq₂.ne'
  have h2 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ => √(1 - p.2.2 ^ 2)) (a, b, c) :=
    ContDiffAt.sqrt (by fun_prop) h.sq₃.ne'
  have h3 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ => p.1 - p.2.1 * p.2.2) (a, b, c) := by fun_prop
  exact ContDiffAt.comp (g := arccos) (a, b, c) (Real.contDiffAt_arccos hu.1.ne' hu.2.ne)
    (h3.div (h1.mul h2) (mul_pos hp hq).ne')

/-! ### Derivatives -/

theorem angDeriv : AngDeriv := by
  intro x y z x' y' z' s hx hy hz h
  have hP := h.sq₂
  have hQ := h.sq₃
  have hp := Real.sqrt_pos.2 hP
  have hq := Real.sqrt_pos.2 hQ
  have hF := h.sqrt_pos
  have hu := cos_arg_lt h
  have h1 : HasDerivAt (fun s => √(1 - y s ^ 2)) _ s := ((hy.pow 2).const_sub 1).sqrt hP.ne'
  have h2 : HasDerivAt (fun s => √(1 - z s ^ 2)) _ s := ((hz.pow 2).const_sub 1).sqrt hQ.ne'
  have h3 := (hx.sub (hy.mul hz)).div (h1.mul h2) (mul_pos hp hq).ne'
  have h4 := (Real.hasDerivAt_arccos hu.1.ne' hu.2.ne).comp s h3
  refine h4.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [sqrt_one_sub_cos_sq h]
  have hp2 := Real.sq_sqrt hP.le
  have hq2 := Real.sq_sqrt hQ.le
  have e1 : (z s - x s * y s) / (1 - y s ^ 2)
      = z s - (x s - y s * z s) * y s / √(1 - y s ^ 2) ^ 2 := by
    rw [hp2]; field_simp; ring
  have e2 : (y s - x s * z s) / (1 - z s ^ 2)
      = y s - (x s - y s * z s) * z s / √(1 - z s ^ 2) ^ 2 := by
    rw [hq2]; field_simp; ring
  rw [e1, e2]
  generalize √(1 - y s ^ 2) = p at *
  generalize √(1 - z s ^ 2) = q at *
  generalize √(gramD (x s) (y s) (z s)) = r at *
  field_simp
  norm_num
  ring

theorem angDeriv₁ : AngDeriv₁ := by
  intro a b c h
  have := angDeriv id (fun _ => b) (fun _ => c) 1 0 0 a (hasDerivAt_id a)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) h
  simpa using this
theorem angDeriv₂ : AngDeriv₂ := by
  intro a b c h
  have := angDeriv (fun _ => a) id (fun _ => c) 0 1 0 b (hasDerivAt_const _ _)
    (hasDerivAt_id b) (hasDerivAt_const _ _) h
  simpa [div_div] using this
theorem angDeriv₃ : AngDeriv₃ := by
  intro a b c h
  have := angDeriv (fun _ => a) (fun _ => b) id 0 0 1 c (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) (hasDerivAt_id c) h
  simpa [div_div] using this

theorem sgnDeriv : SgnDeriv := by
  intro x y z x' y' z' s hx hy hz h
  have h1 := angDeriv x y z x' y' z' s hx hy hz h
  have h2 := angDeriv y z x y' z' x' s hy hz hx h.rot
  have h3 := angDeriv z x y z' x' y' s hz hx hy h.rot.rot
  have h4 := ((h2.add h3).sub h1).div_const 2
  refine h4.congr_deriv ?_
  rw [gramD_rot (y s) (z s) (x s), gramD_rot (x s) (y s) (z s)]
  have a1 : (1 + x s) ≠ 0 := by linarith [h.lo₁]
  have a2 : (1 - x s) ≠ 0 := by linarith [h.hi₁]
  have b1 : (1 + y s) ≠ 0 := by linarith [h.lo₂]
  have b2 : (1 - y s) ≠ 0 := by linarith [h.hi₂]
  have c1 : (1 + z s) ≠ 0 := by linarith [h.lo₃]
  have c2 : (1 - z s) ≠ 0 := by linarith [h.hi₃]
  have hF := h.sqrt_pos.ne'
  rw [show 1 - x s ^ 2 = (1 - x s) * (1 + x s) by ring,
    show 1 - y s ^ 2 = (1 - y s) * (1 + y s) by ring,
    show 1 - z s ^ 2 = (1 - z s) * (1 + z s) by ring]
  field_simp
  ring

theorem gramDeriv : GramDeriv := by
  intro x y z x' y' z' s hx hy hz
  have := ((((((hx.const_mul 2).mul hy).mul hz).const_add 1).sub (hx.pow 2)).sub
    (hy.pow 2)).sub (hz.pow 2)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp; ring
  · simp [gramD]

theorem sqrtGramDeriv : SqrtGramDeriv := by
  intro x y z x' y' z' s hx hy hz h
  refine ((gramDeriv x y z x' y' z' s hx hy hz).sqrt h.ne').congr_deriv ?_
  have := (Real.sqrt_pos.2 h).ne'
  field_simp

/-! ### Signed angles -/

theorem rdot_add (a b c : ℝ) : rdot b c a + rdot c a b = 2 * (1 - a) := by unfold rdot; ring

/-- `α₁ = arctan(r₂/F) + arctan(r₃/F)`. -/
theorem ang_eq_arctan_add {a b c : ℝ} (h : TriDots a b c) :
    ang a b c = arctan (rdot b c a / √(gramD a b c)) + arctan (rdot c a b / √(gramD a b c)) := by
  have hF := h.sqrt_pos
  have hF2 := Real.sq_sqrt h.pos.le
  have ha := sub_pos.2 h.hi₁
  set F := √(gramD a b c) with hFdef
  set x := rdot b c a / F with hx
  set y := rdot c a b / F with hy
  have hxy : 0 < x + y := by
    rw [hx, hy, ← add_div, rdot_add]; positivity
  have hpos : 0 < arctan x + arctan y := by
    have : arctan (-y) < arctan x := Real.arctan_strictMono (by linarith)
    rw [Real.arctan_neg] at this; linarith
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.arctan_lt_pi_div_two y
  have ht : tan (π / 2 - (arctan x + arctan y)) = (a - b * c) / F := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.cos_add,
      Real.sin_add, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan]
    have hX : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hY : 0 < √(1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
    have e : (1 / √(1 + x ^ 2) * (1 / √(1 + y ^ 2)) - x / √(1 + x ^ 2) * (y / √(1 + y ^ 2))) /
      (x / √(1 + x ^ 2) * (1 / √(1 + y ^ 2)) + 1 / √(1 + x ^ 2) * (y / √(1 + y ^ 2)))
        = (1 - x * y) / (x + y) := by
      field_simp
    rw [e, div_eq_div_iff hxy.ne' hF.ne']
    have e1 : x + y = 2 * (1 - a) / F := by rw [hx, hy, ← add_div, rdot_add]
    have e2 : x * y = rdot b c a * rdot c a b / F ^ 2 := by rw [hx, hy]; field_simp
    rw [e1, e2]
    have e3 : F ^ 2 - rdot b c a * rdot c a b = 2 * (1 - a) * (a - b * c) := by
      rw [hF2]; unfold gramD rdot; ring
    field_simp
    linear_combination e3
  rw [angArctan a b c h, ← hFdef, ← ht, Real.arctan_tan (by linarith) (by linarith)]; ring

theorem sgnArctan : SgnArctan := by
  intro a b c h
  unfold sgnAng
  rw [ang_eq_arctan_add h, ang_eq_arctan_add h.rot, ang_eq_arctan_add h.rot.rot,
    gramD_rot b c a, gramD_rot a b c]
  ring

theorem sgnRange : SgnRange := by
  intro a b c h
  rw [sgnArctan a b c h]
  exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

theorem sinSgn : SinSgn := by
  intro a b c h
  have hF := h.sqrt_pos
  have e : √(1 + (rdot a b c / √(gramD a b c)) ^ 2)
      = √(2 * (1 + a) * (1 - b) * (1 - c)) / √(gramD a b c) := by
    rw [← gramD_add_rdot_sq, ← Real.sqrt_div (by have := h.pos; positivity), div_pow,
      Real.sq_sqrt h.pos.le]
    congr 1
    have := h.pos.ne'
    field_simp
  have hG : 0 < √(2 * (1 + a) * (1 - b) * (1 - c)) := by
    rw [← gramD_add_rdot_sq]; have := h.pos; positivity
  rw [sgnArctan a b c h, Real.sin_arctan, Real.cos_arctan, e]
  constructor <;> field_simp

theorem rDivM : RDivM := by
  intro a b c h
  have h1 := sub_pos.2 h.hi₁
  have h2 := sub_pos.2 h.hi₂
  have h3 := sub_pos.2 h.hi₃
  have h4 : 0 < 1 + a := by linarith [h.lo₁]
  rw [(sinSgn a b c h).1]
  have e : √(2 * (1 + a) * (1 - b) * (1 - c)) = √((1 + a) / (1 - a)) * √(gramM2 a b c) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; unfold gramM2; field_simp
  have hs : 0 < √((1 + a) / (1 - a)) := Real.sqrt_pos.2 (by positivity)
  have hm : 0 < √(gramM2 a b c) := Real.sqrt_pos.2 h.gramM2_pos
  rw [e]; field_simp

theorem rDivMPair : RDivMPair := by
  intro a b c b' c' h h' hs
  rw [rDivM a b c h, rDivM a b' c' h', ← mul_add]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  have r := sgnRange a b c h
  have r' := sgnRange a b' c' h'
  have : sin (-(sgnAng a b' c')) ≤ sin (sgnAng a b c) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Real.sin_neg] at this; linarith

/-! ### Fixed circle -/

theorem circleConv_aux {h x y z a b c : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hx : |x| < π / 2) (hy : |y| < π / 2) (hz : |z| < π / 2) (hs : x + y + z = π / 2)
    (ea : a = 1 - 2 * (1 - h ^ 2) * cos x ^ 2) (eb : b = 1 - 2 * (1 - h ^ 2) * cos y ^ 2)
    (ec : c = 1 - 2 * (1 - h ^ 2) * cos z ^ 2) :
    TriDots a b c ∧ (1 - h ^ 2) * gramD a b c = h ^ 2 * gramM2 a b c ∧
    √(gramD a b c) = 4 * (1 - h ^ 2) * h * (cos x * cos y * cos z) ∧
    sgnAng a b c = arctan (tan x / h) ∧ sgnAng b c a = arctan (tan y / h) ∧
    sgnAng c a b = arctan (tan z / h) := by
  rw [abs_lt] at hx hy hz
  have cx := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx.2⟩
  have cy := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy.2⟩
  have cz := Real.cos_pos_of_mem_Ioo ⟨by linarith, hz.2⟩
  have hp : 0 < 1 - h ^ 2 := by nlinarith
  -- the three relations between the sines and cosines
  have key : ∀ x y z : ℝ, x + y + z = π / 2 →
      cos y ^ 2 + cos z ^ 2 - cos x ^ 2 = 2 * (sin x * cos y * cos z) := by
    intro x y z hs
    have hx : x = π / 2 - (y + z) := by linarith
    rw [hx, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_add, Real.cos_add]
    have h1 := Real.sin_sq_add_cos_sq y
    have h2 := Real.sin_sq_add_cos_sq z
    linear_combination (-(cos z ^ 2)) * h1 + (-(cos y ^ 2)) * h2
  have k1 := key x y z hs
  have k2 := key y z x (by linarith)
  have k3 := key z x y (by linarith)
  have heron : 2 * (cos x ^ 2 * cos y ^ 2 + cos y ^ 2 * cos z ^ 2 + cos z ^ 2 * cos x ^ 2)
      - (cos x ^ 4 + cos y ^ 4 + cos z ^ 4) = 4 * (cos x * cos y * cos z) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq x
    linear_combination (-(cos y ^ 2 + cos z ^ 2 - cos x ^ 2) - 2 * (sin x * cos y * cos z)) * k1
      - 4 * cos y ^ 2 * cos z ^ 2 * h1
  have hD : gramD a b c = (4 * (1 - h ^ 2) * h * (cos x * cos y * cos z)) ^ 2 := by
    rw [ea, eb, ec]; unfold gramD
    linear_combination (4 * (1 - h ^ 2) ^ 2) * heron
  have hF : √(gramD a b c) = 4 * (1 - h ^ 2) * h * (cos x * cos y * cos z) := by
    rw [hD, Real.sqrt_sq (by positivity)]
  have bd : ∀ w : ℝ, 0 < cos w → -1 < 1 - 2 * (1 - h ^ 2) * cos w ^ 2 ∧
      1 - 2 * (1 - h ^ 2) * cos w ^ 2 < 1 := by
    intro w hw
    have h2 := Real.cos_sq_le_one w
    have h3 : 0 < cos w ^ 2 := by positivity
    have h4 : 0 < h ^ 2 := by positivity
    constructor
    · nlinarith
    · nlinarith [mul_pos hp h3]
  have hT : TriDots a b c := ⟨ea ▸ (bd x cx).1, ea ▸ (bd x cx).2, eb ▸ (bd y cy).1,
    eb ▸ (bd y cy).2, ec ▸ (bd z cz).1, ec ▸ (bd z cz).2, by rw [hD]; positivity⟩
  have fin : ∀ x y z : ℝ, 0 < cos x → 0 < cos y → 0 < cos z →
      cos y ^ 2 + cos z ^ 2 - cos x ^ 2 = 2 * (sin x * cos y * cos z) →
      (2 * (1 - h ^ 2) * (cos y ^ 2 + cos z ^ 2 - cos x ^ 2)) /
        (4 * (1 - h ^ 2) * h * (cos x * cos y * cos z)) = tan x / h := by
    intro x y z hx hy hz hk
    rw [hk, Real.tan_eq_sin_div_cos]
    have := hp.ne'
    field_simp
    try ring
  refine ⟨hT, ?_, hF, ?_, ?_, ?_⟩
  · rw [hD]; rw [ea, eb, ec]; unfold gramM2; ring
  · have e : rdot a b c = 2 * (1 - h ^ 2) * (cos y ^ 2 + cos z ^ 2 - cos x ^ 2) := by
      rw [ea, eb, ec]; unfold rdot; ring
    rw [sgnArctan a b c hT, hF, ← fin x y z cx cy cz k1, e]
  · have e : rdot b c a = 2 * (1 - h ^ 2) * (cos z ^ 2 + cos x ^ 2 - cos y ^ 2) := by
      rw [ea, eb, ec]; unfold rdot; ring
    rw [sgnArctan b c a hT.rot, gramD_rot a b c, hF, ← fin y z x cy cz cx k2, e,
      show cos y * cos z * cos x = cos x * cos y * cos z by ring]
  · have e : rdot c a b = 2 * (1 - h ^ 2) * (cos x ^ 2 + cos y ^ 2 - cos z ^ 2) := by
      rw [ea, eb, ec]; unfold rdot; ring
    rw [sgnArctan c a b hT.rot.rot, gramD_rot b c a, gramD_rot a b c, hF,
      ← fin z x y cz cx cy k3, e, show cos z * cos x * cos y = cos x * cos y * cos z by ring]

theorem circleConv : CircleConv := by
  intro h x y z h0 h1 hx hy hz hs a b c
  exact circleConv_aux h0 h1 hx hy hz hs rfl rfl rfl

theorem circleParam : CircleParam := by
  intro a b c hT
  have hD := hT.pos
  have hM := hT.gramM2_pos
  have hF := hT.sqrt_pos
  have hF2 := Real.sq_sqrt hD.le
  set F := √(gramD a b c) with hFdef
  set N := gramD a b c + gramM2 a b c with hN
  have hNpos : 0 < N := by positivity
  set h := √(gramD a b c / N) with hh
  have h0 : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hsq : h ^ 2 = gramD a b c / N := Real.sq_sqrt (by positivity)
  have hsq1 : h ^ 2 < 1 := by rw [hsq, div_lt_one hNpos]; linarith
  have h1 : h < 1 := by nlinarith
  have hp : 1 - h ^ 2 = gramM2 a b c / N := by rw [hsq]; field_simp; rw [hN]; ring
  -- the tangents of the planar angles
  have hk : (h / F) ^ 2 * N = 1 := by
    rw [div_pow, hsq, hF2]; field_simp
  set X := rdot a b c * (h / F) with hX
  set Y := rdot b c a * (h / F) with hY
  set Z := rdot c a b * (h / F) with hZ
  have hkpos : 0 < h / F := by positivity
  have hsum : X * Y + Y * Z + Z * X = 1 := by
    rw [← hk, hN, gramD_add_gramM2', hX, hY, hZ]; ring
  have p1 : 0 < Y + Z := by
    have : Y + Z = 2 * (1 - a) * (h / F) := by rw [← rdot_add a b c, hY, hZ]; ring
    rw [this]; have := sub_pos.2 hT.hi₁; positivity
  have p2 : 0 < Z + X := by
    have : Z + X = 2 * (1 - b) * (h / F) := by rw [← rdot_add b c a, hX, hZ]; ring
    rw [this]; have := sub_pos.2 hT.hi₂; positivity
  have p3 : 0 < X + Y := by
    have : X + Y = 2 * (1 - c) * (h / F) := by rw [← rdot_add c a b, hX, hY]; ring
    rw [this]; have := sub_pos.2 hT.hi₃; positivity
  have apos : ∀ u v : ℝ, 0 < u + v → 0 < arctan u + arctan v := by
    intro u v huv
    have : arctan (-v) < arctan u := Real.arctan_strictMono (by linarith)
    rw [Real.arctan_neg] at this; linarith
  have q1 := apos _ _ p1
  have q2 := apos _ _ p2
  have q3 := apos _ _ p3
  have lX := Real.arctan_lt_pi_div_two X
  have lY := Real.arctan_lt_pi_div_two Y
  have lZ := Real.arctan_lt_pi_div_two Z
  have gX := Real.neg_pi_div_two_lt_arctan X
  have gY := Real.neg_pi_div_two_lt_arctan Y
  have gZ := Real.neg_pi_div_two_lt_arctan Z
  have cX := Real.cos_arctan_pos X
  have cY := Real.cos_arctan_pos Y
  have cZ := Real.cos_arctan_pos Z
  have sc : ∀ u : ℝ, sin (arctan u) = u * cos (arctan u) := by
    intro u; rw [Real.sin_arctan, Real.cos_arctan]; ring
  have hcos : cos (arctan X + arctan Y + arctan Z) = 0 := by
    rw [Real.cos_add, Real.cos_add, Real.sin_add, sc X, sc Y, sc Z]
    linear_combination (-(cos (arctan X) * cos (arctan Y) * cos (arctan Z))) * hsum
  have hang : arctan X + arctan Y + arctan Z = π / 2 := by
    set S := arctan X + arctan Y + arctan Z with hS
    have hSpos : 0 < S := by rw [hS]; linarith
    have hSlt : S < 3 * π / 2 := by rw [hS]; linarith
    have : sin (S - π / 2) = 0 := by rw [Real.sin_sub_pi_div_two, hcos, neg_zero]
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 this
    linarith
  have csq : ∀ u : ℝ, cos (arctan u) ^ 2 = 1 / (1 + u ^ 2) := Real.cos_sq_arctan
  -- the dots
  have dots : ∀ a b c : ℝ, TriDots a b c → gramD a b c = F ^ 2 → gramD a b c + gramM2 a b c = N →
      a = 1 - 2 * (1 - h ^ 2) * cos (arctan (rdot a b c * (h / F))) ^ 2 := by
    intro a b c hT hD' hN'
    have ha := sub_pos.2 hT.hi₁
    have hb := sub_pos.2 hT.hi₂
    have hc := sub_pos.2 hT.hi₃
    have hMN : gramM2 a b c = N * (1 - h ^ 2) := by
      have : h ^ 2 * N = F ^ 2 := by rw [hsq, hF2]; field_simp
      linear_combination hN' - hD' + this
    rw [csq]
    have h5 : (h / F) ^ 2 = 1 / N := by field_simp at hk ⊢; linarith
    have h6 : 0 < 1 + (rdot a b c * (h / F)) ^ 2 := by positivity
    have h7 : (1 + (rdot a b c * (h / F)) ^ 2) * N = 4 * (1 - b) * (1 - c) := by
      rw [mul_pow, h5]
      have e := gramD_add_rdot_sq a b c
      have : gramM2 a b c = 2 * ((1 - a) * (1 - b) * (1 - c)) := rfl
      have h10 : (rdot a b c ^ 2 * (1 / N)) * N = rdot a b c ^ 2 := by field_simp
      rw [add_mul, h10]
      linear_combination e + this - hN'
    have h8 : (1 - a) * (1 + (rdot a b c * (h / F)) ^ 2) = 2 * (1 - h ^ 2) := by
      have : gramM2 a b c = 2 * ((1 - a) * (1 - b) * (1 - c)) := rfl
      have : ((1 - a) * (1 + (rdot a b c * (h / F)) ^ 2) - 2 * (1 - h ^ 2)) * N = 0 := by
        linear_combination (1 - a) * h7 + 2 * hMN - 2 * this
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hNpos.ne'
    have h9 : 1 - a = 2 * (1 - h ^ 2) * (1 / (1 + (rdot a b c * (h / F)) ^ 2)) := by
      rw [mul_one_div, eq_div_iff h6.ne', h8]
    linarith
  refine ⟨h, arctan X, arctan Y, arctan Z, h0, h1, hsq, abs_lt.2 ⟨gX, lX⟩, abs_lt.2 ⟨gY, lY⟩,
    abs_lt.2 ⟨gZ, lZ⟩, hang, dots a b c hT hF2.symm rfl,
    dots b c a hT.rot (by rw [gramD_rot, hF2]) (by rw [gramD_rot, gramM2_rot]),
    dots c a b hT.rot.rot (by rw [gramD_rot, gramD_rot, hF2])
      (by rw [gramD_rot, gramD_rot, gramM2_rot, gramM2_rot]), ?_, ?_, ?_⟩
  · rw [sgnArctan a b c hT, ← hFdef, Real.tan_arctan, hX]; congr 1; field_simp
  · rw [sgnArctan b c a hT.rot, gramD_rot, ← hFdef, Real.tan_arctan, hY]; congr 1; field_simp
  · rw [sgnArctan c a b hT.rot.rot, gramD_rot, gramD_rot, ← hFdef, Real.tan_arctan, hZ]
    congr 1; field_simp

end KeplerHand
