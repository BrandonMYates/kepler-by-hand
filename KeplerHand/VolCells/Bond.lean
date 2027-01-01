module

public import KeplerHand.VolCells.Cyl

/-! Chapter 23, section 1, cells of type 2: the cell over a bond `A C` of length `2x < 2√2`.

`bondCell`: the points at distance `√2` from `A` and `C` form a circle of radius `ρ = √(2 - x²)`
about the midpoint. In cylindrical coordinates `(t, ζ)` about the axis `A C` the cell is
`{arg ζ ∈ I, ζ ≠ 0, |t| < x (1 - |ζ|/ρ)}`, where `I` is the (closed) set of directions whose point of
the circle lies in no open ball (`mem_join_iff`). With `γ = |I|`, the volume of the cell and of its
part in a small ball about `A`, `C` or the midpoint is `γ ∫ r · (length of the slice at radius r) dr`,
and each integral is evaluated by an explicit primitive (`cone_vol`, `tip_vol`, `mid_vol`). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

/-! ### The radial computations -/

def coneR (x ρ : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ |p.1| < x * (1 - p.2 / ρ)}

theorem coneR_meas (x ρ : ℝ) : MeasurableSet (coneR x ρ) :=
  (measurableSet_lt (f := fun _ : ℝ × ℝ => (0 : ℝ)) (g := fun p => p.2)
    (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (f := fun p : ℝ × ℝ => |p.1|) (g := fun p => x * (1 - p.2 / ρ))
      (by fun_prop) (by fun_prop))

theorem cone_vol {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) {I : Set ℝ} (hI : MeasurableSet I)
    (hsub : I ⊆ Set.Ioc (-Real.pi) Real.pi) :
    volume {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ coneR x ρ ∧ Complex.arg t.2 ∈ I} =
      ENNReal.ofReal (x * ρ ^ 2 / 3) * volume I := by
  rw [slice_vol_ftc (coneR_meas x ρ) hI hsub hρ.le (fun r => 2 * (x * (1 - r / ρ)))
    (fun r => 2 * x * (r ^ 2 / 2 - r ^ 3 / (3 * ρ))) (by fun_prop) (by fun_prop)]
  · congr 2; field_simp; ring
  · intro r _
    have := (((hasDerivAt_pow 2 r).div_const 2).sub
      ((hasDerivAt_pow 3 r).div_const (3 * ρ))).const_mul (2 * x)
    convert this using 1
    field_simp; ring
  · intro r hr
    have : r / ρ < 1 := (div_lt_one hρ).2 hr.2
    have : 0 < x * (1 - r / ρ) := mul_pos hx (by linarith)
    linarith
  · intro r hr
    have : {t : ℝ | (t, r) ∈ coneR x ρ} = Set.Ioo (-(x * (1 - r / ρ))) (x * (1 - r / ρ)) := by
      ext t; simp [coneR, hr.1, abs_lt]
    rw [this, Real.volume_Ioo]; congr 1; ring
  · intro r _ hr
    have h1 : 1 < r / ρ := (one_lt_div hρ).2 hr
    have : {t : ℝ | (t, r) ∈ coneR x ρ} = ∅ := by
      ext t
      simp only [coneR, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      have : x * (1 - r / ρ) < 0 := mul_neg_of_pos_of_neg hx (by linarith)
      linarith [abs_nonneg t]
    simp [this]

/-- the part of the cone within `ε` of the point `a` of the axis -/
def cutR (x ρ a ε : ℝ) : Set (ℝ × ℝ) := coneR x ρ ∩ {p | (p.1 - a) ^ 2 + p.2 ^ 2 < ε ^ 2}

theorem cutR_meas (x ρ a ε : ℝ) : MeasurableSet (cutR x ρ a ε) :=
  (coneR_meas x ρ).inter (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem hasDerivAt_G {ε r : ℝ} (h : 0 < ε ^ 2 - r ^ 2) :
    HasDerivAt (fun r => -((ε ^ 2 - r ^ 2) * Real.sqrt (ε ^ 2 - r ^ 2)) / 3)
      (r * Real.sqrt (ε ^ 2 - r ^ 2)) r := by
  have h1 : HasDerivAt (fun r : ℝ => ε ^ 2 - r ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub (ε ^ 2)
  have h2 := h1.sqrt h.ne'
  have h3 := ((h1.mul h2).neg).div_const 3
  convert h3 using 1
  have hs := Real.sqrt_pos.2 h
  have hq := Real.sq_sqrt h.le
  field_simp
  rw [hq]; ring

theorem mid_vol {x ρ ε : ℝ} (hx : 0 < x) (hρ : 0 < ρ) (he : 0 < ε) (hex : ε < x / 2)
    (her : ε < ρ / 2) {I : Set ℝ} (hI : MeasurableSet I)
    (hsub : I ⊆ Set.Ioc (-Real.pi) Real.pi) :
    volume {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ cutR x ρ 0 ε ∧ Complex.arg t.2 ∈ I} =
      ENNReal.ofReal (2 / 3 * ε ^ 3) * volume I := by
  rw [slice_vol_ftc (cutR_meas x ρ 0 ε) hI hsub he.le
    (fun r => 2 * Real.sqrt (ε ^ 2 - r ^ 2))
    (fun r => 2 * (-((ε ^ 2 - r ^ 2) * Real.sqrt (ε ^ 2 - r ^ 2)) / 3)) (by fun_prop) (by fun_prop)]
  · congr 2
    simp [Real.sqrt_sq he.le]; ring
  · intro r hr
    have : 0 < ε ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    convert (hasDerivAt_G this).const_mul 2 using 1
    ring
  · intro r _; positivity
  · intro r hr
    have h0 : 0 < ε ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have : {t : ℝ | (t, r) ∈ cutR x ρ 0 ε} =
        Set.Ioo (-Real.sqrt (ε ^ 2 - r ^ 2)) (Real.sqrt (ε ^ 2 - r ^ 2)) := by
      ext t
      simp only [cutR, coneR, Set.mem_inter_iff, Set.mem_ofPred_eq, hr.1, true_and, sub_zero,
        Set.mem_Ioo, ← abs_lt]
      rw [Real.lt_sqrt (abs_nonneg t), sq_abs]
      constructor
      · intro h; linarith [h.2]
      · intro h
        refine ⟨?_, by linarith⟩
        have h1 : |t| < ε := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg r]) he.le
        have h2 : r / ρ < 1 / 2 := by rw [div_lt_iff₀ hρ]; linarith [hr.2]
        nlinarith
    rw [this, Real.volume_Ioo]; congr 1; ring
  · intro r h0 hr
    have : {t : ℝ | (t, r) ∈ cutR x ρ 0 ε} = ∅ := by
      ext t
      simp only [cutR, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_lt]
      intro _; nlinarith [sq_nonneg (t - 0)]
    simp [this]

theorem tip_section {x ρ ε r : ℝ} (hx : 0 < x) (hρ : 0 < ρ) (he : 0 < ε) (hex : ε < x)
    (her : ε < ρ) (h0 : 0 < r) (hr : r < ε) (t : ℝ) :
    (|t| < x * (1 - r / ρ) ∧ (t + x) ^ 2 + r ^ 2 < ε ^ 2) ↔
      -x + x * r / ρ < t ∧ t < -x + Real.sqrt (ε ^ 2 - r ^ 2) := by
  have h1 : r / ρ < 1 := (div_lt_one hρ).2 (hr.trans her)
  have h2 : 0 < r / ρ := div_pos h0 hρ
  have h3 : x * r / ρ = x * (r / ρ) := by ring
  have h4 : 0 < x * (r / ρ) := mul_pos hx h2
  have h5 : 0 < x * (1 - r / ρ) := mul_pos hx (by linarith)
  have h6 : Real.sqrt (ε ^ 2 - r ^ 2) < x := by
    rw [Real.sqrt_lt' hx]; nlinarith
  rw [abs_lt, h3]
  constructor
  · rintro ⟨⟨a, _⟩, c⟩
    refine ⟨by linarith, ?_⟩
    have : t + x < Real.sqrt (ε ^ 2 - r ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  · rintro ⟨a, c⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have : (t + x) ^ 2 < ε ^ 2 - r ^ 2 := (Real.lt_sqrt (by linarith)).1 (by linarith)
    linarith

/-- the circular cone sector at an end of the bond: `σ = -1` is `A`, `σ = 1` is `C` -/
theorem tip_vol {x ρ ε σ : ℝ} (hσ : σ = -1 ∨ σ = 1) (hx : 0 < x) (hρ : 0 < ρ)
    (hq : ρ ^ 2 = 2 - x ^ 2) (he : 0 < ε) (hex : ε < x) (her : ε < ρ) {I : Set ℝ}
    (hI : MeasurableSet I) (hsub : I ⊆ Set.Ioc (-Real.pi) Real.pi) :
    volume {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ cutR x ρ (σ * x) ε ∧ Complex.arg t.2 ∈ I} =
      ENNReal.ofReal ((1 - x / Real.sqrt 2) * (ε ^ 3 / 3)) * volume I := by
  have s2 : 0 < Real.sqrt 2 := by positivity
  have q2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set r₀ := ε * ρ / Real.sqrt 2 with hr₀
  have hr0 : 0 < r₀ := by positivity
  have hρ2 : ρ < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hr1 : r₀ < ε := by rw [hr₀, div_lt_iff₀ s2]; nlinarith
  have hsq : r₀ ^ 2 = ε ^ 2 * ρ ^ 2 / 2 := by rw [hr₀, div_pow, q2]; ring
  have key : ∀ r, 0 < r → (x * r / ρ) ^ 2 = 2 * r ^ 2 / ρ ^ 2 - r ^ 2 := by
    intro r _
    have : x ^ 2 = 2 - ρ ^ 2 := by linarith
    rw [div_pow, mul_pow, this]; field_simp
  have e0 : Real.sqrt (ε ^ 2 - r₀ ^ 2) = ε * x / Real.sqrt 2 := by
    rw [show ε ^ 2 - r₀ ^ 2 = (ε * x / Real.sqrt 2) ^ 2 by rw [hsq, div_pow, q2, hq]; ring]
    exact Real.sqrt_sq (by positivity)
  have vol : ∀ r, 0 < r → r < ε → volume {t : ℝ | (t, r) ∈ cutR x ρ (σ * x) ε} =
      ENNReal.ofReal (Real.sqrt (ε ^ 2 - r ^ 2) - x * r / ρ) := by
    intro r h0 hr
    rcases hσ with rfl | rfl
    · have : {t : ℝ | (t, r) ∈ cutR x ρ (-1 * x) ε} =
          Set.Ioo (-x + x * r / ρ) (-x + Real.sqrt (ε ^ 2 - r ^ 2)) := by
        ext t
        rw [Set.mem_Ioo, ← tip_section hx hρ he hex her h0 hr]
        simp [cutR, coneR, h0]
      rw [this, Real.volume_Ioo]; congr 1; ring
    · have : {t : ℝ | (t, r) ∈ cutR x ρ (1 * x) ε} =
          Set.Ioo (x - Real.sqrt (ε ^ 2 - r ^ 2)) (x - x * r / ρ) := by
        ext t
        have := tip_section hx hρ he hex her h0 hr (-t)
        rw [abs_neg, show (-t + x) ^ 2 = (t - 1 * x) ^ 2 by ring] at this
        simp only [cutR, coneR, Set.mem_inter_iff, Set.mem_ofPred_eq, h0, true_and, Set.mem_Ioo]
        rw [this]
        constructor <;> rintro ⟨a, c⟩ <;> constructor <;> linarith
      rw [this, Real.volume_Ioo]; congr 1; ring
  rw [slice_vol_ftc (cutR_meas x ρ _ ε) hI hsub hr0.le
    (fun r => Real.sqrt (ε ^ 2 - r ^ 2) - x * r / ρ)
    (fun r => -((ε ^ 2 - r ^ 2) * Real.sqrt (ε ^ 2 - r ^ 2)) / 3 - x / ρ * (r ^ 3 / 3))
    (by fun_prop) (by fun_prop)]
  · congr 2
    simp only [e0]
    have c1 : ε ^ 2 - r₀ ^ 2 = ε ^ 2 * x ^ 2 / 2 := by rw [hsq, hq]; ring
    have c2 : r₀ ^ 3 = ε ^ 2 * ρ ^ 2 / 2 * (ε * ρ / Real.sqrt 2) := by rw [pow_succ, hsq]
    have c3 : ρ / ρ = 1 := div_self hρ.ne'
    have c4 : x / ρ * (r₀ ^ 3 / 3) = x * ε ^ 3 * ρ ^ 2 / (6 * Real.sqrt 2) := by
      rw [c2]; field_simp; ring
    rw [c1, c4, hq]
    simp [Real.sqrt_sq he.le]
    field_simp; ring
  · intro r hr
    have : 0 < ε ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h3 := (hasDerivAt_G this).sub (((hasDerivAt_pow 3 r).div_const 3).const_mul (x / ρ))
    convert h3 using 1
    simp; ring
  · intro r hr
    have : x * r / ρ ≤ Real.sqrt (ε ^ 2 - r ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [key r hr.1]
      have : 2 * r ^ 2 / ρ ^ 2 ≤ ε ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : r ^ 2 ≤ r₀ ^ 2 := by have := hr.1; have := hr.2; gcongr
        linarith
      linarith
    linarith
  · intro r hr; exact vol r hr.1 (hr.2.trans hr1)
  · intro r h0 hr
    rcases lt_or_ge r ε with h | h
    · rw [vol r h0 h, ENNReal.ofReal_eq_zero, sub_nonpos]
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [key r h0]
      have : ε ^ 2 ≤ 2 * r ^ 2 / ρ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : r₀ ^ 2 ≤ r ^ 2 := by gcongr
        linarith
      linarith
    · have : {t : ℝ | (t, r) ∈ cutR x ρ (σ * x) ε} = ∅ := by
        ext t
        simp only [cutR, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_lt]
        intro _; nlinarith [sq_nonneg (t - σ * x)]
      simp [this]

/-! ### The cell in cylindrical coordinates -/

variable (m : V3) (b : OrthonormalBasis (Fin 3) ℝ V3)

theorem cyl_dist_sq (p q : ℝ × ℂ) :
    dist (cylMap m b p) (cylMap m b q) ^ 2 = (p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2 := by
  have e : cylMap m b p - cylMap m b q =
      (p.1 - q.1) • b 0 + (p.2 - q.2).re • b 1 + (p.2 - q.2).im • b 2 := by
    simp only [cylMap, Complex.sub_re, Complex.sub_im]; module
  rw [dist_eq_norm, e, ← real_inner_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, b.inner_eq_ite]
  simp
  ring

theorem cyl_inj : Function.Injective (cylMap m b) := by
  intro p q h
  have := cyl_dist_sq m b p q
  rw [h, dist_self] at this
  have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg ‖p.2 - q.2‖]
  have h2 : ‖p.2 - q.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg ‖p.2 - q.2‖]
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h1))
    (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h2)))

theorem cyl_surj (y : V3) : ∃ p, cylMap m b p = y := by
  refine ⟨(b.repr (y - m) 0, ⟨b.repr (y - m) 1, b.repr (y - m) 2⟩), ?_⟩
  have := b.sum_repr (y - m)
  rw [Fin.sum_univ_three] at this
  simp only [cylMap]
  rw [add_assoc, add_assoc, ← add_assoc (_ • b 0), this]; abel

theorem cyl_cont : Continuous (cylMap m b) := by unfold cylMap; fun_prop

theorem cyl_vol (h : CylPreserving) (E : Set V3) : volume E = volume (cylMap m b ⁻¹' E) :=
  ((h m b).measure_preimage_emb ((cyl_cont m b).measurableEmbedding (cyl_inj m b)) E).symm

theorem cyl_comb (x s a c : ℝ) (ω : ℂ) :
    cylMap m b (s, ω) + (a • (cylMap m b (-x, 0) - cylMap m b (s, ω)) +
      c • (cylMap m b (x, 0) - cylMap m b (s, ω))) =
    cylMap m b (x * (c - a) + (1 - a - c) * s, ((1 - a - c : ℝ) : ℂ) * ω) := by
  simp only [cylMap, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.zero_re,
    Complex.zero_im]
  module

/-- the free directions around the bond -/
def dirs (S : Finset V3) (ρ : ℝ) : Set ℝ :=
  {η | η ∈ Set.Ioc (-Real.pi) Real.pi ∧
    cylMap m b (0, (ρ : ℂ) * (Real.cos η + Real.sin η * Complex.I)) ∈ Kset S}

theorem dirs_meas (S : Finset V3) (ρ : ℝ) : MeasurableSet (dirs m b S ρ) := by
  have hK : IsClosed (Kset S) := by
    have : Kset S = ⋂ w ∈ S, {y | Real.sqrt 2 ≤ dist y w} := by ext; simp [Kset]
    rw [this]
    exact isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop)
  have hc : Continuous fun η : ℝ =>
      cylMap m b (0, (ρ : ℂ) * (Real.cos η + Real.sin η * Complex.I)) :=
    (cyl_cont m b).comp (by fun_prop)
  exact measurableSet_Ioc.inter (hK.preimage hc).measurableSet

theorem mem_join_iff (S : Finset V3) {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ)
    (hq : ρ ^ 2 = 2 - x ^ 2) (t : ℝ × ℂ) :
    cylMap m b t ∈ joinCell S {cylMap m b (-x, 0), cylMap m b (x, 0)} ↔
      (t.1, ‖t.2‖) ∈ coneR x ρ ∧ Complex.arg t.2 ∈ dirs m b S ρ := by
  have hAC : cylMap m b (-x, 0) ≠ cylMap m b (x, 0) := by
    intro h
    have := congrArg Prod.fst (cyl_inj m b h)
    simp only at this; linarith
  have s2 : (0:ℝ) ≤ Real.sqrt 2 := by positivity
  have q2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have polar : ∀ ω : ℂ, (‖ω‖ : ℂ) * (Real.cos (Complex.arg ω) + Real.sin (Complex.arg ω) * Complex.I)
      = ω := by
    intro ω
    rw [Complex.ofReal_cos, Complex.ofReal_sin]; exact Complex.norm_mul_cos_add_sin_mul_I ω
  constructor
  · rintro ⟨y, ⟨hyK, hy⟩, -, c, hc, hsum, hz⟩
    obtain ⟨⟨s, ω⟩, rfl⟩ := cyl_surj m b y
    rw [Finset.sum_pair hAC] at hsum hz
    have ha := hc _ (Finset.mem_insert_self _ _)
    have hb := hc _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have d1 := cyl_dist_sq m b (s, ω) (-x, 0)
    have d2 := cyl_dist_sq m b (s, ω) (x, 0)
    rw [hy _ (Finset.mem_insert_self _ _), q2] at d1
    rw [hy _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), q2] at d2
    simp only [sub_zero] at d1 d2
    have hs : s = 0 := by
      have : x * s = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hx.ne'
    subst hs
    have hω : ‖ω‖ = ρ := by
      have : ‖ω‖ ^ 2 = ρ ^ 2 := by linarith
      exact (pow_left_inj₀ (norm_nonneg _) hρ.le (by norm_num)).1 this
    rw [cyl_comb] at hz
    generalize c (cylMap m b (-x, 0)) = a at *
    generalize c (cylMap m b (x, 0)) = d at *
    have ht := cyl_inj m b hz
    have hl : 0 < 1 - a - d := by linarith
    subst ht
    have hn : ‖((1 - a - d : ℝ) : ℂ) * ω‖ = (1 - a - d) * ρ := by
      rw [norm_mul, hω, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
    refine ⟨⟨by simp only [hn]; positivity, ?_⟩, Complex.arg_mem_Ioc _, ?_⟩
    · simp only [hn]
      rw [mul_div_assoc, div_self hρ.ne', mul_one, mul_zero, add_zero, abs_mul, abs_of_pos hx]
      refine mul_lt_mul_of_pos_left ?_ hx
      rw [abs_lt]; constructor <;> linarith
    · rw [Complex.arg_ofReal_mul hl, ← hω, polar]; exact hyK
  · obtain ⟨t, ζ⟩ := t
    rintro ⟨⟨h0, ht⟩, -, hK⟩
    simp only at h0 ht hK
    set ω : ℂ := (ρ : ℂ) * (Real.cos (Complex.arg ζ) + Real.sin (Complex.arg ζ) * Complex.I) with hωd
    have hω : ‖ω‖ = ρ := by
      have := Complex.norm_polarCoord_symm (ρ, Complex.arg ζ)
      rw [Complex.polarCoord_symm_apply, abs_of_pos hρ] at this
      exact this
    have hω0 : ω ≠ 0 := by rw [← norm_pos_iff, hω]; exact hρ
    have dA : dist (cylMap m b (0, ω)) (cylMap m b (-x, 0)) = Real.sqrt 2 := by
      refine (pow_left_inj₀ dist_nonneg s2 (by norm_num : (2:ℕ) ≠ 0)).1 ?_
      rw [cyl_dist_sq, q2]; simp only [sub_zero, hω]; linarith
    have dC : dist (cylMap m b (0, ω)) (cylMap m b (x, 0)) = Real.sqrt 2 := by
      refine (pow_left_inj₀ dist_nonneg s2 (by norm_num : (2:ℕ) ≠ 0)).1 ?_
      rw [cyl_dist_sq, q2]; simp only [sub_zero, hω]; linarith
    have hl0 : 0 < ‖ζ‖ / ρ := div_pos h0 hρ
    have htx := abs_lt.1 (show |t / x| < 1 - ‖ζ‖ / ρ by
      rw [abs_div, abs_of_pos hx, div_lt_iff₀ hx]; linarith)
    refine ⟨cylMap m b (0, ω), ⟨hK, ?_⟩, ?_,
      fun w => if w = cylMap m b (-x, 0) then (1 - ‖ζ‖ / ρ - t / x) / 2
        else (1 - ‖ζ‖ / ρ + t / x) / 2, ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact dA
      · rw [Finset.mem_singleton.1 hw]; exact dC
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      set g' : V3 → ℝ := fun w => if h : w ∈ ({cylMap m b (-x, 0), cylMap m b (x, 0)} : Finset V3)
        then g ⟨w, h⟩ else 0 with hg'
      have gg : ∀ i, g i = g' i := by intro i; simp only [hg', i.2, dite_eq_left]
      simp_rw [gg] at hg ⊢
      rw [Finset.sum_coe_sort _ (fun w => g' w • (w - cylMap m b (0, ω))),
        Finset.sum_pair hAC] at hg
      have h1 := cyl_comb m b x 0 (g' (cylMap m b (-x, 0))) (g' (cylMap m b (x, 0))) ω
      rw [hg, add_zero] at h1
      have h2 := cyl_inj m b h1
      have h3 := congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      simp only [mul_zero, add_zero] at h3 h4
      have h5 : g' (cylMap m b (x, 0)) - g' (cylMap m b (-x, 0)) = 0 :=
        (mul_eq_zero.1 h3.symm).resolve_left hx.ne'
      have h6 : (1 - g' (cylMap m b (-x, 0)) - g' (cylMap m b (x, 0)) : ℝ) = 1 := by
        have : ((1 - g' (cylMap m b (-x, 0)) - g' (cylMap m b (x, 0)) : ℝ) : ℂ) = 1 :=
          mul_right_cancel₀ hω0 (by rw [one_mul]; exact h4.symm)
        exact_mod_cast this
      rintro ⟨w, hw⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only; linarith
      · simp only [Finset.mem_singleton.1 hw]; linarith
    · intro w _
      simp only; split_ifs <;> linarith [htx.1, htx.2]
    · rw [Finset.sum_pair hAC, ite_eq_left rfl, ite_eq_right hAC.symm]; linarith
    · rw [Finset.sum_pair hAC]
      beta_reduce
      rw [ite_eq_left rfl, ite_eq_right hAC.symm, cyl_comb]
      congr 1
      refine Prod.ext ?_ ?_
      · simp only; field_simp; ring
      · simp only
        rw [show 1 - (1 - ‖ζ‖ / ρ - t / x) / 2 - (1 - ‖ζ‖ / ρ + t / x) / 2 = ‖ζ‖ / ρ by ring, hωd]
        conv_lhs => rw [← polar ζ]
        have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
        push_cast
        field_simp

theorem bond_exists_frame {A C : V3} (h : A ≠ C) : ∃ b : OrthonormalBasis (Fin 3) ℝ V3,
    A = cylMap (midpoint ℝ A C) b (-(dist A C / 2), 0) ∧
    C = cylMap (midpoint ℝ A C) b (dist A C / 2, 0) := by
  have hd : dist A C ≠ 0 := dist_ne_zero.2 h
  have hu : ‖(dist A C)⁻¹ • (C - A)‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, dist_comm C A, norm_inv, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      inv_mul_cancel₀ hd]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := V3)
    (ι := Fin 3) (by simp) (v := fun _ => (dist A C)⁻¹ • (C - A)) (s := {0}) (by
      constructor
      · intro i; exact hu
      · intro i j hij; exact absurd (Subsingleton.elim i j) hij)
  have hb0 := hb 0 rfl
  refine ⟨b, ?_, ?_⟩
  · simp only [cylMap, hb0, smul_smul, neg_mul, Complex.zero_re, Complex.zero_im, zero_smul,
      add_zero, midpoint_eq_smul_add, invOf_eq_inv]
    rw [show dist A C / 2 * (dist A C)⁻¹ = 1 / 2 by field_simp]
    module
  · simp only [cylMap, hb0, smul_smul, Complex.zero_re, Complex.zero_im, zero_smul,
      add_zero, midpoint_eq_smul_add, invOf_eq_inv]
    rw [show dist A C / 2 * (dist A C)⁻¹ = 1 / 2 by field_simp]
    module

theorem bondCell : CylPreserving → CylWedge → BondCell := by
  intro hP _ S A C _ _ h2 h8
  have hne : A ≠ C := by intro h; rw [h, dist_self] at h2; linarith
  obtain ⟨b, eA, eC⟩ := bond_exists_frame hne
  set x := dist A C / 2 with hxd
  set m := midpoint ℝ A C with hmd
  have hx : 0 < x := by linarith
  have hx2 : x < Real.sqrt 2 := by linarith
  have q2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 - x ^ 2 := by nlinarith
  set ρ := Real.sqrt (2 - x ^ 2) with hρd
  have hρ : 0 < ρ := Real.sqrt_pos.2 hpos
  have hq : ρ ^ 2 = 2 - x ^ 2 := Real.sq_sqrt hpos.le
  have em : m = cylMap m b (0, 0) := by simp [cylMap]
  have hI := dirs_meas m b S ρ
  have hsub : dirs m b S ρ ⊆ Set.Ioc (-Real.pi) Real.pi := fun _ h => h.1
  have hfin : volume (dirs m b S ρ) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono hsub)
  have hγ := ENNReal.ofReal_toReal hfin
  set γ := (volume (dirs m b S ρ)).toReal with hγd
  have hγ0 : 0 ≤ γ := ENNReal.toReal_nonneg
  have hmem : ∀ t, cylMap m b t ∈ joinCell S {A, C} ↔
      (t.1, ‖t.2‖) ∈ coneR x ρ ∧ Complex.arg t.2 ∈ dirs m b S ρ := by
    intro t
    have := mem_join_iff m b S hx hρ hq t
    rwa [← eA, ← eC] at this
  have cut : ∀ (P : V3) (a ε : ℝ), P = cylMap m b (a, 0) → 0 < ε →
      volume (joinCell S {A, C} ∩ Metric.ball P ε) =
        volume {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ cutR x ρ a ε ∧ Complex.arg t.2 ∈ dirs m b S ρ} := by
    intro P a ε hP' he
    rw [cyl_vol m b hP]
    congr 1
    ext t
    have hd := cyl_dist_sq m b t (a, 0)
    rw [← hP', sub_zero] at hd
    have : dist (cylMap m b t) P < ε ↔ (t.1 - a) ^ 2 + ‖t.2‖ ^ 2 < ε ^ 2 := by
      rw [← hd]; exact (pow_lt_pow_iff_left₀ dist_nonneg he.le (by norm_num)).symm
    simp only [Set.mem_preimage, Set.mem_inter_iff, hmem, Metric.mem_ball, this, cutR,
      Set.mem_ofPred_eq]
    tauto
  refine ⟨γ, hγ0, ?_, min x ρ / 2, by positivity, ?_⟩
  · rw [cyl_vol m b hP, show cylMap m b ⁻¹' joinCell S {A, C} =
      {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ coneR x ρ ∧ Complex.arg t.2 ∈ dirs m b S ρ} from
        Set.ext hmem, cone_vol hx hρ hI hsub, ← hγ, ← ENNReal.ofReal_mul (by positivity), hq]
    congr 1; ring
  · intro ε he hε
    have e1 : ε < x / 2 := by linarith [min_le_left x ρ]
    have e2 : ε < ρ / 2 := by linarith [min_le_right x ρ]
    have h1 : 0 ≤ (1 - x / Real.sqrt 2) * (ε ^ 3 / 3) := by
      have : x / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).2 hx2
      have : 0 ≤ 1 - x / Real.sqrt 2 := by linarith
      positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [cut A (-1 * x) ε (by rw [neg_one_mul]; exact eA) he,
        tip_vol (Or.inl rfl) hx hρ hq he (by linarith) (by linarith) hI hsub, ← hγ,
        ← ENNReal.ofReal_mul h1]
      congr 1; ring
    · rw [cut C (1 * x) ε (by rw [one_mul]; exact eC) he,
        tip_vol (Or.inr rfl) hx hρ hq he (by linarith) (by linarith) hI hsub, ← hγ,
        ← ENNReal.ofReal_mul h1]
      congr 1; ring
    · rw [cut m 0 ε em he, mid_vol hx hρ he e1 e2 hI hsub, ← hγ,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

end
end KeplerHand.Vol
