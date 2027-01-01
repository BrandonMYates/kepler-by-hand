module

public import KeplerHand.VolSector.FlatCalc
public import KeplerHand.VolSector.FlatNum

@[expose] public section

/- Paper (Ch 23, Lemma (concave)): `EE_left_*`, `EE_right_*` = "The right side is then negative on both squares";
`ends_left`, `ends_right` = "By concavity in the angle, `G₀` is at least its smallest value at endpoints", also for `G₀ - j t`;
`ww_le` = the bound on `w/x`; `g₀Concave` = the second claim; `ttConvex` = "`t` is convex in each" (Section 5).
The first claim as printed: `lemma_concave` in `Lemma.lean`. -/

/-! Lemma (concave): the signs, and the two ways it is used. -/
namespace KeplerHand.Vol

/-- `α = k₁ - m P` -/
noncomputable def al : ℝ := k₁ - mm * 2.52

theorem mm_bd : 0.1244567 < mm ∧ mm < 0.1244568 := by
  have := k₂_bd; unfold mm; constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
theorem al_bd : 0.97498 < al ∧ al < 0.97500 := by
  have := k₁_bd; have := mm_bd; unfold al; constructor <;> linarith
theorem cc2 : cc 2 = al + mm * 2 := by
  unfold cc al; rw [max_eq_left (by norm_num)]; ring
theorem cc2_bd : 1.22390 < cc 2 ∧ cc 2 < 1.22391 := by
  have := k₁_bd; have := mm_bd; unfold cc; rw [max_eq_left (by norm_num)]
  constructor <;> linarith
theorem cc_left {z : ℝ} (h : z ≤ 2.52) : cc z = al + mm * z := by
  unfold cc al; rw [max_eq_left (by linarith)]; ring
theorem cc_right {z : ℝ} (h : 2.52 ≤ z) : cc z = k₁ + 0 * z := by
  unfold cc; rw [max_eq_right (by linarith)]; ring

theorem G₀_left (x : ℝ) {z : ℝ} (h : z ≤ 2.52) : G₀ x z = GG al mm (cc x) (cc 2) x z := by
  unfold G₀ GG; rw [cc_left h]
theorem G₀_right (x : ℝ) {z : ℝ} (h : 2.52 ≤ z) : G₀ x z = GG k₁ 0 (cc x) (cc 2) x z := by
  unfold G₀ GG; rw [cc_right h]

theorem tt_nonneg {x z : ℝ} (hz : 0 ≤ z) : 0 ≤ tt x z :=
  mul_nonneg (by norm_num) (Real.arctan_nonneg.2 (div_nonneg hz (Real.sqrt_nonneg _)))
theorem tt_lt_pi (x z : ℝ) : tt x z < Real.pi := by
  unfold tt; linarith [Real.arctan_lt_pi_div_two (z / hh x z)]

theorem hh_anti {x z x' z' : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ x') (h2 : 0 ≤ z) (h3 : z ≤ z') :
    hh x' z' ≤ hh x z := Real.sqrt_le_sqrt (by nlinarith)

/-- `t` increases in both lengths -/
theorem tt_mono {x z x' z' : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ x') (h2 : 0 ≤ z) (h3 : z ≤ z')
    (h : x' ^ 2 + z' ^ 2 < 16) : tt x z ≤ tt x' z' := by
  unfold tt
  have := hh_pos h
  have := hh_anti h0 h1 h2 h3
  have := h2.trans h3
  gcongr

theorem tR : tt 2.52 2.651 < 2.174 := by
  have := Ex.pos (e := .sub (.rat 2174 1000) (Ex.ttE (.rat 252 100) (.rat 2651 1000)))
    (by decide +kernel)
  simp only [Ex.den, Ex.ttE_den] at this
  norm_num at this ⊢; linarith
theorem tRR : tt 2.651 2.651 < 2.174 := by
  have := Ex.pos (e := .sub (.rat 2174 1000) (Ex.ttE (.rat 2651 1000) (.rat 2651 1000)))
    (by decide +kernel)
  simp only [Ex.den, Ex.ttE_den] at this
  norm_num at this ⊢; linarith

theorem EE_left {x z : ℝ} (hz : 0 < z) (h16 : 0 < 16 - z ^ 2) :
    EE al mm (cc 2) x z = -1 / 3 + 2 * al * (16 * z - 16 - z ^ 2) / (z * (16 - z ^ 2) ^ 2)
      + mm * tt z x / (x * hh x z) - 2 * mm / (16 - z ^ 2) := by
  unfold EE; rw [cc2]
  generalize mm * tt z x / (x * hh x z) = Q
  field_simp; ring
theorem EE_right {x z : ℝ} (hz : 0 < z) (h16 : 0 < 16 - z ^ 2) :
    EE k₁ 0 (cc 2) x z = -1 / 3 + (32 * cc 2 * z - 2 * k₁ * (16 + z ^ 2)) / (z * (16 - z ^ 2) ^ 2) := by
  unfold EE; field_simp; ring

theorem gl {z : ℝ} (h1 : 2 ≤ z) (h2 : z ≤ 2.52) :
    2 * al * (16 * z - 16 - z ^ 2) / (z * (16 - z ^ 2) ^ 2) ≤ 0.14936 := by
  have h16 : 0 < 16 - z ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have a := al_bd
  have b : 0 < 16 * z - 16 - z ^ 2 := by nlinarith
  have : 2 * al * (16 * z - 16 - z ^ 2) ≤ 1.95 * (16 * z - 16 - z ^ 2) := by nlinarith
  refine this.trans ?_
  have e : ∃ y, z = 2.52 - y ∧ 0 ≤ y ∧ y ≤ 0.52 := ⟨2.52 - z, by ring, by linarith, by linarith⟩
  obtain ⟨y, rfl, y0, y1⟩ := e
  nlinarith [mul_nonneg y0 (sub_nonneg.2 y1), mul_nonneg (mul_nonneg y0 y0) (sub_nonneg.2 y1),
    pow_nonneg y0 2, pow_nonneg y0 3, pow_nonneg y0 4, pow_nonneg y0 5,
    mul_nonneg (pow_nonneg y0 3) (sub_nonneg.2 y1), mul_nonneg (pow_nonneg y0 4) (sub_nonneg.2 y1)]

theorem vl {x z H T : ℝ} (hx : 2 ≤ x) (hH : 0 < H) (hh' : H ≤ hh x z) (hT : tt z x ≤ T) (hT0 : 0 ≤ T) :
    mm * tt z x / (x * hh x z) ≤ 0.1244568 * T / (2 * H) := by
  have := mm_bd
  have t0 : 0 ≤ tt z x := tt_nonneg (by linarith)
  have hp : 0 < hh x z := hH.trans_le hh'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : mm * tt z x ≤ 0.1244568 * T := by nlinarith
  have h2 : 2 * H ≤ x * hh x z := by nlinarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ mm) t0]

theorem el {z : ℝ} (h1 : 2 ≤ z) (h2 : z ≤ 2.52) : 0.0207 ≤ 2 * mm / (16 - z ^ 2) := by
  rw [le_div_iff₀ (by nlinarith)]; have := mm_bd; nlinarith

theorem EE_left_big {x z : ℝ} (hx : 2 ≤ x) (hx2 : x ^ 2 ≤ 8) (h1 : 2 ≤ z) (h2 : z ≤ 2.52) :
    EE al mm (cc 2) x z ≤ 0 := by
  rw [EE_left (by linarith) (by nlinarith)]
  have := gl h1 h2; have := el h1 h2
  have h : (1.284 : ℝ) ≤ hh x z := Real.le_sqrt_of_sq_le (by nlinarith)
  have := vl hx (by norm_num) h (tt_lt_pi z x).le Real.pi_pos.le
  have := Real.pi_lt_d4
  have : 0.1244568 * Real.pi / (2 * 1.284) ≤ 0.1523 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

theorem EE_left_small {x z : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 2.651) (h1 : 2 ≤ z) (h2 : z ≤ 2.52) :
    EE al mm (cc 2) x z ≤ -1 / 12 := by
  rw [EE_left (by linarith) (by nlinarith)]
  have := gl h1 h2; have := el h1 h2
  have h : (1.614 : ℝ) ≤ hh x z := Real.le_sqrt_of_sq_le (by nlinarith)
  have ht : tt z x ≤ 2.174 := (tt_mono (by linarith) h2 (by linarith) hx2 (by norm_num)).trans tR.le
  have := vl hx (by norm_num) h ht (by norm_num)
  norm_num at this ⊢; linarith

theorem EE_right_big {x z : ℝ} (h1 : 2.52 ≤ z) (h2 : z ^ 2 ≤ 8) :
    EE k₁ 0 (cc 2) x z ≤ 0 := by
  have hz : 0 < z := by linarith
  have h16 : 0 < 16 - z ^ 2 := by linarith
  rw [EE_right hz h16]
  suffices h : (32 * cc 2 * z - 2 * k₁ * (16 + z ^ 2)) / (z * (16 - z ^ 2) ^ 2) ≤ 1 / 3 by linarith
  rw [div_le_iff₀ (by positivity)]
  have := k₁_bd; have := cc2_bd
  have a1 : 32 * cc 2 * z ≤ 39.17 * z := by nlinarith
  have a2 : 2.577 * (16 + z ^ 2) ≤ 2 * k₁ * (16 + z ^ 2) := by nlinarith
  have hz3 : z ≤ 2.83 := by nlinarith
  have : 64 ≤ (16 - z ^ 2) ^ 2 := by nlinarith
  nlinarith

theorem EE_right_small {x z : ℝ} (h1 : 2.52 ≤ z) (h2 : z ≤ 2.651) :
    EE k₁ 0 (cc 2) x z ≤ -1 / 12 := by
  have hz : 0 < z := by linarith
  have h16 : 0 < 16 - z ^ 2 := by nlinarith
  rw [EE_right hz h16]
  suffices h : (32 * cc 2 * z - 2 * k₁ * (16 + z ^ 2)) / (z * (16 - z ^ 2) ^ 2) ≤ 1 / 4 by linarith
  rw [div_le_iff₀ (by positivity)]
  have := k₁_bd; have := cc2_bd
  have a1 : 32 * cc 2 * z ≤ 39.17 * z := by nlinarith
  have a2 : 2.577 * (16 + z ^ 2) ≤ 2 * k₁ * (16 + z ^ 2) := by nlinarith
  have : 8.97 ≤ 16 - z ^ 2 := by nlinarith
  have : 80.4 ≤ (16 - z ^ 2) ^ 2 := by nlinarith
  nlinarith

/-! ### Minimum at the ends -/

/-- If `f' = w/h` with `h > 0` and `w` antitone, then `f` is smallest at an end. -/
theorem min_ends {f w h : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt f (w z / h z) z) (hp : ∀ z ∈ Set.Icc a b, 0 < h z)
    (hw : AntitoneOn w (Set.Icc a b)) {z : ℝ} (hz : z ∈ Set.Icc a b) : min (f a) (f b) ≤ f z := by
  rcases le_total 0 (w z) with h0 | h0
  · have : MonotoneOn f (Set.Icc a z) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a z)
        (fun y hy => (hd y ⟨hy.1, hy.2.trans hz.2⟩).continuousAt.continuousWithinAt)
        (f' := fun y => w y / h y) (fun y hy => ?_) (fun y hy => ?_) <;> rw [interior_Icc] at hy
      · exact (hd y ⟨hy.1.le, hy.2.le.trans hz.2⟩).hasDerivWithinAt
      · have hy' : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2.le.trans hz.2⟩
        exact div_nonneg (h0.trans (hw hy' hz hy.2.le)) (hp y hy').le
    exact (min_le_left _ _).trans (this ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩ hz.1)
  · have : AntitoneOn f (Set.Icc z b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z b)
        (fun y hy => (hd y ⟨hz.1.trans hy.1, hy.2⟩).continuousAt.continuousWithinAt)
        (f' := fun y => w y / h y) (fun y hy => ?_) (fun y hy => ?_) <;> rw [interior_Icc] at hy
      · exact (hd y ⟨hz.1.trans hy.1.le, hy.2.le⟩).hasDerivWithinAt
      · have hy' : y ∈ Set.Icc a b := ⟨hz.1.trans hy.1.le, hy.2.le⟩
        exact div_nonpos_of_nonpos_of_nonneg ((hw hz hy' hy.1.le).trans h0) (hp y hy').le
    exact (min_le_right _ _).trans (this ⟨le_rfl, hz.2⟩ ⟨hz.2, le_rfl⟩ hz.2)

theorem ww_anti {A B Cx x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : x ^ 2 + b ^ 2 < 16)
    (hE : ∀ z ∈ Set.Icc a b, EE A B (cc 2) x z ≤ 0) :
    AntitoneOn (ww A B Cx (cc 2) x) (Set.Icc a b) := by
  have hlt : ∀ z ∈ Set.Icc a b, x ^ 2 + z ^ 2 < 16 := fun z hz => by
    nlinarith [hz.1, hz.2]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun y hy => (hasDeriv_ww A B Cx (cc 2) (hlt y hy) hx (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => (hasDeriv_ww A B Cx (cc 2) (hlt y (interior_subset hy)) hx
      (ha.trans_le (interior_subset hy).1)).hasDerivWithinAt) (fun y hy => ?_)
  have hy := interior_subset hy
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx.le (ha.trans_le hy.1).le) (hE y hy)

/-- `G₀ - j t` along one side of `P` -/
theorem GG_ends {A B Cx x a b j : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : x ^ 2 + b ^ 2 < 16)
    (hE : ∀ z ∈ Set.Icc a b, EE A B (cc 2) x z ≤ 0) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    min (GG A B Cx (cc 2) x a - j * tt x a) (GG A B Cx (cc 2) x b - j * tt x b) ≤
      GG A B Cx (cc 2) x z - j * tt x z := by
  have hlt : ∀ z ∈ Set.Icc a b, x ^ 2 + z ^ 2 < 16 := fun z hz => by
    nlinarith [hz.1, hz.2]
  refine min_ends (f := fun z => GG A B Cx (cc 2) x z - j * tt x z)
    (w := fun z => ww A B Cx (cc 2) x z - 2 * j) (h := fun z => hh x z) (fun y hy => ?_)
    (fun y hy => hh_pos (hlt y hy)) (fun y hy y' hy' h => ?_) hz
  · refine ((hasDeriv_GG A B Cx (cc 2) (hlt y hy) hx (ha.trans_le hy.1)).sub
      ((hasDeriv_tt (hlt y hy) hx).const_mul j)).congr_deriv ?_
    ring
  · exact sub_le_sub_right (ww_anti hx ha hb hE hy hy' h) _

/-- `z` on the left of `P` -/
theorem ends_left {x a b j z : ℝ} (hx : 2 ≤ x) (hx2 : x ^ 2 ≤ 8) (ha : 2 ≤ a) (hb : b ≤ 2.52)
    (hz : z ∈ Set.Icc a b) :
    min (G₀ x a - j * tt x a) (G₀ x b - j * tt x b) ≤ G₀ x z - j * tt x z := by
  have hab := hz.1.trans hz.2
  rw [G₀_left x (hab.trans hb), G₀_left x hb, G₀_left x (hz.2.trans hb)]
  exact GG_ends (by linarith) (by linarith) (by nlinarith)
    (fun y hy => EE_left_big hx hx2 (ha.trans hy.1) (hy.2.trans hb)) hz
/-- `z` on the right of `P` -/
theorem ends_right {x a b j z : ℝ} (hx : 2 ≤ x) (ha : 2.52 ≤ a) (hb : b ^ 2 ≤ 8)
    (hxb : x ^ 2 + b ^ 2 < 16) (hz : z ∈ Set.Icc a b) :
    min (G₀ x a - j * tt x a) (G₀ x b - j * tt x b) ≤ G₀ x z - j * tt x z := by
  have hab := hz.1.trans hz.2
  rw [G₀_right x ha, G₀_right x (ha.trans hab), G₀_right x (ha.trans hz.1)]
  exact GG_ends (by linarith) (by linarith) hxb
    (fun y hy => EE_right_big (ha.trans hy.1) (by nlinarith [hy.1, hy.2])) hz

/-! ### Concavity in the length on the small square -/

theorem ww_le {A B x z : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 2.651) (h1 : 2 ≤ z) (h2 : z ≤ 2.651)
    (hB : 0 ≤ B) (hc : cc 2 ≤ A + B * z) (hC : k₁ / 2.651 * x ≤ cc x) :
    ww A B (cc x) (cc 2) x z ≤ x * (hh x z ^ 2 / 12) := by
  have h16 : 0 < 16 - z ^ 2 := by nlinarith
  have hs := hh_sq (x := x) (z := z) (by nlinarith)
  have c := cc2_bd; have k := k₁_bd
  have t0 : 0 ≤ B * hh x z * tt z x := mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _))
    (tt_nonneg (by linarith))
  have a1 : 2 * x * z * cc 2 / (16 - z ^ 2) ≤ 2 * x * z * (A + B * z) / (16 - z ^ 2) := by
    gcongr
  have a2 : 16 * x * cc 2 / (16 - z ^ 2) - 2 * x * z * cc 2 / (16 - z ^ 2)
      ≤ x * (cc 2 + 0.362 * (z - 2)) := by
    rw [← sub_div, div_le_iff₀ h16]
    have : cc 2 * z ≤ 0.362 * (16 - z ^ 2) := by nlinarith
    have : cc 2 * z * (z - 2) ≤ 0.362 * (16 - z ^ 2) * (z - 2) :=
      mul_le_mul_of_nonneg_right this (by linarith)
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ x)
    nlinarith
  have a3 : (0.48607 : ℝ) ≤ k₁ / 2.651 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have a4 : 0.48607 * x ≤ cc x := (mul_le_mul_of_nonneg_right a3 (by linarith)).trans hC
  have a5 : 0.252 + 0.362 * (z - 2) ≤ z ^ 2 / 12 := by nlinarith [sq_nonneg (z - 2.172)]
  have a6 := mul_le_mul_of_nonneg_left a5 (by linarith : 0 ≤ x)
  have a7 : x * cc 2 ≤ x * 1.22391 := by nlinarith
  unfold ww; rw [hs]
  nlinarith

theorem cc_ratio {x : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 2.651) : k₁ / 2.651 * x ≤ cc x := by
  have k := k₁_bd; have m := mm_bd
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  rcases le_total x 2.52 with h | h
  · rw [cc_left h]; have := al_bd; nlinarith
  · rw [cc_right h]; nlinarith

theorem concave_of_deriv2 {f g g' : ℝ → ℝ} {a b : ℝ}
    (h1 : ∀ z ∈ Set.Icc a b, HasDerivAt f (g z) z) (h2 : ∀ z ∈ Set.Icc a b, HasDerivAt g (g' z) z)
    (h3 : ∀ z ∈ Set.Icc a b, g' z ≤ 0) : ConcaveOn ℝ (Set.Icc a b) f := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b)
    (fun y hy => (h1 y hy).continuousAt.continuousWithinAt)
    (fun y hy => (h1 y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => (h2 y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => h3 y (interior_subset hy))

theorem GG_two {A B x a b : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 2.651) (ha : 2 ≤ a) (hb : b ≤ 2.651)
    (hB : 0 ≤ B) (hc : ∀ z ∈ Set.Icc a b, cc 2 ≤ A + B * z)
    (hE : ∀ z ∈ Set.Icc a b, EE A B (cc 2) x z ≤ -1 / 12) :
    ∃ g' : ℝ → ℝ, (∀ z ∈ Set.Icc a b,
        HasDerivAt (GG A B (cc x) (cc 2) x) (ww A B (cc x) (cc 2) x z / hh x z) z) ∧
      (∀ z ∈ Set.Icc a b, HasDerivAt (fun z => ww A B (cc x) (cc 2) x z / hh x z) (g' z) z) ∧
      ∀ z ∈ Set.Icc a b, g' z ≤ 0 := by
  have hx0 : 0 < x := by linarith
  have hlt : ∀ z ∈ Set.Icc a b, x ^ 2 + z ^ 2 < 16 := fun z hz => by
    have := ha.trans hz.1; have := hz.2.trans hb; nlinarith
  refine ⟨_,
    (fun z hz => hasDeriv_GG A B (cc x) (cc 2) (hlt z hz) hx0 (by linarith [hz.1])),
    (fun z hz => (hasDeriv_ww A B (cc x) (cc 2) (hlt z hz) hx0 (by linarith [hz.1])).div
      (hasDeriv_hh (hlt z hz)) (hh_pos (hlt z hz)).ne'), (fun z hz => ?_)⟩
  have z2 : 2 ≤ z := ha.trans hz.1
  have hp := hh_pos (hlt z hz)
  have w := ww_le hx hx2 z2 (hz.2.trans hb) hB (hc z hz) (cc_ratio hx hx2)
  have e := hE z hz
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have : x * z * EE A B (cc 2) x z * hh x z - ww A B (cc x) (cc 2) x z * (-z / hh x z)
      = z / hh x z * (x * hh x z ^ 2 * EE A B (cc 2) x z + ww A B (cc x) (cc 2) x z) := by
    field_simp; ring
  rw [this]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ x * hh x z ^ 2)
  linarith

theorem GG_concave {A B x a b : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 2.651) (ha : 2 ≤ a) (hb : b ≤ 2.651)
    (hB : 0 ≤ B) (hc : ∀ z ∈ Set.Icc a b, cc 2 ≤ A + B * z)
    (hE : ∀ z ∈ Set.Icc a b, EE A B (cc 2) x z ≤ -1 / 12) :
    ConcaveOn ℝ (Set.Icc a b) (GG A B (cc x) (cc 2) x) := by
  obtain ⟨g', h1, h2, h3⟩ := GG_two hx hx2 ha hb hB hc hE
  exact concave_of_deriv2 h1 h2 h3
/-- the slope decreases -/
theorem GG_slope {A B x a b : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 2.651) (ha : 2 ≤ a) (hb : b ≤ 2.651)
    (hB : 0 ≤ B) (hc : ∀ z ∈ Set.Icc a b, cc 2 ≤ A + B * z)
    (hE : ∀ z ∈ Set.Icc a b, EE A B (cc 2) x z ≤ -1 / 12) :
    AntitoneOn (fun z => ww A B (cc x) (cc 2) x z / hh x z) (Set.Icc a b) := by
  obtain ⟨g', h1, h2, h3⟩ := GG_two hx hx2 ha hb hB hc hE
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun y hy => (h2 y hy).continuousAt.continuousWithinAt)
    (fun y hy => (h2 y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => h3 y (interior_subset hy))

theorem concave_left {c : ℝ} (h1 : 2 ≤ c) (h2 : c ≤ 2.651) :
    ConcaveOn ℝ (Set.Icc 2 2.52) (G₀ c) := by
  refine (GG_concave (A := al) (B := mm) h1 h2 le_rfl (by norm_num) (by linarith [mm_bd])
    (fun z hz => ?_) (fun z hz => EE_left_small h1 h2 hz.1 hz.2)).congr
    (fun z hz => (G₀_left c hz.2).symm)
  rw [cc2]; nlinarith [mm_bd, hz.1]
theorem concave_right {c : ℝ} (h1 : 2 ≤ c) (h2 : c ≤ 2.651) :
    ConcaveOn ℝ (Set.Icc 2.52 2.651) (G₀ c) := by
  refine (GG_concave (A := k₁) (B := 0) h1 h2 (by norm_num) le_rfl le_rfl
    (fun z hz => ?_) (fun z hz => EE_right_small hz.1 hz.2)).congr
    (fun z hz => (G₀_right c hz.1).symm)
  have := cc2_bd; have := k₁_bd; linarith

theorem g₀Concave : G₀Concave := by
  intro c hc
  have e : (fun x => G₀ x c) = G₀ c := funext fun x => G₀_comm x c
  rw [e]
  exact ⟨concave_left hc.1 hc.2, concave_right hc.1 hc.2, concave_left hc.1 hc.2,
    concave_right hc.1 hc.2⟩

theorem convex_of_mono {f g : ℝ → ℝ} {a b : ℝ}
    (h1 : ∀ z ∈ Set.Icc a b, HasDerivAt f (g z) z) (h2 : MonotoneOn g (Set.Icc a b)) :
    ConvexOn ℝ (Set.Icc a b) f := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc a b)
    (fun y hy => (h1 y hy).continuousAt.continuousWithinAt)
    (fun y hy => (h1 y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy y' hy' h => ?_)
  rw [(h1 y (interior_subset hy)).deriv, (h1 y' (interior_subset hy')).deriv]
  exact h2 (interior_subset hy) (interior_subset hy') h

theorem ttConvex : TtConvex := by
  intro c hc
  have c0 : 0 < c := by linarith [hc.1]
  have hlt : ∀ z ∈ Set.Icc (2:ℝ) 2.651, c ^ 2 + z ^ 2 < 16 := fun z hz => by
    nlinarith [hz.1, hz.2, hc.1, hc.2]
  constructor
  · refine convex_of_mono (fun z hz => hasDeriv_tt (hlt z hz) c0) (fun z hz y hy h => ?_)
    have := hh_pos (hlt y hy)
    have := hh_anti (z := z) (z' := y) c0.le (le_refl c) (by linarith [hz.1]) h
    gcongr
  · refine convex_of_mono (fun z hz => hasDeriv_tt' (hlt z hz) c0) (fun z hz y hy h => ?_)
    have := hh_pos (hlt y hy)
    have := hh_anti (z := z) (z' := y) c0.le (le_refl c) (by linarith [hz.1]) h
    have h16 : 0 < 16 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have : 16 - y ^ 2 ≤ 16 - z ^ 2 := by nlinarith [hz.1]
    have := hy.1
    have z0 : 0 ≤ z := by linarith [hz.1]
    have := (hh_pos (hlt z hz)).le
    rw [div_le_div_iff₀ (mul_pos (hh_pos (hlt z hz)) (by linarith)) (by positivity)]
    gcongr
end KeplerHand.Vol
