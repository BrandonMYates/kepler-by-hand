module

public import KeplerHand.Contracts.HexHHM
public import KeplerHand.CircleCurv
public import KeplerHand.Trig
public import KeplerHand.Numerics

/-! Chapter 8, Section 5, first half: the auxiliary functions `F`, `V`, their concavity, and
"The four cubic tests" with the printed table. -/

@[expose] public section

open Real Set
namespace KeplerHand.HexHHM.S5

/-! ### `F` and `V = F arctan (l / F)` -/

noncomputable def Fd (t X Y : ℝ) : ℝ := √(gramD t X Y)
/-- `l = e + d` with `e = 1 - t`, `d = X - Y` -/
def ll (t X Y : ℝ) : ℝ := 1 - t + (X - Y)
noncomputable def Vd (t X Y : ℝ) : ℝ := Fd t X Y * arctan (ll t X Y / Fd t X Y)

theorem arctan_concave : ConcaveOn ℝ (Ici 0) arctan := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_arctan.continuousOn
    differentiable_arctan.differentiableOn ?_
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  have hx' : 0 < x := hx
  simp only [Real.deriv_arctan]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- "`(u,v) ↦ v arctan (u/v)` on `u ≥ 0`, `v > 0` is concave ... It is increasing in `v`":
hence `f arctan (l/f)` is concave when `f` is concave and `l` affine. -/
theorem persp_concave {s : Set ℝ} {f l : ℝ → ℝ} (hf : ConcaveOn ℝ s f) (h0 : ∀ x ∈ s, 0 < f x)
    (hl0 : ∀ x ∈ s, 0 ≤ l x)
    (hl : ∀ x y a b : ℝ, a + b = 1 → l (a * x + b * y) = a * l x + b * l y) :
    ConcaveOn ℝ s fun x => f x * arctan (l x / f x) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := hf.1 hx hy ha hb hab
  have fx := h0 x hx
  have fy := h0 y hy
  have hc := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at *
  have hw : 0 < a * f x + b * f y := by
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      subst h this; simpa using fy
    · have := mul_pos h fx; have := mul_nonneg hb fy.le; linarith
  have j := arctan_concave.2 (mem_Ici.2 (div_nonneg (hl0 x hx) fx.le))
    (mem_Ici.2 (div_nonneg (hl0 y hy) fy.le))
    (show 0 ≤ a * f x / (a * f x + b * f y) by positivity)
    (show 0 ≤ b * f y / (a * f x + b * f y) by positivity)
    (by rw [← add_div]; exact div_self hw.ne')
  simp only [smul_eq_mul] at j
  have e : a * f x / (a * f x + b * f y) * (l x / f x) + b * f y / (a * f x + b * f y) * (l y / f y)
      = l (a * x + b * y) / (a * f x + b * f y) := by
    rw [hl x y a b hab]; field_simp
  rw [e] at j
  have m := mul_arctan_mono (hl0 _ hz) hw hc
  refine le_trans ?_ m
  have := mul_le_mul_of_nonneg_left j hw.le
  refine le_trans (le_of_eq ?_) this
  field_simp

/-- "`F > .57` by the corners of the enclosing box and separate concavity of `D`" -/
theorem box_D {t X Y : ℝ} (ht : 0.5 ≤ t) (ht' : t ≤ 0.63) (hX : -0.207 ≤ X) (hX' : X ≤ 0.37)
    (hY : -0.207 ≤ Y) (hY' : Y ≤ 0.37) : 0.57 ^ 2 < gramD t X Y := by
  refine lt_of_lt_of_le (b := 0.3259) (by norm_num) ?_
  refine gramBox _ _ _ _ _ _ _ t X Y ht ht' hX hX' hY hY' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (unfold gramD; norm_num)

theorem box_F {t X Y : ℝ} (ht : 0.5 ≤ t) (ht' : t ≤ 0.63) (hX : -0.207 ≤ X) (hX' : X ≤ 0.37)
    (hY : -0.207 ≤ Y) (hY' : Y ≤ 0.37) : 0.57 < Fd t X Y :=
  lt_sqrt_of_sq_lt (box_D ht ht' hX hX' hY hY')

theorem F_concave_t {X Y : ℝ} (hX : -0.207 ≤ X) (hX' : X ≤ 0.37) (hY : -0.207 ≤ Y) (hY' : Y ≤ 0.37) :
    ConcaveOn ℝ (Icc 0.5 0.63) fun t => Fd t X Y :=
  sqrtGramConcave X Y _ (convex_Icc _ _) fun t ht =>
    le_trans (by norm_num) (box_D ht.1 ht.2 hX hX' hY hY').le

theorem F_concave_Y {t X : ℝ} (ht : 0.5 ≤ t) (ht' : t ≤ 0.63) (hX : -0.207 ≤ X) (hX' : X ≤ 0.37) :
    ConcaveOn ℝ (Icc (-0.207) X) fun Y => Fd t X Y := by
  have := sqrtGramConcave t X (Icc (-0.207) X) (convex_Icc _ _) fun Y hY => by
    rw [← gramD_rot]
    exact le_trans (by norm_num) (box_D ht ht' hX hX' hY.1 (hY.2.trans hX')).le
  refine this.congr fun Y _ => ?_
  simp only [Fd, ← gramD_rot Y t X]

/-- along `Y = X`, "where `F² = 1 - t² - 2(1-t) X²`" -/
theorem F_concave_diag {t : ℝ} (ht : 0.5 ≤ t) (ht' : t ≤ 0.63) :
    ConcaveOn ℝ (Icc (-0.106) 0.37) fun X => Fd t X X := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Icc (-0.106 : ℝ) 0.37) hx hy ha hb hab
  have g (u : ℝ) (hu : u ∈ Icc (-0.106 : ℝ) 0.37) : 0 ≤ gramD t u u :=
    le_trans (by norm_num) (box_D ht ht' (by linarith [hu.1]) hu.2 (by linarith [hu.1]) hu.2).le
  have h1 := Real.strictConcaveOn_sqrt.concaveOn.2 (g x hx) (g y hy) ha hb hab
  refine h1.trans (Real.sqrt_le_sqrt ?_)
  simp only [smul_eq_mul]
  have e (u : ℝ) : gramD t u u = 1 - t ^ 2 - 2 * (1 - t) * u ^ 2 := by unfold gramD; ring
  rw [e, e, e]
  have : b = 1 - a := by linarith
  subst this
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)))
    (by linarith : (0:ℝ) ≤ 1 - t)]

/-- along `Y = -.207` -/
theorem F_concave_low {t : ℝ} (ht : 0.5 ≤ t) (ht' : t ≤ 0.63) :
    ConcaveOn ℝ (Icc (-0.106) 0.37) fun X => Fd t X (-0.207) := by
  have := sqrtGramConcave (-0.207) t (Icc (-0.106) 0.37) (convex_Icc _ _) fun X hX => by
    rw [gramD_rot]
    exact le_trans (by norm_num) (box_D ht ht' (by linarith [hX.1]) hX.2 (by norm_num) (by norm_num)).le
  refine this.congr fun X _ => ?_
  simp only [Fd, gramD_rot t X (-0.207)]

theorem V_concave_t {X Y : ℝ} (hX : -0.207 ≤ X) (hX' : X ≤ 0.37) (hY : -0.207 ≤ Y) (hY' : Y ≤ X) :
    ConcaveOn ℝ (Icc 0.5 0.63) fun t => Vd t X Y :=
  persp_concave (l := fun t => ll t X Y) (F_concave_t hX hX' hY (hY'.trans hX'))
    (fun t ht => lt_trans (by norm_num) (box_F ht.1 ht.2 hX hX' hY (hY'.trans hX')))
    (fun t ht => by unfold ll; linarith [ht.2])
    (fun x y a b h => by unfold ll; linear_combination (-(1 + (X - Y))) * h)

theorem V_concave_Y {t X : ℝ} (ht : 0.5 ≤ t) (ht' : t ≤ 0.63) (hX : -0.207 ≤ X) (hX' : X ≤ 0.37) :
    ConcaveOn ℝ (Icc (-0.207) X) fun Y => Vd t X Y :=
  persp_concave (l := fun Y => ll t X Y) (F_concave_Y ht ht' hX hX')
    (fun Y hY => lt_trans (by norm_num) (box_F ht ht' hX hX' hY.1 (hY.2.trans hX')))
    (fun Y hY => by unfold ll; linarith [hY.2])
    (fun x y a b h => by unfold ll; linear_combination (-(1 - t + X)) * h)

theorem V_concave_diag {t : ℝ} (ht : 0.5 ≤ t) (ht' : t ≤ 0.63) :
    ConcaveOn ℝ (Icc (-0.106) 0.37) fun X => Vd t X X :=
  persp_concave (l := fun X => ll t X X) (F_concave_diag ht ht')
    (fun X hX => lt_trans (by norm_num)
      (box_F ht ht' (by linarith [hX.1]) hX.2 (by linarith [hX.1]) hX.2))
    (fun X hX => by unfold ll; linarith)
    (fun x y a b h => by unfold ll; linear_combination (-(1 - t)) * h)

theorem V_concave_low {t : ℝ} (ht : 0.5 ≤ t) (ht' : t ≤ 0.63) :
    ConcaveOn ℝ (Icc (-0.106) 0.37) fun X => Vd t X (-0.207) :=
  persp_concave (l := fun X => ll t X (-0.207)) (F_concave_low ht ht')
    (fun X hX => lt_trans (by norm_num)
      (box_F ht ht' (by linarith [hX.1]) hX.2 (by norm_num) (by norm_num)))
    (fun X hX => by unfold ll; linarith [hX.1])
    (fun x y a b h => by unfold ll; linear_combination (-(1 - t + 0.207)) * h)

/-! ### The printed table: ordinates of the chords -/

theorem table_50_diag : 0.8595 ≤ Fd 0.5 (-0.106) (-0.106) ∧ 0.7830 ≤ Fd 0.5 0.37 0.37 ∧
    0.4528 ≤ Vd 0.5 (-0.106) (-0.106) ∧ 0.4449 ≤ Vd 0.5 0.37 0.37 := by
  unfold Vd Fd ll gramD; refine ⟨?_, ?_, ?_, ?_⟩ <;> num_bound
theorem table_50_low : 0.8472 ≤ Fd 0.5 (-0.106) (-0.207) ∧ 0.7026 ≤ Fd 0.5 0.37 (-0.207) ∧
    0.5227 ≤ Vd 0.5 (-0.106) (-0.207) ∧ 0.6975 ≤ Vd 0.5 0.37 (-0.207) := by
  unfold Vd Fd ll gramD; refine ⟨?_, ?_, ?_, ?_⟩ <;> num_bound
theorem table_63_diag : 0.7712 ≤ Fd 0.63 (-0.106) (-0.106) ∧ 0.7083 ≤ Fd 0.63 0.37 0.37 ∧
    0.3449 ≤ Vd 0.63 (-0.106) (-0.106) ∧ 0.3409 ≤ Vd 0.63 0.37 0.37 := by
  unfold Vd Fd ll gramD; refine ⟨?_, ?_, ?_, ?_⟩ <;> num_bound
theorem table_63_low : 0.7593 ≤ Fd 0.63 (-0.106) (-0.207) ∧ 0.5717 ≤ Fd 0.63 0.37 (-0.207) ∧
    0.4215 ≤ Vd 0.63 (-0.106) (-0.207) ∧ 0.5875 ≤ Vd 0.63 0.37 (-0.207) := by
  unfold Vd Fd ll gramD; refine ⟨?_, ?_, ?_, ?_⟩ <;> num_bound

/-- `D₁ = (1+X)^{2/3}` -/
noncomputable def D1 (X : ℝ) : ℝ := (1 + X) ^ (2 / 3 : ℝ)
/-- the lower chord `D_*`, `X = -.106 + .476 s` -/
noncomputable def Dlow (X : ℝ) : ℝ := 0.9280 + (1.2335 - 0.9280) * ((X + 0.106) / 0.476)
/-- the upper tangent `D^*` -/
noncomputable def Dup (X : ℝ) : ℝ := 1 + 2 * X / 3

theorem chord {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (-0.106) 0.37) f) {l r X : ℝ}
    (hl : l ≤ f (-0.106)) (hr : r ≤ f 0.37) (hX : X ∈ Icc (-0.106 : ℝ) 0.37) :
    l + (r - l) * ((X + 0.106) / 0.476) ≤ f X := by
  obtain ⟨s, hs⟩ : ∃ s, s = (X + 0.106) / 0.476 := ⟨_, rfl⟩
  have h0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith [hX.1]) (by norm_num)
  have h1 : 0 ≤ 1 - s := by rw [hs, sub_nonneg, div_le_one (by norm_num)]; linarith [hX.2]
  have := hf.2 (x := -0.106) (by constructor <;> norm_num) (y := 0.37) (by constructor <;> norm_num)
    h1 h0 (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1 - s) * (-0.106) + s * 0.37 = X by rw [hs]; ring] at this
  rw [← hs]
  nlinarith

theorem Dlow_le {X : ℝ} (hX : X ∈ Icc (-0.106 : ℝ) 0.37) : Dlow X ≤ D1 X := by
  refine chord (f := D1) ?_ ?_ ?_ hX
  · have := (Real.concaveOn_rpow (p := 2/3) (by norm_num) (by norm_num))
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have := this.2 (x := 1 + x) (show 0 ≤ 1 + x by linarith [hx.1]) (y := 1 + y)
      (show 0 ≤ 1 + y by linarith [hy.1]) ha hb hab
    simp only [smul_eq_mul, D1] at *
    rwa [show a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) by linear_combination hab] at this
  · unfold D1
    have h : (0.9280 : ℝ) = ((0.9280 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    num_bound
  · unfold D1
    have h : (1.2335 : ℝ) = ((1.2335 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    num_bound

theorem D1_le {X : ℝ} (hX : -1 < X) : D1 X ≤ Dup X := by
  unfold D1 Dup
  have := rpow_one_add_le_one_add_mul_self (s := X) hX.le (p := 2/3) (by norm_num) (by norm_num)
  linarith

/-- "`D^* - D₁ < .014` by the endpoints" -/
theorem Dup_sub {X : ℝ} (hX : X ∈ Icc (-0.106 : ℝ) 0.37) : Dup X - D1 X < 0.014 := by
  have := Dlow_le hX
  obtain ⟨h1, h2⟩ := hX
  unfold Dlow at this; unfold Dup
  norm_num at this h1 h2 ⊢
  linarith

/-! ### The cubics -/

/-- a cubic with these signs is concave on `[0,1]`, so it is at least the smaller endpoint -/
theorem cubic_ge {c0 c1 c2 c3 m s : ℝ} (h2 : c2 + 3 * c3 ≤ 0) (h3 : 0 ≤ c3) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (e0 : m ≤ c0) (e1 : m ≤ c0 + c1 + c2 + c3) : m ≤ c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 := by
  have k : c2 + c3 * (1 + s) ≤ 0 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (neg_nonneg.2 k),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e0), mul_nonneg h0 (sub_nonneg.2 e1)]

/-- The printed cubic, with `F_*, V_*, D_*, D^*` as arguments. -/
noncomputable def cub (t X Y F V Dl Du : ℝ) : ℝ :=
  2.25 * (1 - X) * (2 + 2 * X - ll t X Y + 2 * V / 3)
    - 2.315 * (2 * (1 - X ^ 2) - (1 + X) * (1 - t)
        - (X - Y) * ((2 * (1 - X) - (1 - t)) / 3 - (1 + X)))
    + 1.178 * (1 - X) * F * Dl - 2.9876 * ((1 - t) - (X - Y)) * Du - 0.009

noncomputable def ch (l r X : ℝ) : ℝ := l + (r - l) * ((X + 0.106) / 0.476)

/-- row `t = 0.5`, `Y = X`: quadratic coefficient below `-0.102`, cubic one positive and below
`0.014`, endpoint floor `0.030` -/
theorem cubic_50_diag {X : ℝ} (hX : X ∈ Icc (-0.106 : ℝ) 0.37) :
    0.030 ≤ cub 0.5 X X (ch 0.8595 0.7830 X) (ch 0.4528 0.4449 X) (Dlow X) (Dup X) := by
  have hq : ((-102780736373/1000000000000 : ℝ) < -0.102) ∧ (0 < (6552316953/500000000000 : ℝ)) ∧ ((6552316953/500000000000 : ℝ) < 0.014) := by norm_num
  have := cubic_ge (c0 := 2585677001/46875000000) (c1 := 195834821147/3000000000000) (c2 := -102780736373/1000000000000) (c3 := 6552316953/500000000000) (m := 0.030)
    (s := (X + 0.106) / 0.476) (by linarith [hq.1, hq.2.2]) hq.2.1.le
    (div_nonneg (by linarith [hX.1]) (by norm_num))
    ((div_le_one (by norm_num)).2 (by linarith [hX.2])) (by norm_num) (by norm_num)
  refine this.trans (le_of_eq ?_)
  unfold cub ch Dlow Dup ll; ring

/-- row `t = 0.5`, `Y = (-0.207)`: quadratic coefficient below `-0.135`, cubic one positive and below
`0.025`, endpoint floor `0.035` -/
theorem cubic_50_low {X : ℝ} (hX : X ∈ Icc (-0.106 : ℝ) 0.37) :
    0.035 ≤ cub 0.5 X (-0.207) (ch 0.8472 0.7026 X) (ch 0.5227 0.6975 X) (Dlow X) (Dup X) := by
  have hq : ((-339804113957/2500000000000 : ℝ) < -0.135) ∧ (0 < (30962909523/1250000000000 : ℝ)) ∧ ((30962909523/1250000000000 : ℝ) < 0.025) := by norm_num
  have := cubic_ge (c0 := 102880474177/937500000000) (c1 := 69096834443/1875000000000) (c2 := -339804113957/2500000000000) (c3 := 30962909523/1250000000000) (m := 0.035)
    (s := (X + 0.106) / 0.476) (by linarith [hq.1, hq.2.2]) hq.2.1.le
    (div_nonneg (by linarith [hX.1]) (by norm_num))
    ((div_le_one (by norm_num)).2 (by linarith [hX.2])) (by norm_num) (by norm_num)
  refine this.trans (le_of_eq ?_)
  unfold cub ch Dlow Dup ll; ring

/-- row `t = 0.63`, `Y = X`: quadratic coefficient below `-0.092`, cubic one positive and below
`0.011`, endpoint floor `0.120` -/
theorem cubic_63_diag {X : ℝ} (hX : X ∈ Icc (-0.106 : ℝ) 0.37) :
    0.120 ≤ cub 0.63 X X (ch 0.7712 0.7083 X) (ch 0.3449 0.3409 X) (Dlow X) (Dup X) := by
  have hq : ((-460515070379/5000000000000 : ℝ) < -0.092) ∧ (0 < (26937303029/2500000000000 : ℝ)) ∧ ((26937303029/2500000000000 : ℝ) < 0.011) := by norm_num
  have := cubic_ge (c0 := 21655370299/117187500000) (c1 := 7875073003/468750000000) (c2 := -460515070379/5000000000000) (c3 := 26937303029/2500000000000) (m := 0.120)
    (s := (X + 0.106) / 0.476) (by linarith [hq.1, hq.2.2]) hq.2.1.le
    (div_nonneg (by linarith [hX.1]) (by norm_num))
    ((div_le_one (by norm_num)).2 (by linarith [hX.2])) (by norm_num) (by norm_num)
  refine this.trans (le_of_eq ?_)
  unfold cub ch Dlow Dup ll; ring

/-- row `t = 0.63`, `Y = (-0.207)`: quadratic coefficient below `-0.109`, cubic one positive and below
`0.033`, endpoint floor `0.125` -/
theorem cubic_63_low {X : ℝ} (hX : X ∈ Icc (-0.106 : ℝ) 0.37) :
    0.125 ≤ cub 0.63 X (-0.207) (ch 0.7593 0.5717 X) (ch 0.4215 0.5875 X) (Dlow X) (Dup X) := by
  have hq : ((-273301999103/2500000000000 : ℝ) < -0.109) ∧ (0 < (20085206869/625000000000 : ℝ)) ∧ ((20085206869/625000000000 : ℝ) < 0.033) := by norm_num
  have := cubic_ge (c0 := 122391311369/468750000000) (c1 := -873159787451/15000000000000) (c2 := -273301999103/2500000000000) (c3 := 20085206869/625000000000) (m := 0.125)
    (s := (X + 0.106) / 0.476) (by linarith [hq.1, hq.2.2]) hq.2.1.le
    (div_nonneg (by linarith [hX.1]) (by norm_num))
    ((div_le_one (by norm_num)).2 (by linarith [hX.2])) (by norm_num) (by norm_num)
  refine this.trans (le_of_eq ?_)
  unfold cub ch Dlow Dup ll; ring


end KeplerHand.HexHHM.S5
