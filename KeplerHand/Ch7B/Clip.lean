module

public import KeplerHand.Ch7B.Defs
public import KeplerHand.Trig
public import KeplerHand.Ch2B.Eleven
public import KeplerHand.CircleCube

/-! Chapter 7, Section 3, "When its coefficient vanishes".

* `Rstar`: the zero-lift expression `R^*(t, X, Y)`.
* `Rstar_deriv`: `F_* (1-X²) ∂_X R^* = N(X, Y, t)`.
* `N_lo`: the bounds `-.331`, `-.180`; `F_lo_neg`, `F_lo_pos`: `F_* > .424, .59, .45`.
* `clip`: clipping costs at most `1.32 (X-.5)` for `t ≤ 0` and `1.00 (X-.5)` for `t ≥ 0`.
* `m_lo`: `m(X) > .70`, resp. `.58`, on a side to be clipped; `m_pos`: always positive.
* `N_neg`, `raise`: at `X = .5` increasing `Y ∈ [.36, .5]` to `.5` decreases `R^*`.
* `Rstar_zero`, `Rstar_half`: `R^*(t, .5, .5) > 0`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

/-- `R^*(t, X, Y)` -/
noncomputable def Rstar (t X Y : ℝ) : ℝ :=
  2.46 * ang t X Y + 1.79 * (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y - 3.46 * Astar - 0.78 * (0.5 - t)

/-- `N(X, Y, t)` with `k` for the cube root of `1 + t` -/
noncomputable def NN (k X Y t : ℝ) : ℝ :=
  2.46 * (Y - t * X) - 0.895 * k * (1 + X) * (1 + Y - X - t)

theorem Rstar_swap (t X Y : ℝ) : Rstar t X Y = Rstar t Y X := by
  unfold Rstar; rw [ang_swap t Y X, sgnAng_swap t Y X]

theorem Rstar_deriv {t X Y : ℝ} (T : TriDots t X Y) :
    HasDerivAt (fun x => Rstar t x Y)
      (NN ((1 + t) ^ (1 / 3 : ℝ)) X Y t / ((1 - X ^ 2) * √(gramD t X Y))) X := by
  have a := (angDeriv₂ t X Y T).const_mul 2.46
  have b := (sgnDeriv (fun _ => t) (fun x => x) (fun _ => Y) 0 1 0 X (hasDerivAt_const _ _)
    (hasDerivAt_id X) (hasDerivAt_const _ _) T).const_mul (1.79 * (1 + t) ^ (1 / 3 : ℝ))
  have F := Real.sqrt_pos.2 T.pos
  have h1 : 0 < 1 - X := by linarith [T.hi₂]
  have h2 : 0 < 1 + X := by linarith [T.lo₂]
  have h3 : 0 < 1 + t := by linarith [T.lo₁]
  refine (((a.add b).sub_const (3.46 * Astar)).sub_const (0.78 * (0.5 - t))).congr_deriv ?_
  unfold NN
  generalize (1 + t) ^ (1 / 3 : ℝ) = k
  generalize √(gramD t X Y) = F at *
  rw [show 1 - X ^ 2 = (1 - X) * (1 + X) by ring]
  have := h1.ne'; have := h2.ne'; have := h3.ne'; have := F.ne'
  field_simp
  ring

/-! ### Clipping -/

theorem cbrt_up {t : ℝ} (h : -1 < t) : (1 + t) ^ (1 / 3 : ℝ) ≤ 1 + t / 3 := by
  have := _root_.rpow_one_add_le_one_add_mul_self (s := t) (p := 1/3) h.le (by norm_num) (by norm_num)
  linarith

/-- "replacing the cube root by `1+t/3` gives the lower bounds" -/
theorem N_lo {k X Y t : ℝ} (hk : k ≤ 1 + t / 3) (X0 : 0.5 ≤ X) (X1 : X ≤ 0.63)
    (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) (Y0 : 0.36 ≤ Y) :
    -0.331 ≤ NN k X Y t ∧ (0.5 ≤ Y → -0.180 ≤ NN k X Y t) := by
  have mono {y : ℝ} (h : y ≤ Y) (y0 : 0.36 ≤ y) : NN (1 + t / 3) X y t ≤ NN k X Y t := by
    have e1 : 0 ≤ (1 + X) * (1 + Y - X - t) := mul_nonneg (by linarith) (by linarith)
    have e2 : k * ((1 + X) * (1 + Y - X - t)) ≤ (1 + t / 3) * ((1 + X) * (1 + Y - X - t)) :=
      mul_le_mul_of_nonneg_right hk e1
    have e3 : (1 + t / 3) * (1 + X) ≤ 1.13 * 1.63 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have e4 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 e3)
    unfold NN; linarith
  -- `f(t) + g(t) (X-.5) + .895 (1+t/3) (X-.5)²`
  have ex (y : ℝ) : NN (1 + t / 3) X y t =
      (2.46 * (y - 0.5 * t) - 1.3425 * (1 + t / 3) * (0.5 + y - t))
      + (-2.46 * t + 0.895 * (1 + t / 3) * (1 + t - y)) * (X - 0.5)
      + 0.895 * (1 + t / 3) * (X - 0.5) ^ 2 := by unfold NN; ring
  have u0 : 0 ≤ X - 0.5 := by linarith
  have q : 0.8 * (X - 0.5) ^ 2 ≤ 0.895 * (1 + t / 3) * (X - 0.5) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  constructor
  · refine le_trans ?_ (mono Y0 le_rfl)
    rw [ex]
    have f : -0.311 ≤ 2.46 * (0.36 - 0.5 * t) - 1.3425 * (1 + t / 3) * (0.5 + 0.36 - t) := by
      nlinarith [sq_nonneg (t - 0.3)]
    have g : 0.08 ≤ -2.46 * t + 0.895 * (1 + t / 3) * (1 + t - 0.36) := by nlinarith
    nlinarith [mul_nonneg u0 (sub_nonneg.2 g), sq_nonneg (X - 0.5)]
  · intro Y5
    refine le_trans ?_ (mono Y5 (by norm_num))
    rw [ex]
    have f : -0.176 ≤ 2.46 * (0.5 - 0.5 * t) - 1.3425 * (1 + t / 3) * (0.5 + 0.5 - t) := by
      nlinarith [sq_nonneg (t - 0.3)]
    have g : -0.06 ≤ -2.46 * t + 0.895 * (1 + t / 3) * (1 + t - 0.5) := by nlinarith
    nlinarith [mul_nonneg u0 (sub_nonneg.2 g), sq_nonneg (0.8 * (X - 0.5) - 0.03)]

/-- `F_*` increases under clipping -/
theorem gram_clip {t s X Y : ℝ} (t1 : t ≤ 0.39) (Y0 : 0 ≤ Y) (Y1 : Y ≤ 0.63)
    (s0 : 0.5 ≤ s) (s1 : s ≤ X) : gramD t X Y ≤ gramD t s Y := by
  have : 0 ≤ (X - s) * (X + s - 2 * t * Y) :=
    mul_nonneg (by linarith) (by nlinarith)
  unfold gramD; linarith

/-- the corners of the rectangles for `t ≥ 0` -/
theorem F_lo_pos {t X Y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.39) (X0 : 0.36 ≤ X) (X1 : X ≤ 0.63)
    (Y0 : 0.36 ≤ Y) (Y1 : Y ≤ 0.63) :
    0.45 ≤ √(gramD t X Y) ∧ (Y ≤ 0.5 → 0.59 ≤ √(gramD t X Y)) := by
  have mono {y : ℝ} (h : Y ≤ y) (y1 : y ≤ 0.63) : gramD t 0.63 y ≤ gramD t X Y := by
    have a : 0 ≤ (0.63 - X) * (0.63 + X - 2 * t * Y) := mul_nonneg (by linarith) (by nlinarith)
    have b : 0 ≤ (y - Y) * (y + Y - 2 * t * 0.63) := mul_nonneg (by linarith) (by nlinarith)
    unfold gramD; linarith
  constructor
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ (mono Y1 le_rfl))
    unfold gramD; nlinarith [mul_nonneg t0 (sub_nonneg.2 t1)]
  · intro h
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (mono h (by norm_num)))
    unfold gramD; nlinarith [mul_nonneg t0 (sub_nonneg.2 t1)]

theorem F_lo_neg {D : ℝ} (h : 0.18 ≤ D) : 0.424 ≤ √D :=
  Real.le_sqrt_of_sq_le (by norm_num; linarith)

/-- the two cases of the comparison: `C` is the cost of clipping -/
def ClipCase (C t X Y : ℝ) : Prop := (t ≤ 0 ∧ C = 1.32 ∧ 0.18 ≤ gramD t X Y) ∨ (0 ≤ t ∧ C = 1)

theorem clip {C t X Y : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) (X0 : 0.5 ≤ X) (X1 : X ≤ 0.63)
    (Y0 : 0.36 ≤ Y) (Y1 : Y ≤ 0.63) (H : ClipCase C t X Y) :
    Rstar t 0.5 Y ≤ Rstar t X Y + C * (X - 0.5) := by
  have := Ch2B.mono_up' (f := fun x => Rstar t x Y + C * x) X0 (fun s hs => by
    have G := gram_clip t1 (by linarith) Y1 hs.1 hs.2
    have s1 : s ≤ 0.63 := hs.2.trans X1
    have G0 : 0 < gramD t s Y := by
      rcases H with ⟨-, -, d⟩ | ⟨t0, -⟩
      · linarith
      · have := (F_lo_pos t0 t1 (by linarith [hs.1]) s1 Y0 Y1).1
        exact Real.sqrt_pos.1 (by linarith)
    have T : TriDots t s Y := ⟨by linarith, by linarith, by linarith [hs.1], by linarith,
      by linarith, by linarith, G0⟩
    refine ⟨_, (Rstar_deriv T).add ((hasDerivAt_id s).const_mul C), ?_⟩
    have F := Real.sqrt_pos.2 G0
    have q : 0.6031 ≤ 1 - s ^ 2 := by nlinarith [hs.1]
    obtain ⟨n1, n2⟩ := N_lo (cbrt_up (by linarith)) hs.1 s1 t0 t1 Y0
    rw [mul_one, ← neg_le_iff_add_nonneg, le_div_iff₀ (by positivity)]
    have pr {f : ℝ} (hf : f ≤ √(gramD t s Y)) (f0 : 0 ≤ f) :
        0.6031 * f ≤ (1 - s ^ 2) * √(gramD t s Y) := mul_le_mul q hf f0 (by linarith)
    rcases H with ⟨-, rfl, d⟩ | ⟨t0, rfl⟩
    · have := pr (F_lo_neg (d.trans G)) (by norm_num)
      linarith
    · obtain ⟨a, b⟩ := F_lo_pos t0 t1 (by linarith [hs.1]) s1 Y0 Y1
      rcases le_total Y 0.5 with y | y
      · have := pr (b y) (by norm_num); linarith
      · have := pr a (by norm_num); linarith [n2 y])
  linarith

/-! ### The lift terms -/

theorem m_pos {t X Y : ℝ} (T : TriDots t X Y) (h : 0 ≤ 1 + X - Y - t) :
    0 < 0.925 + 0.46 * (sgnAng X Y t - Astar) := by
  have : 0 ≤ sgnAng X Y t := by
    rw [sgnArctan _ _ _ T.rot, arctan_nonneg]
    exact div_nonneg (by unfold rdot; linarith) (Real.sqrt_nonneg _)
  linarith [Astar_lt]

theorem m_lo {t X Y : ℝ} (T : TriDots t X Y) (X0 : 0.5 ≤ X) (Y1 : Y ≤ 0.63) :
    (t ≤ 0 → 0.70 ≤ 0.925 + 0.46 * (sgnAng X Y t - Astar)) ∧
    (t ≤ 0.39 → 0.58 ≤ 0.925 + 0.46 * (sgnAng X Y t - Astar)) := by
  have F := Real.sqrt_pos.2 T.rot.pos
  have F1 : √(gramD X Y t) ≤ 0.87 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have e : gramD X Y t = (1 - X ^ 2) * (1 - Y ^ 2) - (t - X * Y) ^ 2 := by unfold gramD; ring
    have a : 0 ≤ Y ^ 2 * (1 - X ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith [T.hi₂, T.lo₂])
    rw [e]; nlinarith [sq_nonneg (t - X * Y)]
  have low {u : ℝ} (u0 : 0 ≤ u) (h : u ≤ 1 + X - Y - t) : arctan (u / 0.87) ≤ sgnAng X Y t := by
    rw [sgnArctan _ _ _ T.rot]
    refine arctan_strictMono.monotone (div_le_div₀ (by linarith [show rdot X Y t = 1 + X - Y - t from rfl]) h F F1)
  constructor <;> intro h
  · have := low (u := 0.87) (by norm_num) (by linarith)
    have e : 0.75 ≤ arctan (0.87 / 0.87 : ℝ) := by num_bound
    linarith [Astar_lt]
  · have := low (u := 0.48) (by norm_num) (by linarith)
    have e : 0.503 ≤ arctan (0.48 / 0.87 : ℝ) := by num_bound
    linarith [Astar_lt]

/-! ### At `X = .5` -/

theorem le_cbrt {x r : ℝ} (hr : 0 ≤ r) (h : r ^ 3 ≤ x) : r ≤ x ^ (1/3 : ℝ) := by
  calc r = (r ^ 3) ^ (1/3 : ℝ) := by rw [← rpow_natCast, ← rpow_mul hr]; norm_num
    _ ≤ _ := rpow_le_rpow (by positivity) h (by norm_num)

/-- the cube root is concave, so it is above its chords -/
theorem cbrt_lo {t : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) :
    (t ≤ 0 → 1 + 0.36 * t ≤ (1 + t) ^ (1 / 3 : ℝ)) ∧
    (0 ≤ t → 1 + 0.29 * t ≤ (1 + t) ^ (1 / 3 : ℝ)) := by
  constructor <;> intro h
  · refine le_cbrt (by linarith) ?_
    nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 t0), mul_nonneg (neg_nonneg.2 h) (sq_nonneg t)]
  · refine le_cbrt (by linarith) ?_
    nlinarith [mul_nonneg h (sub_nonneg.2 t1), mul_nonneg h (sq_nonneg t)]

/-- a function convex in one variable on an interval, written as chord minus `p (x-l)(u-x)` -/
theorem N_neg {t Y : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) (Y0 : 0.36 ≤ Y) (Y1 : Y ≤ 0.5) :
    NN ((1 + t) ^ (1 / 3 : ℝ)) Y 0.5 t ≤ 0 := by
  obtain ⟨c1, c2⟩ := cbrt_lo t0 t1
  have e0 : 0 ≤ (1 + Y) * (1.5 - Y - t) := mul_nonneg (by linarith) (by linarith)
  have rep {k : ℝ} (hk : k ≤ (1 + t) ^ (1 / 3 : ℝ)) :
      NN ((1 + t) ^ (1 / 3 : ℝ)) Y 0.5 t ≤ NN k Y 0.5 t := by
    have := mul_le_mul_of_nonneg_right hk e0
    unfold NN; linarith
  rcases le_total t 0 with h | h
  · refine (rep (c1 h)).trans ?_
    unfold NN
    nlinarith [mul_nonneg (sub_nonneg.2 Y0) (sub_nonneg.2 Y1), mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 t0),
      mul_nonneg (mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 Y0)) (sub_nonneg.2 Y1),
      mul_nonneg (mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 t0)) (sub_nonneg.2 Y0),
      mul_nonneg (mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 t0)) (sub_nonneg.2 Y1),
      mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 Y0), mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 Y1)]
  · refine (rep (c2 h)).trans ?_
    unfold NN
    nlinarith [mul_nonneg (sub_nonneg.2 Y0) (sub_nonneg.2 Y1), mul_nonneg h (sub_nonneg.2 t1),
      mul_nonneg (mul_nonneg h (sub_nonneg.2 Y0)) (sub_nonneg.2 Y1),
      mul_nonneg (mul_nonneg h (sub_nonneg.2 t1)) (sub_nonneg.2 Y0),
      mul_nonneg (mul_nonneg h (sub_nonneg.2 t1)) (sub_nonneg.2 Y1),
      mul_nonneg h (sub_nonneg.2 Y0), mul_nonneg h (sub_nonneg.2 Y1)]

theorem raise {t Y : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) (Y0 : 0.36 ≤ Y) (Y1 : Y ≤ 0.5) :
    Rstar t 0.5 0.5 ≤ Rstar t 0.5 Y := by
  rw [Rstar_swap t 0.5 Y]
  refine Ch2B.mono_dn' (f := fun y => Rstar t y 0.5) Y1 (fun s hs => ?_)
  have s0 : 0.36 ≤ s := Y0.trans hs.1
  have G : 0 < gramD t s 0.5 := by
    unfold gramD
    nlinarith [mul_nonneg (sub_nonneg.2 s0) (sub_nonneg.2 hs.2), mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1)]
  have T : TriDots t s 0.5 := ⟨by linarith, by linarith, by linarith, by linarith [hs.2],
    by norm_num, by norm_num, G⟩
  refine ⟨_, Rstar_deriv T, div_nonpos_of_nonpos_of_nonneg (N_neg t0 t1 s0 hs.2) ?_⟩
  exact mul_nonneg (by nlinarith [hs.2]) (Real.sqrt_nonneg _)

/-! ### Two contacts at `.5` -/

theorem gram_half (t : ℝ) : gramD t 0.5 0.5 = 0.5 + 0.5 * t - t ^ 2 := by unfold gramD; ring

theorem tri_half {t : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) : TriDots t 0.5 0.5 :=
  ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by
    rw [gram_half]; nlinarith [mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1)]⟩

theorem sgn_half : sgnAng 0 0.5 0.5 = 0 := by
  rw [sgnArctan _ _ _ (tri_half (by norm_num) (by norm_num)), show rdot 0 0.5 0.5 = 0 by
    unfold rdot; norm_num, zero_div, arctan_zero]

theorem Rstar_zero : 0.051 < Rstar 0 0.5 0.5 := by
  unfold Rstar; rw [sgn_half]
  have : 1.91063 ≤ ang 0 0.5 0.5 := by num_bound
  have := Astar_lt
  norm_num at *; linarith

/-- `t + L/√2 ≥ 0` on both sides, since `F_*(t) - 1/√2` has the sign of `t` -/
theorem disp {t : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) :
    0 ≤ (ang t 0.5 0.5 - ang 0 0.5 0.5) + √2 * t := by
  have s2 : 0 < √2 := by positivity
  have sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have d {s : ℝ} (s0 : -0.207 ≤ s) (s1 : s ≤ 0.39) :
      HasDerivAt (fun s => ang s 0.5 0.5 + √2 * s) (-1 / √(gramD s 0.5 0.5) + √2) s := by
    refine ((angDeriv₁ _ _ _ (tri_half s0 s1)).add ((hasDerivAt_id s).const_mul √2)).congr_deriv ?_
    rw [mul_one]
  have F {s : ℝ} (s0 : -0.207 ≤ s) (s1 : s ≤ 0.39) : 0 < √(gramD s 0.5 0.5) :=
    Real.sqrt_pos.2 (tri_half s0 s1).pos
  have e {s : ℝ} (s0 : -0.207 ≤ s) (s1 : s ≤ 0.39) : (√2 * √(gramD s 0.5 0.5)) ^ 2 =
      2 * (0.5 + 0.5 * s - s ^ 2) := by
    rw [mul_pow, sq, Real.sq_sqrt (tri_half s0 s1).pos.le, gram_half]
  rcases le_total t 0 with h | h
  · have := Ch2B.mono_dn' (f := fun s => ang s 0.5 0.5 + √2 * s) h (fun s hs => by
      have s0 := t0.trans hs.1
      have s1 : s ≤ 0.39 := hs.2.trans (by norm_num)
      refine ⟨_, d s0 s1, ?_⟩
      have : √2 * √(gramD s 0.5 0.5) ≤ 1 :=
        (sq_le_one_iff₀ (by positivity)).1 (by rw [e s0 s1]; nlinarith [hs.2])
      have := (le_div_iff₀ (F s0 s1)).2 this
      rw [neg_div]; linarith)
    simp only [mul_zero, add_zero] at this
    linarith
  · have := Ch2B.mono_up' (f := fun s => ang s 0.5 0.5 + √2 * s) h (fun s hs => by
      have s1 := hs.2.trans t1
      have s0 : -0.207 ≤ s := le_trans (by norm_num) hs.1
      refine ⟨_, d s0 s1, ?_⟩
      have : 1 ≤ √2 * √(gramD s 0.5 0.5) :=
        (one_le_sq_iff₀ (by positivity)).1 (by rw [e s0 s1]; nlinarith [hs.1])
      have := (div_le_iff₀ (F s0 s1)).2 this
      rw [neg_div]; linarith)
    simp only [mul_zero, add_zero] at this
    linarith

/-- formula (12) of Chapter 2 for the cube root at `X = Y = .5`, `v = 0` -/
theorem twelve_half {t : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) :
    |sgnAng t 0.5 0.5| ≤ 0.81 → |sgnAng t 0.5 0.5| * (√(1/8) * sin |sgnAng t 0.5 0.5|) *
      (2/3 - 1/2 - 0.045 * |sgnAng t 0.5 0.5| ^ 2 + 1/2 * (2/3)^2 * (√(1/8) * sin (sgnAng t 0.5 0.5))) ≤
      (1 + t) ^ (1 / 3 : ℝ) * sgnAng t 0.5 0.5 + (ang t 0.5 0.5 - ang 0 0.5 0.5) := by
  intro hs
  have T := tri_half t0 t1
  have S : Ch2B.Setup 0.5 0.5 t := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, T.lo₁, T.hi₁, T.pos⟩
  have := S.twelve (m := 1 / 3) (Or.inr rfl) hs
  have v0 : (0.5 : ℝ) + 0.5 - 1 = 0 := by norm_num
  have r : Ch2B.rr 0.5 0.5 = √(1 / 8) := by unfold Ch2B.rr; congr 1; norm_num
  rw [r, v0, add_zero, one_rpow, one_mul, div_one] at this
  refine le_trans (le_of_eq ?_) this
  ring

/-- The untransferred part is bounded below by its tangent in `L` for `t ≤ 0`, by (12). For `t ≥ 0`
the `L < 0` estimate as in (I2), with `C = .1446` from the table of Chapter 2, adds `.064 L²`. -/
theorem gain_half {t : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) :
    (t ≤ 0 → 0 ≤ (1 + t) ^ (1 / 3 : ℝ) * sgnAng t 0.5 0.5 + (ang t 0.5 0.5 - ang 0 0.5 0.5)) ∧
    (0 ≤ t → 0.064 * (ang t 0.5 0.5 - ang 0 0.5 0.5) ^ 2 ≤ 1.79 *
      ((1 + t) ^ (1 / 3 : ℝ) * sgnAng t 0.5 0.5 + (ang t 0.5 0.5 - ang 0 0.5 0.5))) := by
  have T := tri_half t0 t1
  have w : 0 < 1 + t := by linarith
  have S := (sinSgn _ _ _ T).1
  have rg := sgnRange _ _ _ T
  rw [show rdot t 0.5 0.5 = t by unfold rdot; ring,
    show 2 * (1 + t) * (1 - 0.5) * (1 - 0.5) = 0.5 * (1 + t) by ring] at S
  have q := Real.sqrt_pos.2 (show 0 < 0.5 * (1 + t) by positivity)
  have q2 := Real.sq_sqrt (show 0 ≤ 0.5 * (1 + t) by positivity)
  have tw := twelve_half t0 t1
  have v0 : (0.5 : ℝ) + 0.5 - 1 = 0 := by norm_num
  have er : Ch2B.rr 0.5 0.5 = √(1 / 8) := by unfold Ch2B.rr; congr 1; norm_num
  have St : Ch2B.Setup 0.5 0.5 t := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, T.lo₁, T.hi₁, T.pos⟩
  have gL := St.gain_L_neg Ch2B.tab_56
  rw [er, v0, add_zero, one_rpow, one_mul, one_mul] at gL
  set B := sgnAng t 0.5 0.5
  have sn : sin B * √(0.5 * (1 + t)) = t := by rw [S]; field_simp
  have sq : sin B ^ 2 * (0.5 * (1 + t)) = t ^ 2 := by rw [← q2, ← mul_pow, sn]
  -- `|B| < .5`, since `sin² B = 2 t² / (1+t) < sin² .5`
  have small : |B| ≤ 0.5 := by
    by_contra hn
    push Not at hn
    have a : sin 0.5 < sin |B| := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (abs_lt.2 rg).le hn
    have b : 0.479 ≤ sin 0.5 := by num_bound
    have e : sin |B| ^ 2 = sin B ^ 2 := by
      rcases abs_choice B with e | e <;> rw [e]
      rw [sin_neg]; ring
    have : 0.479 ^ 2 < sin B ^ 2 := by rw [← e]; exact pow_lt_pow_left₀ (b.trans_lt a) (by norm_num) (by norm_num)
    nlinarith
  have H := tw (by linarith)
  set r := √(1/8) with hr
  have r0 : 0.3535 ≤ r := by rw [hr]; num_bound
  have r1 : r ≤ 0.354 := by rw [hr]; num_bound
  set s := |B|
  have s0 : 0 ≤ s := abs_nonneg B
  have ss : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi s0 (by linarith [pi_gt_three])
  have ssq : s ^ 2 ≤ 0.25 := by nlinarith
  have sB := abs_le.1 (abs_sin_le_one B)
  have pre : 0 ≤ s * (r * sin s) := by positivity
  constructor <;> intro h
  · have : -(0.5) ≤ sin B := by
      have := (abs_le.1 (abs_sin_le_abs (x := B))).1; linarith
    refine le_trans (mul_nonneg pre ?_) H
    nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ sin B + 0.5 by linarith)]
  · have b0 : 0 ≤ sin B := by rw [S]; exact div_nonneg h q.le
    have B0 : 0 ≤ B := by
      by_contra hn; push Not at hn
      exact absurd (sin_neg_of_neg_of_neg_pi_lt hn (by linarith [rg.1, pi_pos])) (not_lt.2 b0)
    have g := gL B0 (by linarith [le_abs_self B])
    have := mul_le_mul_of_nonneg_right r0 (sq_nonneg (ang t 0.5 0.5 - ang 0 0.5 0.5))
    linarith [sq_nonneg (ang t 0.5 0.5 - ang 0 0.5 0.5)]

/-- "It remains to check `R^*(t, .5, .5)`." -/
theorem Rstar_half {t : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) : 0 < Rstar t 0.5 0.5 := by
  have Z := Rstar_zero
  have D := disp t0 t1
  obtain ⟨g1, g2⟩ := gain_half t0 t1
  have a := sqrt_two_gt
  have b := sqrt_two_lt
  have e : Rstar t 0.5 0.5 = Rstar 0 0.5 0.5 + 1.79 * ((1 + t) ^ (1 / 3 : ℝ) * sgnAng t 0.5 0.5
      + (ang t 0.5 0.5 - ang 0 0.5 0.5)) + 0.67 * (ang t 0.5 0.5 - ang 0 0.5 0.5) + 0.78 * t := by
    unfold Rstar; rw [sgn_half]; ring
  rw [e]
  have s1 : (1.4142 : ℝ) < √2 := by norm_num at a ⊢; linarith
  have s3 : √2 < 1.4143 := by norm_num at b ⊢; linarith
  have hL (h : 0 ≤ t) : ang t 0.5 0.5 - ang 0 0.5 0.5 ≤ 0 := by linarith [angAntitone 0 t 0.5 0.5 h]
  generalize ang t 0.5 0.5 - ang 0 0.5 0.5 = L at *
  generalize (1 + t) ^ (1 / 3 : ℝ) * sgnAng t 0.5 0.5 + L = U at *
  have sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases le_total t 0 with h | h
  · have := g1 h
    nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 s1.le)]
  · have g := g2 h
    have L0 : L ≤ 0 := hL h
    -- `-.56 ≤ L`, and the bound `.051 + .119 L + .064 L²` there
    have p : √2 * t ≤ 1.4143 * t := mul_le_mul_of_nonneg_right s3.le h
    have L1 : -0.56 ≤ L := by linarith
    have tr : 0.119 * L ≤ 0.67 * L + 0.78 * t := by linarith
    have : 0 < 0.051 + 0.119 * L + 0.064 * L ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ L + 0.56 by linarith) (neg_nonneg.2 L0), sq_nonneg (L + 0.56)]
    linarith

/-- The branch where both coefficients vanish: the comparison and `R^*(t, .5, .5) > 0`. -/
theorem vanishing {a b c t X Y : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (T : TriDots t X Y)
    (D : 0.18 ≤ gramD t X Y ∨ 0 ≤ t) (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39)
    (X0 : 0.5 ≤ X) (X1 : X ≤ 0.63) (X2 : X - 0.5 ≤ (a + c) / 2)
    (Y0 : 0.36 ≤ Y) (Y1 : Y ≤ 0.63) (Y2 : Y - 0.5 ≤ (a + b) / 2) :
    0 < Rstar t X Y + 2.50 * a + c * (0.925 + 0.46 * (sgnAng X Y t - Astar))
      + b * (0.925 + 0.46 * (sgnAng Y t X - Astar)) := by
  have half := Rstar_half t0 t1
  obtain ⟨C, H, C1, C2⟩ : ∃ C, ClipCase C t X Y ∧ 0 ≤ C ∧
      C ≤ 1.32 ∧ C / 2 ≤ 0.925 + 0.46 * (sgnAng X Y t - Astar) ∧
      (0.5 ≤ Y → C / 2 ≤ 0.925 + 0.46 * (sgnAng Y t X - Astar)) := by
    have m1 := m_lo T X0 Y1
    have m2 (h : 0.5 ≤ Y) := m_lo T.swap h X1
    rw [sgnAng_swap Y t X] at m2
    rcases le_or_gt t 0 with h | h
    · refine ⟨1.32, Or.inl ⟨h, rfl, ?_⟩, by norm_num, by norm_num, ?_, fun y => ?_⟩
      · rcases D with D | D
        · exact D
        · have : t = 0 := le_antisymm h D
          subst this
          unfold gramD; nlinarith
      · linarith [m1.1 h]
      · linarith [(m2 y).1 h]
    · refine ⟨1, Or.inr ⟨h.le, rfl⟩, by norm_num, by norm_num, ?_, fun y => ?_⟩
      · linarith [m1.2 t1]
      · linarith [(m2 y).2 t1]
  obtain ⟨C2, k1, k2⟩ := C2
  have s1 := clip t0 t1 X0 X1 Y0 Y1 H
  have p1 := mul_le_mul_of_nonneg_left X2 C1
  have q1 := mul_le_mul_of_nonneg_left k1 c0
  have qa := mul_le_mul_of_nonneg_right C2 a0
  rcases le_total Y 0.5 with y | y
  · have s2 := raise t0 t1 Y0 y
    have m := m_pos T.swap (by linarith)
    rw [sgnAng_swap Y t X] at m
    have := mul_nonneg b0 m.le
    linarith
  · have H' : ClipCase C t Y 0.5 := by
      rcases H with ⟨h, e, d⟩ | h
      · refine Or.inl ⟨h, e, ?_⟩
        rw [← gramD_swap]
        exact d.trans (gram_clip t1 (by linarith) Y1 le_rfl X0)
      · exact Or.inr h
    have s2 := clip t0 t1 y Y1 (by norm_num) (by norm_num) H'
    rw [Rstar_swap t Y 0.5] at s2
    have p2 := mul_le_mul_of_nonneg_left Y2 C1
    have q2 := mul_le_mul_of_nonneg_left (k2 y) b0
    linarith

end KeplerHand.Ch7B
