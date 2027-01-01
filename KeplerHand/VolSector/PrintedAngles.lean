module

public import KeplerHand.Numerics.Tactic

/-! Chapter 23, Section 4, "Angles", as printed: with `R_y(s) = √(y² - (ℓ₋/2+s)²)` the right side of
(axis) is convex in `s` and in `s'`, and the corners of the rectangles give at most `3.991` and
`3.9993`. (`Angles.lean` proves (gapangles) with `2h₋` and explicit chords.) Added by the second reader. -/

@[expose] public section

namespace KeplerHand.Vol.Printed
open Real

/-- `R_y(s)`, `ℓ₋ = 2.463` -/
noncomputable def Ry (y s : ℝ) : ℝ := √(y ^ 2 - (2.463 / 2 + s) ^ 2)

theorem Ry_concave {y b : ℝ} (hb : (2.463 / 2 + b) ^ 2 ≤ y ^ 2) : ConcaveOn ℝ (Set.Icc 0 b) (Ry y) := by
  have h0 : ∀ s ∈ Set.Icc 0 b, 0 ≤ y ^ 2 - (2.463 / 2 + s) ^ 2 := fun s hs => by
    have : (2.463 / 2 + s) ^ 2 ≤ (2.463 / 2 + b) ^ 2 := by
      have := hs.1; have := hs.2; gcongr
    linarith
  refine ⟨convex_Icc _ _, fun s hs t ht p q hp hq hpq => ?_⟩
  have h := strictConcaveOn_sqrt.concaveOn.2 (h0 s hs) (h0 t ht) hp hq hpq
  refine h.trans (sqrt_le_sqrt ?_)
  simp only [smul_eq_mul]
  obtain rfl : p = 1 - q := by linarith
  nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (s - t))]

theorem Ry_sq {y b s : ℝ} (hb : (2.463 / 2 + b) ^ 2 ≤ y ^ 2) (hs : s ∈ Set.Icc 0 b) :
    Ry y s ^ 2 = y ^ 2 - (2.463 / 2 + s) ^ 2 := by
  refine sq_sqrt ?_
  have : (2.463 / 2 + s) ^ 2 ≤ (2.463 / 2 + b) ^ 2 := by
    have := hs.1; have := hs.2; gcongr
  linarith

/-- the right side of (axis) -/
def ax (c s s' r r' : ℝ) : ℝ := (s + s') ^ 2 + r ^ 2 + r' ^ 2 - 2 * r * r' * c

/-- (axis) with `r = R_y(s)` is convex in `s`: the square of `s` cancels. -/
theorem ax_convex {y b c s' r' : ℝ} (hb : (2.463 / 2 + b) ^ 2 ≤ y ^ 2) (hc : 0 ≤ c) (hr : 0 ≤ r') :
    ConvexOn ℝ (Set.Icc 0 b) (fun s => ax c s s' (Ry y s) r') := by
  have h := Ry_concave hb
  refine ⟨convex_Icc _ _, fun s hs t ht p q hp hq hpq => ?_⟩
  have h1 := h.2 hs ht hp hq hpq
  have h2 := h.1 hs ht hp hq hpq
  have e1 := Ry_sq hb hs
  have e2 := Ry_sq hb ht
  have e3 := Ry_sq hb h2
  simp only [smul_eq_mul] at h1 h2 e3 ⊢
  unfold ax
  rw [e1, e2, e3]
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * r' * c by positivity)
  obtain rfl : p = 1 - q := by linarith
  linarith

theorem ax_symm (c s s' r r' : ℝ) : ax c s s' r r' = ax c s' s r' r := by unfold ax; ring

theorem cvx_le {f : ℝ → ℝ} {a b M s : ℝ} (h : ConvexOn ℝ (Set.Icc a b) f) (ha : f a ≤ M) (hb : f b ≤ M)
    (hs : s ∈ Set.Icc a b) : f s ≤ M :=
  (h.le_max_of_mem_Icc ⟨le_rfl, hs.1.trans hs.2⟩ ⟨hs.1.trans hs.2, le_rfl⟩ hs).trans (max_le ha hb)

/-- "the corners of the rectangle `[0,0.421]²` and `cos ϑ = 0.5619` give at most `3.991`" -/
theorem axis_short {s s' : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 0.421) (hs' : s' ∈ Set.Icc (0:ℝ) 0.421) :
    ax 0.5619 s s' (Ry 2.464 s) (Ry 2.464 s') ≤ 3.991 := by
  have hb : (2.463 / 2 + 0.421 : ℝ) ^ 2 ≤ 2.464 ^ 2 := by norm_num
  have c : ∀ t : ℝ, ConvexOn ℝ (Set.Icc 0 0.421) (fun s => ax 0.5619 s t (Ry 2.464 s) (Ry 2.464 t)) :=
    fun t => ax_convex hb (by norm_num) (sqrt_nonneg _)
  have k : ∀ t ∈ Set.Icc (0:ℝ) 0.421, ax 0.5619 0 t (Ry 2.464 0) (Ry 2.464 t) ≤ 3.991 ∧
      ax 0.5619 0.421 t (Ry 2.464 0.421) (Ry 2.464 t) ≤ 3.991 := fun t ht => by
    rw [ax_symm, ax_symm _ 0.421]
    exact ⟨cvx_le (f := fun s => ax 0.5619 s 0 (Ry 2.464 s) (Ry 2.464 0)) (c 0) (by dsimp only [ax, Ry]; num_bound) (by dsimp only [ax, Ry]; num_bound) ht,
      cvx_le (f := fun s => ax 0.5619 s 0.421 (Ry 2.464 s) (Ry 2.464 0.421)) (c 0.421) (by dsimp only [ax, Ry]; num_bound) (by dsimp only [ax, Ry]; num_bound) ht⟩
  have := cvx_le (f := fun s => ax 0.5619 s s' (Ry 2.464 s) (Ry 2.464 s')) (c s') (k s' hs').1 (k s' hs').2 hs
  exact this

/-- the second corner with spokes up to `u₊ = 2.651` and `cos ϑ = 0.58`: at most `3.9993`;
here `s' ≤ 0.4`, where the radius is at most `2.11` -/
theorem axis_mixed₁ {s s' : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 0.421) (hs' : s' ∈ Set.Icc (0:ℝ) 0.4) :
    ax 0.58 s s' (Ry 2.464 s) 2.11 ≤ 3.9993 := by
  have hb : (2.463 / 2 + 0.421 : ℝ) ^ 2 ≤ 2.464 ^ 2 := by norm_num
  have sq : ax 0.58 s s' (Ry 2.464 s) 2.11 ≤ ax 0.58 s 0.4 (Ry 2.464 s) 2.11 := by
    have h1 := hs'.1; have h2 := hs'.2; have h3 := hs.1
    have : (s + s') ^ 2 ≤ (s + 0.4) ^ 2 := by gcongr
    unfold ax; linarith
  refine sq.trans ?_
  exact cvx_le (f := fun s => ax 0.58 s 0.4 (Ry 2.464 s) 2.11)
    (ax_convex hb (by norm_num) (by norm_num)) (by dsimp only [ax, Ry]; num_bound)
    (by dsimp only [ax, Ry]; num_bound) hs

/-- the same for `0.4 ≤ s' ≤ 0.615` -/
theorem axis_mixed₂ {s s' : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 0.421) (hs' : s' ∈ Set.Icc (0.4:ℝ) 0.615) :
    ax 0.58 s s' (Ry 2.464 s) (Ry 2.651 s') ≤ 3.9993 := by
  have hb : (2.463 / 2 + 0.421 : ℝ) ^ 2 ≤ 2.464 ^ 2 := by norm_num
  have hb' : (2.463 / 2 + 0.615 : ℝ) ^ 2 ≤ 2.651 ^ 2 := by norm_num
  have d : ∀ t : ℝ, ConvexOn ℝ (Set.Icc 0.4 0.615)
      (fun s' => ax 0.58 s' t (Ry 2.651 s') (Ry 2.464 t)) := fun t =>
    (ax_convex hb' (by norm_num) (sqrt_nonneg _)).subset
      (Set.Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc _ _)
  have k0 : ax 0.58 0 s' (Ry 2.464 0) (Ry 2.651 s') ≤ 3.9993 := by
    rw [ax_symm]
    exact cvx_le (f := fun s' => ax 0.58 s' 0 (Ry 2.651 s') (Ry 2.464 0)) (d 0) (by dsimp only [ax, Ry]; num_bound) (by dsimp only [ax, Ry]; num_bound) hs'
  have k1 : ax 0.58 0.421 s' (Ry 2.464 0.421) (Ry 2.651 s') ≤ 3.9993 := by
    rw [ax_symm]
    exact cvx_le (f := fun s' => ax 0.58 s' 0.421 (Ry 2.651 s') (Ry 2.464 0.421)) (d 0.421) (by dsimp only [ax, Ry]; num_bound) (by dsimp only [ax, Ry]; num_bound) hs'
  exact cvx_le (f := fun s => ax 0.58 s s' (Ry 2.464 s) (Ry 2.651 s'))
    (ax_convex hb (by norm_num) (sqrt_nonneg _)) k0 k1 hs

/-- "`r ≤ √(2-ℓ₋²/4) + √2 < 2.11`", "`√(4-u₋²/4) > 1.49`", "`(ℓ_max²-4)/(2ℓ₋) < 0.70`" -/
theorem radii : √(2 - 2.463 ^ 2 / 4) + √2 < 2.11 ∧ 1.49 < √(4 - 2.6508 ^ 2 / 4) ∧
    (2.726 ^ 2 - 4) / (2 * 2.463) < (0.70 : ℝ) ∧ (2.464 ^ 2 - 4) / (2 * 2.463) < (0.421 : ℝ) := by
  refine ⟨by num_bound, by num_bound, by norm_num, by norm_num⟩

end KeplerHand.Vol.Printed
