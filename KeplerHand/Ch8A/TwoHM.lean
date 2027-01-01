module

public import KeplerHand.Ch8A.Three
public import KeplerHand.Ch8A.Assembly
public import KeplerHand.Ch6.Local
public import KeplerHand.Trig
public import KeplerHand.Numerics

/-! Chapter 8, Section 2, "Two HM contacts in HHM". The labels are `M, H, H`, `t` is the `HH` dot,
`a` the lift at `M`, `b, c` those at the two `H`, and `y = (b+c)/2`. -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Supported (Lifts Adm)
open Lab

/-- the trigonometric library in the form used by Chapter 6 -/
theorem trigFacts : Ch6.TrigFacts :=
  ⟨height63, triDotsOfLe, angLower, cosAng, sgnRange, sinSgn, contactSmall, contactBounds, astarBounds⟩

/-- `.0225 (cos A_* - cos Z) ≥ .02 (Z - A_*)` "by the endpoints and the sign change of
`.0225 sin Z - .02`". -/
theorem cos_chord {Z : ℝ} (h1 : Astar ≤ Z) (h2 : Z ≤ 2.348) :
    0.02 * (Z - Astar) ≤ 0.0225 * (1 / 3 - cos Z) := by
  have A1 := Astar_gt; have A2 := Astar_lt
  have p1 := pi_gt_three; have p2 := pi_lt_d2
  have d (w : ℝ) : HasDerivAt (fun w => 0.0225 * (1 / 3 - cos w) - 0.02 * (w - Astar))
      (0.0225 * sin w - 0.02) w := by
    refine ((((hasDerivAt_cos w).const_sub (1 / 3)).const_mul 0.0225).sub
      (((hasDerivAt_id w).sub_const Astar).const_mul 0.02)).congr_deriv ?_
    ring
  have hA : (0.02 : ℝ) ≤ 0.0225 * sin Astar := by
    rw [sin_Astar]; linarith [sqrt2_bounds.1]
  rcases le_total 0.02 (0.0225 * sin Z) with s | s
  · -- before the sign change: compare with the left endpoint
    have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc Astar Z)
      (fun w _ => (d w).continuousAt.continuousWithinAt) (fun w _ => (d w).hasDerivWithinAt)
      (fun w hw => by
        have hw := interior_subset hw
        have := strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
          (show Astar ∈ Set.Icc 0 π from ⟨by linarith, by linarith⟩)
          (show Z ∈ Set.Icc 0 π from ⟨by linarith, by linarith⟩) hw
        rcases min_le_iff.1 this with h | h <;> linarith)
      (Set.left_mem_Icc.2 h1) (Set.right_mem_Icc.2 h1) h1
    simp only [cos_Astar] at m; linarith
  · -- after it: compare with the right endpoint
    have hZ : π / 2 ≤ Z := by
      by_contra hc; push Not at hc
      have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hc.le h1
      have : Astar = Z := by
        by_contra hn
        have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hc.le (lt_of_le_of_ne h1 hn)
        linarith
      rw [← this] at s
      have : (0.02 : ℝ) < 0.0225 * sin Astar := by rw [sin_Astar]; linarith [sqrt2_bounds.1]
      linarith
    have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc Z 2.348)
      (fun w _ => (d w).continuousAt.continuousWithinAt) (fun w _ => (d w).hasDerivWithinAt)
      (fun w hw => by
        have hw := interior_subset hw
        have := sin_le_sin_of_le_of_le_pi_div_two (x := π - w) (y := π - Z) (by linarith [hw.2])
          (by linarith) (by linarith [hw.1])
        rw [sin_pi_sub, sin_pi_sub] at this; linarith)
      (Set.left_mem_Icc.2 h2) (Set.right_mem_Icc.2 h2) h2
    have e : cos 2.348 < -0.70 := by num_bound
    simp only at m; linarith

/-- "either partial derivative at fixed `Z` is below `.63 + .63/√(1-.63²) < 1.45`" -/
theorem partial_le {y s z x : ℝ} (y1 : y ≤ 0.63) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (z1 : -1 ≤ z) (x0 : 0.5 ≤ x) (x1 : x ≤ 0.63) :
    x * y + √(1 - x ^ 2) * s * z ≤ 0.5 * y + √(1 - 0.5 ^ 2) * s * z + 1.45 * (x - 0.5) := by
  have pos {u : ℝ} (h : u ∈ Set.Icc (0.5 : ℝ) 0.63) : 0 < 1 - u ^ 2 := by nlinarith [h.1, h.2]
  have d : ∀ u ∈ Set.Icc (0.5 : ℝ) 0.63, HasDerivAt
      (fun u => u * y + √(1 - u ^ 2) * s * z - 1.45 * u)
      (y - u / √(1 - u ^ 2) * s * z - 1.45) u := by
    intro u hu
    have i := hasDerivAt_id u
    have r := ((hasDerivAt_pow 2 u).const_sub 1).sqrt (pos hu).ne'
    refine (((i.mul_const y).add ((r.mul_const s).mul_const z)).sub (i.const_mul 1.45)).congr_deriv ?_
    have := (sqrt_pos.2 (pos hu)).ne'
    field_simp; ring
  have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun u hu => (d u hu).continuousAt.continuousWithinAt)
    (fun u hu => (d u (interior_subset hu)).hasDerivWithinAt) (fun u hu => by
      have hu := interior_subset hu
      have q0 : (0.77 : ℝ) ≤ √(1 - u ^ 2) := le_sqrt_of_sq_le (by nlinarith [hu.1, hu.2])
      have q : u / √(1 - u ^ 2) ≤ 0.63 / 0.77 := div_le_div₀ (by norm_num) hu.2 (by norm_num) q0
      have q' : 0 ≤ u / √(1 - u ^ 2) := div_nonneg (by linarith [hu.1]) (sqrt_nonneg _)
      have a1 : 0 ≤ u / √(1 - u ^ 2) * s := mul_nonneg q' s0
      have a2 : u / √(1 - u ^ 2) * s ≤ u / √(1 - u ^ 2) := mul_le_of_le_one_right q' s1
      have a3 := mul_le_mul_of_nonneg_left z1 a1
      have : (0.63 : ℝ) / 0.77 < 0.82 := by norm_num
      linarith)
    (Set.left_mem_Icc.2 (by norm_num)) (⟨x0, x1⟩ : x ∈ Set.Icc (0.5 : ℝ) 0.63) x0
  simp only at m; linarith

theorem dot_le_cos {t X Y : ℝ} (hd : TriDots t X Y) (X0 : 0.5 ≤ X) (X1 : X ≤ 0.63)
    (Y0 : 0.5 ≤ Y) (Y1 : Y ≤ 0.63) :
    t ≤ 0.25 + 0.75 * cos (ang t X Y) + 1.45 * (X + Y - 1) := by
  have h := cosAng t X Y hd
  have p1 : 0 < 1 - X ^ 2 := by nlinarith
  have p2 : 0 < 1 - Y ^ 2 := by nlinarith
  rw [eq_div_iff (mul_pos (sqrt_pos.2 p1) (sqrt_pos.2 p2)).ne'] at h
  have z1 := neg_one_le_cos (ang t X Y)
  set z := cos (ang t X Y)
  have s1 {u : ℝ} : √(1 - u ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith [sq_nonneg u])
  have k1 := partial_le (y := Y) (s := √(1 - Y ^ 2)) Y1 (sqrt_nonneg _) s1 z1 X0 X1
  have k2 := partial_le (y := 0.5) (s := √(1 - 0.5 ^ 2)) (z := z) (by norm_num) (sqrt_nonneg _) s1 z1 Y0 Y1
  have e : √(1 - 0.5 ^ 2 : ℝ) * √(1 - 0.5 ^ 2) = 0.75 := by
    rw [mul_self_sqrt (by norm_num)]; norm_num
  rw [e] at k2
  nlinarith

/-- **The new angle estimate**, `Z = α_M ≥ A_*`. -/
theorem angle_estimate {a b c t : ℝ}
    (H : Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)))
    (hZ : Astar ≤ ang t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) :
    0.02 * (ang t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) - Astar) ≤
      0.03 * (1 / 2 - t) + 0.057 * a + 0.154 * ((b + c) / 2) := by
  have ha := H.h₁; have hb := H.h₂; have hc := H.h₃; have hs := H.sum
  have x0 := (contactBounds c a hc (by linarith) ha (by linarith)).2.2.2.2.1
  have y0 := (contactBounds a b ha (by linarith) hb (by linarith)).2.2.2.2.1
  obtain ⟨x2, x1⟩ := contactSmall c a hc ha (by linarith)
  obtain ⟨y2, y1⟩ := contactSmall a b ha hb (by linarith)
  have t1 : t ≤ 0.63 := H.le₁.trans (contactSmall b c hb hc (by linarith)).2
  obtain ⟨hd, -, hD, -⟩ := height63 _ _ _ (abs_le.2 ⟨H.lo₁.le, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) H.height
  have ab := mul_nonneg ha hb
  have ca := mul_nonneg hc ha
  set X := contact (1 + c) (1 + a)
  set Y := contact (1 + a) (1 + b)
  have hD : 0.3969 * gramM2 t X Y ≤ 0.6031 * gramD t X Y := by
    have := H.height.2
    unfold gramM2; norm_num at this ⊢; linarith
  have cap : ang t X Y ≤ 2.348 := by
    rw [ang_eq_sgn]
    have h1 := Ch6.sgn_cap trigFacts hd.rot (by rw [gramM2_rot, gramD_rot]; exact hD) x1
    have h2 := Ch6.sgn_cap trigFacts hd.rot.rot (by
      rw [gramM2_rot, gramD_rot, gramM2_rot, gramD_rot]; exact hD) y1
    linarith
  have k := cos_chord hZ cap
  have := dot_le_cos hd x0 x1 y0 y1
  linarith

/-- The `HH` coefficients of Chapters 3 and 8 agree. -/
theorem C_HH_eq (b c t : ℝ) : C H H b c t = Supported.Cf .H .H b c t := by
  simp only [C, lam, ex, Supported.Cf, W, wt, sl]
  congr 2; ring

/-- **`HHM` with both `HM` sides in contact**, from the row `LHH` of (S1). -/
theorem freeMHH (hS : Supported.S1) : FreeSide M H H := by
  intro a b c t hA
  have ha := hA.h₁; have hb := hA.h₂; have hc := hA.h₃; have hs := hA.sum
  have old := hS .L .H .H _ _ _ _ _ _ hA
  have c1 : C H M c a (contact (1 + c) (1 + a)) = 0 :=
    C_HM_contact contactBounds hc ha (by linarith)
  have c2 : C M H a b (contact (1 + a) (1 + b)) = 0 := by
    have := C_HM_contact contactBounds hb ha (by linarith)
    rw [contact_comm] at this; rw [← C_swap]; exact this
  have d1 : Supported.Cf .H .L c a (contact (1 + c) (1 + a)) = 0 :=
    CHL_contact hc ha (by linarith)
  have d2 : Supported.Cf .L .H a b (contact (1 + a) (1 + b)) = 0 := by
    have := CHL_contact hb ha (by linarith)
    rw [contact_comm] at this; exact this
  have t0 := (contactBounds b c hb (by linarith) hc (by linarith)).2.2.2.2.1
  have t1 := hA.le₁
  unfold Supported.score at old
  rw [d1, d2] at old
  simp only [Supported.Wt, Supported.pr3, Supported.Tf] at old
  unfold score term
  rw [c1, c2, C_HH_eq]
  simp only [W, wt, sl, pr, eps]
  have est := angle_estimate hA
  rcases le_total Astar (ang t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) with h | h
  · have := est h
    linarith
  · linarith

end KeplerHand.Hex
#print axioms KeplerHand.Hex.freeMHH
