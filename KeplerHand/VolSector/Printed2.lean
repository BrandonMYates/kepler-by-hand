module

public import KeplerHand.VolSector.Main
public import KeplerHand.VolSector.Lemma
public import KeplerHand.VolSector.Printed
public import KeplerHand.VolSector.PrintedAngles
public import KeplerHand.VolSpoke.Flat

/-! Sections 23.3 and 23.4: the printed sentences, formulas and numbers that are not already statements of the
other files of VolSector, each as printed. Full lengths; `ℓ₋ = 2.463`, `ℓ₊ = 2.464`, `P = 2.52`, `u₋ = 2.6508`,
`u₊ = 2.651`, `ℓ_max = 2.726`, `d(i) = i²/4 - 1` (`dd`). -/

@[expose] public section

namespace KeplerHand.Vol.Printed
open Real

/-! ### Section 23.3, "Which edges can be long?" -/

/-- "So `ℓ₋ < 2h₋ < ℓ₊`, `L` reaches zero at length `P`, critical edges end at `2h₊ = u₋`, and `u₊` is a rounded
bound for them." -/
theorem lengths : (2.463 : ℝ) < 2 * 1.23175 ∧ (2 * 1.23175 : ℝ) < 2.464 ∧ (∀ i : ℝ, Lfun (i / 2) = 0 ↔ 2.52 ≤ i) ∧
    (2 * 1.3254 : ℝ) = 2.6508 ∧ (2.6508 : ℝ) < 2.651 ∧ ∀ i, Crit i ↔ 1.23175 ≤ i / 2 ∧ i / 2 ≤ 1.3254 := by
  refine ⟨by norm_num, by norm_num, fun i => ?_, by norm_num, by norm_num, fun i => ?_⟩
  · unfold Lfun
    rw [max_eq_right_iff, div_nonpos_iff]
    constructor
    · rintro (h | h) <;> linarith [h.1, h.2]
    · intro h; right; constructor <;> linarith
  · unfold Crit; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- "The unit vectors from the circumcenter to the ends of an edge of length `i` have scalar product
`1 - i²/(2c²) ≤ -d(i)`, where `d(i) = i²/4 - 1 ≥ 0`." -/
theorem unit_vectors {o A B : V3} {c : ℝ} (hc0 : 0 < c) (hc : c < √2) (hA : dist A o = c) (hB : dist B o = c)
    (h2 : 2 ≤ dist A B) :
    inner ℝ (c⁻¹ • (A - o)) (c⁻¹ • (B - o)) = 1 - dist A B ^ 2 / (2 * c ^ 2) ∧
    1 - dist A B ^ 2 / (2 * c ^ 2) ≤ -dd (dist A B) ∧ 0 ≤ dd (dist A B) := by
  have h := dist_sq_center hA hB
  have c2 : c ^ 2 < 2 := by
    rw [← sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]; gcongr
  refine ⟨?_, ?_, by unfold dd; nlinarith⟩
  · rw [real_inner_smul_left, real_inner_smul_right, h]; field_simp; ring
  · have : dist A B ^ 2 / 4 ≤ dist A B ^ 2 / (2 * c ^ 2) := by gcongr; linarith
    unfold dd; linarith

/-- "Since `d(ℓ₋) > 1/2`" -/
theorem dd_l : 1 / 2 < dd 2.463 := by unfold dd; norm_num

/-- "the square of the sum of three … of these vectors would be negative for a triangle of long edges" -/
theorem no_long_triangle {u v w : V3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h1 : inner ℝ u v < -(1 / 2 : ℝ)) (h2 : inner ℝ v w < -(1 / 2 : ℝ)) (h3 : inner ℝ u w < -(1 / 2 : ℝ)) : False := by
  have h := sq_nonneg ‖u + v + w‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hu, hv, hw] at h
  linarith

/-- "… or four of these vectors would be negative … for four long edges": all six scalar products are at most
zero, and four of them below `-1/2`. -/
theorem no_four_long {u : Fin 4 → V3} (hu : ∀ i, ‖u i‖ = 1)
    (h0 : ∀ i j, i ≠ j → inner ℝ (u i) (u j) ≤ (0:ℝ))
    (h : inner ℝ (u 0) (u 1) + inner ℝ (u 0) (u 2) + inner ℝ (u 0) (u 3) + inner ℝ (u 1) (u 2)
      + inner ℝ (u 1) (u 3) + inner ℝ (u 2) (u 3) < (-(1 / 2) * 4 : ℝ)) : False := by
  have h := sq_nonneg ‖u 0 + u 1 + u 2 + u 3‖
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_add_left, inner_add_left,
    hu, hu, hu, hu] at h
  linarith

/-- "Hence an edge that meets a critical one is shorter than `ℓ_max`": `i` critical, `j` in a common face. -/
theorem meets_critical {x p q a b z : ℝ} (h : TetLen x p q a b z) (hx : Crit x) : p < 2.726 ∧ q < 2.726 := by
  have t := triangleLong x p q a b z h
  have h2 := h.two_le
  have d1 : (0.5172 : ℝ) ≤ dd x := by unfold dd; nlinarith [hx.1]
  have d2 := dd_nonneg h2.2.1
  have d3 := dd_nonneg h2.2.2.1
  have d0 : 0 ≤ dd x := by linarith
  have m : 0 ≤ 2 * dd x * dd p * dd q := by positivity
  constructor
  · by_contra hh
    have : (0.8577 : ℝ) ≤ dd p := by unfold dd; nlinarith [not_lt.1 hh]
    nlinarith [sq_nonneg (dd q)]
  · by_contra hh
    have : (0.8577 : ℝ) ≤ dd q := by unfold dd; nlinarith [not_lt.1 hh]
    nlinarith [sq_nonneg (dd p)]

/-- "If there is no critical edge and `x > u₋` is longest, all spokes are short, because `2d(u₋)² > 1`." -/
theorem spokes_short {x p q a b z : ℝ} (h : TetLen x p q a b z) (hc : ¬ Crit p ∧ ¬ Crit q ∧ ¬ Crit a ∧ ¬ Crit b)
    (hx : 2.6508 < x) : 1 < 2 * dd 2.6508 ^ 2 ∧ ShortSpokes p q a b := by
  have h2 := h.two_le
  have num : 1 < 2 * dd 2.6508 ^ 2 := by unfold dd; norm_num
  have key : ∀ {x p q a b z : ℝ}, TetLen x p q a b z → 2.6508 < x → ¬ Crit p → Short p := by
    intro x p q a b z h hx hp
    by_contra hs
    have h2 := h.two_le
    have hp2 : 2.6508 < p := by
      by_contra hh; exact hp ⟨not_lt.1 hs, not_lt.1 hh⟩
    have t := triangleLong x p q a b z h
    have e0 : 0 ≤ dd 2.6508 := by unfold dd; norm_num
    have e1 : dd 2.6508 ≤ dd x := by unfold dd; nlinarith
    have e2 : dd 2.6508 ≤ dd p := by unfold dd; nlinarith
    have e3 := dd_nonneg h2.2.2.1
    have m : 0 ≤ 2 * dd x * dd p * dd q := by
      have := e0.trans e1; have := e0.trans e2; positivity
    nlinarith [sq_nonneg (dd q)]
  exact ⟨num, key h hx hc.1, key h.s1 hx hc.2.1, key h.s2 hx hc.2.2.1, key h.s2.s1 hx hc.2.2.2⟩

/-! ### "Four contacts" -/

/-- "`α = k₁ - mP`, so that `c(i)` is the coefficient of the angle at an edge of length `i`": `c(i) = k₁ - k₂L(i/2)`
is `cc_eq`; here `c(i) = α + m i` up to `P` and `c(i) = k₁` beyond. -/
theorem c_pieces (i : ℝ) : (i ≤ 2.52 → cc i = (k₁ - mm * 2.52) + mm * i) ∧ (2.52 ≤ i → cc i = k₁) ∧
    mm = k₂ / 0.52 := by
  refine ⟨fun h => ?_, fun h => ?_, rfl⟩
  · unfold cc; rw [max_eq_left (by linarith)]; ring
  · unfold cc; rw [max_eq_right (by linarith)]; ring

/-- "If all spokes are `2`, the edges `x` and `z` are perpendicular" -/
theorem flat_perpendicular {A B C D : V3} (h1 : dist A B = 2) (h2 : dist B C = 2) (h3 : dist A D = 2)
    (h4 : dist C D = 2) : inner ℝ (C - A) (D - B) = (0:ℝ) := by
  have e1 := norm_sub_sq_real A B
  have e2 := norm_sub_sq_real B C
  have e3 := norm_sub_sq_real A D
  have e4 := norm_sub_sq_real C D
  rw [← dist_eq_norm, h1] at e1
  rw [← dist_eq_norm, h2] at e2
  rw [← dist_eq_norm, h3] at e3
  rw [← dist_eq_norm, h4] at e4
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm B C] at *
  linarith

/-- "the angles at `x` and `z` and the score are" the formulas (G0): `t(x,z) = 2 arctan(z/h)`,
`t(z,x) = 2 arctan(x/h)`, the angle at a spoke `arctan(4h/(xz))`, and the score `G₀`. -/
theorem flat_values {x z : ℝ} (hx : 2 ≤ x) (hx8 : x ^ 2 < 8) (hz : 2 ≤ z) (hz8 : z ^ 2 < 8) :
    dih x 2 2 2 2 z = 2 * arctan (z / hh x z) ∧ dih z 2 2 2 2 x = 2 * arctan (x / hh x z) ∧
    dih 2 x 2 2 z 2 = arctan (4 * hh x z / (x * z)) ∧
    tetG x 2 2 2 2 z = x * z * hh x z / 12 + 2 * π * k₁ - cc x * tt x z - cc z * tt z x
      - 4 * cc 2 * arctan (4 * hh x z / (x * z)) := by
  refine ⟨VolSpoke.dih_axis hx hx8 hz hz8, ?_ , VolSpoke.dih_spoke hx hx8 hz hz8, VolSpoke.tetG_flat hx hx8 hz hz8⟩
  rw [VolSpoke.dih_axis hz hz8 hx hx8, hh_comm]; rfl

/-- "their distance from its axis is at least `√(4 - x²/4)`. So `z² ≥ (16 - x²) sin²(θ/2)`, with equality for
`θ = t(x,z)`." -/
theorem z_sq_ge {x p q a b z : ℝ} (h : TetLen x p q a b z) :
    4 - x ^ 2 / 4 ≤ rad2 x p q ∧ 4 - x ^ 2 / 4 ≤ rad2 x a b ∧
    (16 - x ^ 2) * sin (dih x p q a b z / 2) ^ 2 ≤ z ^ 2 ∧ (16 - x ^ 2) * sin (tt x z / 2) ^ 2 = z ^ 2 := by
  have h2 := h.two_le
  have hs := h.sq_lt
  have R := h.corner.rad_ge h2.1
  have R' := h.corner'.rad_ge h2.1
  have e : ∀ t : ℝ, sin (t / 2) ^ 2 = (1 - cos t) / 2 := by
    intro t
    have : cos t = 2 * cos (t / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
    rw [this, sin_sq]; ring
  have d : 0 < 16 - x ^ 2 := by linarith
  have eq : (16 - x ^ 2) * sin (tt x z / 2) ^ 2 = z ^ 2 := by
    rw [e, cos_tt (by linarith)]; field_simp; ring
  refine ⟨by linarith, by linarith, ?_, eq⟩
  have m := tt_mem (x := x) (z := z) (by linarith)
  have c : cos (tt x z) ≤ cos (dih x p q a b z) :=
    cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) m.2 h.dih_le
  rw [← eq, e, e]
  have := mul_le_mul_of_nonneg_left c d.le
  linarith

/-- end of the proof of Lemma (concave):
"`∂²_z G₀ = (1/h) ∂w/∂z + z w/h³ < (xz/h)(-0.12 + 1/12) < 0`" -/
theorem second_z {x z : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 2.651) (hz : 2 ≤ z) (hz2 : z ≤ 2.651) (hP : z ≠ 2.52) :
    HasDerivAt (fun z => wP x z / hh x z) (1 / hh x z * (x * z * DP x z) + z * wP x z / hh x z ^ 3) z ∧
    1 / hh x z * (x * z * DP x z) + z * wP x z / hh x z ^ 3 < x * z / hh x z * (-0.12 + 1 / 12) ∧
    x * z / hh x z * (-0.12 + 1 / 12) < 0 := by
  have h : x ^ 2 + z ^ 2 < 16 := by nlinarith
  have x0 : 0 < x := by linarith
  have z0 : 0 < z := by linarith
  have H := hh_pos h
  refine ⟨?_, ?_, ?_⟩
  · refine ((dw_formula x0 z0 h hP).div (hasDeriv_hh h) H.ne').congr_deriv ?_
    field_simp; ring
  · have w := (w_bound hx hx2 hz hz2).1.trans_lt (w_bound hx hx2 hz hz2).2
    rw [div_lt_iff₀ x0] at w
    have D := D_small hx hx2 hz hz2
    have a1 : 1 / hh x z * (x * z * DP x z) < 1 / hh x z * (x * z * -0.12) := by gcongr
    have a2 : z * wP x z / hh x z ^ 3 < z * (hh x z ^ 2 / 12 * x) / hh x z ^ 3 := by gcongr
    have e : z * (hh x z ^ 2 / 12 * x) / hh x z ^ 3 = x * z / hh x z * (1 / 12) := by field_simp
    have e2 : 1 / hh x z * (x * z * -0.12) = x * z / hh x z * -0.12 := by ring
    rw [e] at a2; rw [e2] at a1
    linarith
  · have : 0 < x * z / hh x z := by positivity
    nlinarith

/-! ### Section 23.4 -/

/-- "So `G₁(x) ≤ G₁(P) + 0.12 max(P-x,0) + 0.07 max(x-P,0)`." -/
theorem G₁_le {x : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) :
    G₁ x ≤ G₁ 2.52 + 0.12 * max (2.52 - x) 0 + 0.07 * max (x - 2.52) 0 := by
  rcases le_total x 2.52 with h | h
  · have s := le_of_slope' (C := -0.12) h (fun z hz => (slopeL z ⟨x1.trans hz.1, hz.2⟩).1)
      (fun z hz => (slopeL z ⟨x1.trans hz.1, hz.2⟩).2.1)
    rw [← G₁L h, ← G₁L le_rfl] at s
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
  · have s := le_of_slope (C := 0.07) h (fun z hz => (slopeR z ⟨hz.1, hz.2.trans x2⟩).1)
      (fun z hz => (slopeR z ⟨hz.1, hz.2.trans x2⟩).2.2)
    rw [← G₁R h, ← G₁R le_rfl] at s
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith

/-- "At `x = ℓ₋, P, u₊` and `z = 2.18, ℓ₊` the value of `G₀(x,z)` exceeds this bound by more than `0.017`, and by
concavity it does so for all `x`." -/
theorem exceeds_017 : (∀ x ∈ ({2.463, 2.52, 2.651} : Set ℝ), ∀ z ∈ ({2.18, 2.464} : Set ℝ),
      G₁ 2.52 + 0.12 * max (2.52 - x) 0 + 0.07 * max (x - 2.52) 0 + 0.017 < G₀ x z) ∧
    ∀ x : ℝ, 2.463 ≤ x → x ≤ 2.651 → G₁ x + 0.017 ≤ G₀ x 2.18 ∧ G₁ x + 0.017 ≤ G₀ x 2.464 := by
  have eP : G₁ 2.52 = G₀ 2 2.52 := G₀_comm _ _
  have a1 := c_lm; have a2 := c_lL; have a3 := c_Pm; have a4 := c_PL; have a5 := c_um; have a6 := c_uL
  constructor
  · intro x hx z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
    rw [eP]
    rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num [max_def] at * <;> linarith
  · intro x x1 x2
    constructor <;> refine rise (by norm_num) (by norm_num) x1 x2 ?_ ?_ ?_ <;> norm_num at * <;> linarith

/-- "For the second inequality use `0 < t₁' < 1`": strict, with the explicit derivative. -/
theorem slope_t₁ {x : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) :
    HasDerivAt t₁ (4 * x / (hh 2 x * (16 - x ^ 2))) x ∧ 0 < 4 * x / (hh 2 x * (16 - x ^ 2)) ∧
      4 * x / (hh 2 x * (16 - x ^ 2)) < 1 := by
  have h : (2:ℝ) ^ 2 + x ^ 2 < 16 := by nlinarith
  have H := hh_pos h
  have q : 8.9 ≤ 16 - x ^ 2 := by nlinarith
  have H2 : 2.2 ≤ hh 2 x := le_sqrt_of_sq_le (by nlinarith)
  refine ⟨?_, by positivity, ?_⟩
  · refine (hasDeriv_tt' h (by norm_num)).congr_deriv ?_
    ring
  · rw [div_lt_one (by positivity)]
    have : 2.2 * 8.9 ≤ hh 2 x * (16 - x ^ 2) := by gcongr
    linarith

/-- "For `j < 0` the middle expression is concave beyond `P`" -/
theorem middle_concave {j : ℝ} (hj : j ≤ 0) :
    ConcaveOn ℝ (Set.Icc 2.52 2.651) (fun x => G₁ x + j * t₁ x) := by
  have h2 : (2:ℝ) ∈ Set.Icc (2:ℝ) 2.651 := ⟨le_rfl, by norm_num⟩
  have a := (g₀Concave 2 h2).2.2.2
  have b := ((ttConvex 2 h2).2.subset (Set.Icc_subset_Icc_left (by norm_num : (2:ℝ) ≤ 2.52)) (convex_Icc _ _)).smul
    (neg_nonneg.2 hj)
  refine (a.add b.neg).congr fun x _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul, G₁, t₁]; ring

/-- "The best stretch is `P` …, and the angle there is `80.16°`." -/
theorem angle_degrees : 80.155 < t₁ 2.52 * 180 / π ∧ t₁ 2.52 * 180 / π < 80.165 := by
  unfold t₁ tt hh
  constructor <;> num_bound

/-- "The partial derivatives of `t` increase in both variables, so `t ≥ 1.79 + 0.6(x-ℓ₋) + (z-ℓ₋)`": the two partial
derivatives, their monotonicity, and their values above `0.6` and `1` at `(ℓ₋,ℓ₋)`. The bound itself is `tt_low`. -/
theorem partials_t {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : x ^ 2 + z ^ 2 < 16) :
    HasDerivAt (fun x => tt x z) (2 * x * z / (hh x z * (16 - x ^ 2))) x ∧
    HasDerivAt (fun z => tt x z) (2 / hh x z) z ∧
    (∀ x' z', 0 < x' → x' ≤ x → 0 < z' → z' ≤ z →
      2 * x' * z' / (hh x' z' * (16 - x' ^ 2)) ≤ 2 * x * z / (hh x z * (16 - x ^ 2)) ∧
      2 / hh x' z' ≤ 2 / hh x z) := by
  refine ⟨?_, hasDeriv_tt h hx, ?_⟩
  · refine (hasDeriv_tt' (x := z) (z := x) (by linarith) hz).congr_deriv ?_
    rw [hh_comm]; ring
  · intro x' z' h1 h2 h3 h4
    have H := hh_pos h
    have m := hh_anti h1.le h2 h3.le h4
    have d : 0 < 16 - x ^ 2 := by nlinarith
    have : x' ^ 2 ≤ x ^ 2 := by gcongr
    have H0 : 0 ≤ 2 * x * z := by positivity
    exact ⟨by gcongr <;> first | positivity | linarith, by gcongr⟩

theorem partials_t_num : 0.6 < 2 * 2.463 * 2.463 / (hh 2.463 2.463 * (16 - 2.463 ^ 2)) ∧
    1 < 2 / hh 2.463 2.463 := by unfold hh; constructor <;> num_bound

/-! ### "Angles" -/

/-- "Subtracting the squares of its two spokes gives `s ≤ (ℓ_max²-4)/(2ℓ₋) < 0.70`. Also `r ≥ √(4-u₋²/4) > 1.49`, and
`r < 2.11`" for a corner next to a critical edge; `off` is the signed distance from the middle plane. -/
theorem corner_ranges {x p q a b z : ℝ} (h : TetLen x p q a b z) (hx : Crit x) :
    p ^ 2 - q ^ 2 = 2 * x * off x p q ∧ |off x p q| ≤ (2.726 ^ 2 - 4) / (2 * 2.463) ∧
    1.49 ≤ √(rad2 x p q) ∧ √(rad2 x p q) ≤ 2.11 := by
  have h2 := h.two_le
  have x0 : x ≠ 0 := by linarith
  have e : p ^ 2 - q ^ 2 = 2 * x * off x p q := by
    have a := sq_left x0 p q
    have b := sq_right x0 p q
    linear_combination a - b
  have m := meets_critical h hx
  refine ⟨e, ?_, h.corner.sqrt_bounds hx⟩
  rw [le_div_iff₀ (by norm_num)]
  have hx1 := hx.1
  have k : |off x p q * (2 * x)| ≤ 2.726 ^ 2 - 4 := by
    rw [show off x p q * (2 * x) = p ^ 2 - q ^ 2 by rw [e]; ring, abs_le]
    constructor <;> nlinarith [m.1, m.2, h2.2.1, h2.2.2.1]
  refine le_trans ?_ k
  rw [abs_mul, abs_of_pos (show 0 < 2 * x by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- "`r ≤ √(2-ℓ₋²/4) + √2 < 2.11` by the circumcenter". -/
theorem r_upper {x p q : ℝ} (hx : Crit x) (h : Corner x p q) :
    √(rad2 x p q) ≤ √(2 - x ^ 2 / 4) + √2 ∧ √(2 - x ^ 2 / 4) ≤ √(2 - 2.463 ^ 2 / 4) ∧
    √(2 - 2.463 ^ 2 / 4) + √2 < 2.11 := by
  obtain ⟨b1, -, -⟩ := h.bounds hx
  obtain ⟨x1, x2⟩ := hx
  have x0 : x ≠ 0 := by linarith
  have e1 := sq_left x0 p q
  have e2 := sq_right x0 p q
  obtain ⟨p2, q2, R0, h⟩ := h
  have X2 : x ^ 2 ≤ 7.0268 := by nlinarith
  set y := off x p q
  set R := rad2 x p q
  have e3 : p ^ 2 * q ^ 2 = (R + x ^ 2 / 4 + y ^ 2) ^ 2 - x ^ 2 * y ^ 2 := by rw [e1, e2]; ring
  rw [e3] at h
  have R1 : 0 ≤ R := by linarith
  have k : (R + x ^ 2 / 4) ^ 2 ≤ 8 * R := by
    have : 0 ≤ y ^ 2 * (R - x ^ 2 / 4) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [sq_nonneg (y ^ 2)]
  refine ⟨?_, sqrt_le_sqrt (by nlinarith), by num_bound⟩
  have s2 := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have sR := sq_sqrt R1
  have k2 : R + x ^ 2 / 4 ≤ 2 * √2 * √R := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (2 * √2 * √R) ^ 2 = 8 * R := by rw [mul_pow, mul_pow, s2, sR]; ring
    rw [this]; exact k
  have : √R - √2 ≤ √(2 - x ^ 2 / 4) := le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- the two offsets: "`< 0.70`" next to a critical edge, "`< 0.421`" if all spokes are short, and the radius
"`√(4-u₋²/4) > 1.49`". -/
theorem offset_numbers : (2.726 ^ 2 - 4) / (2 * 2.463) < (0.70 : ℝ) ∧ (2.4635 ^ 2 - 4) / (2 * 2.463) < (0.421 : ℝ) ∧
    1.49 < √(4 - 2.6508 ^ 2 / 4) := by
  refine ⟨by norm_num, by norm_num, by num_bound⟩

/-- (axis): "`4 ≤ (s+s')² + r² + r'² - 2rr' cos ϑ`" for two corners at distance at least `2` seen under the angle `ϑ`;
`s, s'` are the distances from the middle plane, `perp` the scalar product of the two vectors to the axis. -/
theorem axis_inequality {x p q a b z ϑ : ℝ} (hx : x ≠ 0) (hz : 2 ≤ z) (h1 : 0 ≤ rad2 x p q) (h2 : 0 ≤ rad2 x a b)
    (hϑ : perp x p q a b z = √(rad2 x p q) * √(rad2 x a b) * cos ϑ) :
    4 ≤ (|off x p q| + |off x a b|) ^ 2 + √(rad2 x p q) ^ 2 + √(rad2 x a b) ^ 2
      - 2 * √(rad2 x p q) * √(rad2 x a b) * cos ϑ := by
  have e := two_perp hx p q a b z
  rw [hϑ] at e
  rw [sq_sqrt h1, sq_sqrt h2]
  have k : (off x p q - off x a b) ^ 2 ≤ (|off x p q| + |off x a b|) ^ 2 := by
    rw [← sq_abs (off x p q - off x a b)]
    have := abs_sub (off x p q) (off x a b)
    gcongr
  nlinarith

/-- "The right side is convex in `r` and `r'`" (it is symmetric in them). -/
theorem axis_convex (S r' C : ℝ) : ConvexOn ℝ Set.univ (fun r => S + r ^ 2 + r' ^ 2 - 2 * r * r' * C) := by
  refine ⟨convex_univ, fun r _ s _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r - s))]

/-- "the four corners of `[1.49,2.11]²` give `cos ϑ < 0.78`, hence `ϑ > 0.67`" -/
theorem axis_any {s s' r r' ϑ : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.70) (t0 : 0 ≤ s') (t1 : s' ≤ 0.70)
    (h1 : 1.49 ≤ r) (h2 : r ≤ 2.11) (h3 : 1.49 ≤ r') (h4 : r' ≤ 2.11)
    (h : 4 ≤ (s + s') ^ 2 + r ^ 2 + r' ^ 2 - 2 * r * r' * cos ϑ) (hϑ : 0 ≤ ϑ) :
    cos ϑ < 0.78 ∧ 0.67 < ϑ := by
  have k : r ^ 2 + r' ^ 2 - 2 * 0.78 * (r * r') < 2.039 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]
  have ss : (s + s') ^ 2 ≤ 1.4 ^ 2 := by gcongr; linarith
  have c : cos ϑ < 0.78 := by
    by_contra hh
    have := mul_le_mul_of_nonneg_left (not_lt.1 hh) (by positivity : (0:ℝ) ≤ r * r')
    nlinarith
  refine ⟨c, ?_⟩
  by_contra hh
  have := cos_le_cos_of_nonneg_of_le_pi hϑ (by linarith [pi_gt_three]) (not_lt.1 hh)
  have n : (0.78:ℝ) < cos 0.67 := by num_bound
  linarith

/-- "If all spokes are short, `s, s' < 0.421`. In a sector `S` the left side can be replaced by `u₋²`, and this forces
`θ > 1`." -/
theorem axis_S {s s' r r' ϑ : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.421) (t0 : 0 ≤ s') (t1 : s' ≤ 0.421)
    (h1 : 1.49 ≤ r) (h2 : r ≤ 2.11) (h3 : 1.49 ≤ r') (h4 : r' ≤ 2.11)
    (h : 2.6508 ^ 2 ≤ (s + s') ^ 2 + r ^ 2 + r' ^ 2 - 2 * r * r' * cos ϑ) (hϑ : 0 ≤ ϑ) : 1 < ϑ := by
  have k : r ^ 2 + r' ^ 2 - 2 * 0.54 * (r * r') ≤ 5 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]
  have ss : (s + s') ^ 2 ≤ 0.842 ^ 2 := by gcongr; linarith
  by_contra hh
  have := cos_le_cos_of_nonneg_of_le_pi hϑ (by linarith [pi_gt_three]) (not_lt.1 hh)
  have n : (0.54:ℝ) < cos 1 := by num_bound
  have := mul_le_mul_of_nonneg_left (n.le.trans this) (by positivity : (0:ℝ) ≤ r * r')
  nlinarith

/-- "The right side of (axis) increases with `r` and `r'` for the values of `cos ϑ` below" (`0.5619` and `0.58`). -/
theorem axis_mono {C r₁ r₂ r' : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 0.58) (h1 : 1.49 ≤ r₁) (h : r₁ ≤ r₂) (h4 : r' ≤ 2.11) :
    r₁ ^ 2 + r' ^ 2 - 2 * r₁ * r' * C ≤ r₂ ^ 2 + r' ^ 2 - 2 * r₂ * r' * C := by
  have : r' * C ≤ 2.11 * 0.58 := by gcongr
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ r₁ + r₂ - 2 * (r' * C))]

/-- "`r ≤ R_y(s)` if both spokes are at most `y`", `R_y(s) = √(y² - (ℓ₋/2+s)²)`. -/
theorem r_le_Ry {x p q y : ℝ} (hx : Crit x) (hp : p ≤ y) (hq : q ≤ y) (p0 : 0 ≤ p) (q0 : 0 ≤ q) :
    √(rad2 x p q) ≤ Ry y |off x p q| := by
  have x0 : x ≠ 0 := by linarith [hx.1]
  have a := sq_left x0 p q
  have b := sq_right x0 p q
  have y0 : 0 ≤ y := p0.trans hp
  unfold Ry
  apply sqrt_le_sqrt
  have hx1 := hx.1
  have p2 : p ^ 2 ≤ y ^ 2 := by gcongr
  have q2 : q ^ 2 ≤ y ^ 2 := by gcongr
  rcases abs_cases (off x p q) with ⟨h, h0⟩ | ⟨h, h0⟩ <;> rw [h]
  · have : (2.463 / 2 + off x p q) ^ 2 ≤ (x / 2 + off x p q) ^ 2 := by gcongr; linarith
    linarith
  · have : (2.463 / 2 + -off x p q) ^ 2 ≤ (x / 2 - off x p q) ^ 2 := by
      have : (0:ℝ) ≤ 2.463 / 2 + -off x p q := by linarith
      have : 2.463 / 2 + -off x p q ≤ x / 2 - off x p q := by linarith
      gcongr
    linarith

end KeplerHand.Vol.Printed
