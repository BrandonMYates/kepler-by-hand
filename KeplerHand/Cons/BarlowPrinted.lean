module

public import KeplerHand.Cons.Barlow
public import KeplerHand.Cons.Thirteen
public import KeplerHand.Numerics

/-! The numbers printed in the proof of Theorem 24.2, and its input Corollary 24.1 (b).
`A = arccos (1/3)`, `B = π - A`. -/

@[expose] public section

open Real
namespace KeplerHand.Cons.Barlow

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- "the dot products are `1/2` or below `1 - 1.26²/2 < .207`" -/
theorem printed_dot : (1 : ℝ) - 1.26 ^ 2 / 2 < 0.207 := by norm_num

theorem cos_A : cos Astar = 1 / 3 := cos_arccos (by norm_num) (by norm_num)
theorem A_pos : 0 < Astar := arccos_pos.2 (by norm_num)
theorem A_lt : Astar < π / 2 := arccos_lt_pi_div_two.2 (by norm_num)

/-- "They lie on the circle of radius `√3` about the midpoint of `vw` in the plane perpendicular
to `vw`." -/
theorem on_circle {v w y : V3} (h : dist v w = 2) (h1 : dist y v = 2) (h2 : dist y w = 2) :
    dist y ((1 / 2 : ℝ) • (v + w)) = √3 ∧ ⟪y - (1 / 2 : ℝ) • (v + w), w - v⟫ = 0 := by
  have e0 := touch_iff.1 h
  have e1 := touch_iff.1 h1
  have e2 := touch_iff.1 h2
  have k0 : ⟪y - v - (y - w), y - v - (y - w)⟫ = 4 := by
    rw [show y - v - (y - w) = -(v - w) by abel, inner_neg_neg]; exact e0
  have a1 : y - (1 / 2 : ℝ) • (v + w) = (1 / 2 : ℝ) • ((y - v) + (y - w)) := by module
  have a2 : w - v = (y - v) - (y - w) := by abel
  rw [dist_eq_norm, a1, a2]
  generalize y - v = p at *
  generalize y - w = q at *
  simp only [inner_sub_left, inner_sub_right, real_inner_comm q p] at k0
  constructor
  · rw [eq_comm, sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _), ← sq,
      ← real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      real_inner_comm q p]
    linarith
  · simp only [real_inner_smul_left, inner_add_left, inner_sub_right, real_inner_comm q p]
    linarith

/-- The dot product of two directions with contact `1/2` to a third, seen from it at the angle `θ`,
is `1/4 + (3/4) cos θ`. The gaps `A`, `B`, `A + B`, `2A`, `2B` give the values in `GapsAt`. -/
theorem gap_dots : (1 / 4 + 3 / 4 * cos Astar = 1 / 2) ∧ (1 / 4 + 3 / 4 * cos (π - Astar) = 0) ∧
    (1 / 4 + 3 / 4 * cos (Astar + (π - Astar)) = -1 / 2) ∧
    (1 / 4 + 3 / 4 * cos (Astar + Astar) = -1 / 3) ∧
    (1 / 4 + 3 / 4 * cos ((π - Astar) + (π - Astar)) = -1 / 3) := by
  have h2 : cos (Astar + Astar) = -7 / 9 := by rw [← two_mul, cos_two_mul, cos_A]; norm_num
  have h3 : cos ((π - Astar) + (π - Astar)) = -7 / 9 := by
    rw [← two_mul, cos_two_mul, cos_pi_sub, cos_A]; norm_num
  refine ⟨by rw [cos_A]; norm_num, by rw [cos_pi_sub, cos_A]; norm_num, ?_, by rw [h2]; norm_num,
    by rw [h3]; norm_num⟩
  rw [add_sub_cancel, cos_pi]; norm_num

/-- "the chord `2√3 sin(θ/2)` equals `2` at `θ = A`", and at no other angle up to `π` -/
theorem chord_eq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : 2 * √3 * sin (θ / 2) = 2 ↔ θ = Astar := by
  have s0 : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have := cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero)] at this
    rw [this, cos_sq']; ring
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have e : θ = Astar ↔ cos θ = 1 / 3 := by
    rw [← cos_A]
    exact ⟨fun h => by rw [h], fun h => injOn_cos ⟨h0, h1⟩ ⟨A_pos.le, by linarith [A_lt, pi_pos]⟩ h⟩
  rw [e, hc]
  constructor
  · intro h
    have : (2 * √3 * sin (θ / 2)) ^ 2 = 4 := by rw [h]; norm_num
    rw [mul_pow, mul_pow, h3] at this; linarith
  · intro h
    have h4 : (2 * √3 * sin (θ / 2)) ^ 2 = 2 ^ 2 := by rw [mul_pow, mul_pow, h3]; linarith
    exact (pow_left_inj₀ (by positivity) (by norm_num) two_ne_zero).1 h4

/-- "one gap `A` and one gap `B`, because `2A < π < 3A` and `2B > π`" -/
theorem semicircle : 2 * Astar < π ∧ π < 3 * Astar ∧ π < 2 * (π - Astar) := by
  have h1 := A_lt
  refine ⟨by linarith, ?_, by linarith⟩
  have : π / 3 < Astar := by
    have h : arccos (1 / 2) = π / 3 := by
      rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
    rw [← h]
    exact strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  linarith

/-- "`√(2/3 + 4/3) = √2`", from the distances `½√(8/3)` and `2/√3` -/
theorem covering_radius : √((1 / 2 * √(8 / 3)) ^ 2 + (2 / √3) ^ 2) = √2 ∧
    (1 / 2 * √(8 / 3)) ^ 2 = 2 / 3 ∧ (2 / √3) ^ 2 = 4 / 3 := by
  have h1 : (1 / 2 * √(8 / 3)) ^ 2 = 2 / 3 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
  have h2 : (2 / √3) ^ 2 = 4 / 3 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  exact ⟨by rw [h1, h2]; norm_num, h1, h2⟩

/-- The right half of the figure "the four common neighbors of two touching balls": the drawn positions
`0, 70.53, 180, 250.53` have gaps `A, B, A, B` and `0, 70.53, 180, 289.47` have gaps `A, B, B, A`, in
degrees rounded to two places. The thick chords are the gaps `A`. -/
theorem figure_angles : |Astar * 180 / π - 70.53| < 0.005 ∧ |(π + Astar) * 180 / π - 250.53| < 0.005 ∧
    |(2 * π - Astar) * 180 / π - 289.47| < 0.005 := by
  have a1 := Astar_gt
  have a2 := Astar_lt
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have h : 70.525 < Astar * 180 / π ∧ Astar * 180 / π < 70.535 := by
    rw [lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
    constructor <;> linarith
  have e1 : (π + Astar) * 180 / π = 180 + Astar * 180 / π := by field_simp
  have e2 : (2 * π - Astar) * 180 / π = 360 - Astar * 180 / π := by field_simp; ring
  rw [e1, e2]
  refine ⟨abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩, abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩,
    abs_lt.2 ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- Corollary 24.1 (b) in the form used here. -/
theorem cor1b (h13 : ThirteenBound) : Cor1b := by
  intro V hV v hv h12 w hw hwv hd
  have fin : (touching V v).Finite := Set.finite_of_ncard_ne_zero (by rw [h12]; norm_num)
  have := thirteenth_far h13 hV hv fin.toFinset (fun x hx => (fin.mem_toFinset.1 hx).1)
    (by rw [← Set.ncard_eq_toFinset_card _ fin]; exact h12)
    (fun x hx => by rw [dist_comm]; exact (fin.mem_toFinset.1 hx).2) hw hwv
    (fun h => hd (fin.mem_toFinset.1 h).2)
  rwa [dist_comm]

/-- **Theorem 24.2** from Theorem B (through Corollary 24.1) and Theorem 24.1. -/
theorem barlow_of_shell (h13 : ThirteenBound) (h2 : ShellTheorem) : BarlowTheorem :=
  barlowTheorem (cor1b h13) fun v hv => (h2 v hv).2

end KeplerHand.Cons.Barlow
