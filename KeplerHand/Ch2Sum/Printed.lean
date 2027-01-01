module

public import KeplerHand.Ch2Sum.Fourteen
public import KeplerHand.Numerics

/-! Chapter 2, section 2: the numbers printed in the summation argument, each as stated.
`Fourteen.lean` uses the common bounds 3.2283 and 3.228 where the text gives a separate, smaller
number for each case; here are those numbers. `mL d k q f` is `M*` at an `L` vertex of degree `d`
with `k` high neighbors, `q` successive pairs of them and `f` neighbors labelled `F`
(`mstar_low`), and `mH d k q` is `M*` at an `H` vertex (`mstar_high`). -/

@[expose] public section

namespace KeplerHand.Ch2

noncomputable def mL (d k q f : ℝ) : ℝ :=
  0.48 * d + 0.202 * k + 0.0375 * q + 0.566 * f - 0.46 * (d * Astar - 2 * Real.pi)
noncomputable def mH (d k q : ℝ) : ℝ :=
  0.38 * d + 0.330 * k - 0.090 * q - 0.04 * (d * Astar - 2 * Real.pi)

theorem mstar_low_eq {n : ℕ} {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v}
    (hv : l v = .L) : Mstar T l v =
      mL (T.deg v) (nbrs T (l · = .H) v) (pairs T (l · = .H) v) (nbrs T (l · = .F) v) :=
  mstar_low hl hv
theorem mstar_high_eq {n : ℕ} {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v}
    (hv : l v = .H) : Mstar T l v = mH (T.deg v) (nbrs T (l · = .H) v) (pairs T (l · = .H) v) :=
  mstar_high hl hv

theorem mL_mono {d k k' q q' f f' : ℝ} (hk : k ≤ k') (hq : q ≤ q') (hf : f ≤ f') :
    mL d k q f ≤ mL d k' q' f' := by unfold mL; linarith

/-- `-.12839 < Y₅ < -.12838` -/
theorem Y5_bounds : -0.12839 < Y 5 ∧ Y 5 < -0.12838 := by
  have h1 := Ggap_gt
  have h2 := Ggap_lt
  unfold Ggap at h1 h2
  unfold Y; push_cast; constructor <;> linarith
/-- `Y_d ≥ (d-5) Y₆` for `d ≥ 6`, since `A_* > Y₆` -/
theorem Y_ge {d : ℕ} (hd : 6 ≤ d) : ((d : ℝ) - 5) * Y 6 ≤ Y d := by
  have h : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := Ggap_gt
  unfold Ggap at h1
  unfold Y; push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ 2 * Real.pi - 5 * Astar)]

/-! ### Excess at least four -/

theorem slope_high : 0.330 < 0.38 - 0.04 * Astar := by linarith [Astar_lt]
/-- `H = 4`: the bound at a high vertex -/
theorem high_four : 0.08 * Real.pi + (0.38 - 0.04 * Astar) * (4 + 5) < 3.2283 := by
  linarith [Astar_gt, pi_lt]
/-- degrees three, four, five -/
theorem low_four {k q : ℝ} :
    (k ≤ 2 → q ≤ 1 → mL 3 k q 0 < 3.074) ∧ (k ≤ 3 → q ≤ 2 → mL 4 k q 0 < 3.227) ∧
    (k ≤ 3 → q ≤ 2 → mL 5 k q 0 < 3.141) := by
  have := Astar_gt
  have := pi_lt
  unfold mL
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> linarith
/-- `.7195 d - .46 Y_d` increases and is below `3.66` at five -/
theorem low_five : 0 < 0.7195 - 0.46 * Astar ∧ 0.7195 * 5 - 0.46 * Y 5 < 3.66 := by
  refine ⟨by linarith [Astar_lt], ?_⟩
  linarith [Y5_bounds.1]
/-- the high bound at five and its slope -/
theorem high_five : 0.08 * Real.pi + (0.38 - 0.04 * Astar) * (5 + 5) < 3.66 ∧
    0.38 - 0.04 * Astar < 0.331 := by
  constructor <;> linarith [Astar_gt, pi_lt]

/-! ### Excess two and three -/

theorem F_price : (6 : ℝ) * 0.536 = 3.216 := by norm_num
/-- `H = 2`, a low vertex of degree five with at most one neighbor `F` -/
theorem low_two : 3 * 0.48 + 2 * 0.763 - 0.46 * Y 5 < 3.03 := by linarith [Y5_bounds.1]
/-- `H = 3`, independent -/
theorem low_indep : 0.763 * 4 - 0.46 * Y 4 < 3.88 ∧ 0.763 * 5 - 0.46 * Y 5 < 3.88 := by
  constructor
  · unfold Y; push_cast; linarith [Astar_gt, pi_lt]
  · linarith [Y5_bounds.1]
/-- `H = 3`, a joined pair: the `H` price -/
theorem high_pair {k q : ℝ} (hk : k ≤ 1) (hq : 0 ≤ q) :
    mH 6 k q ≤ 6 * 0.38 + 0.330 - 0.04 * Y 6 ∧ 6 * 0.38 + 0.330 - 0.04 * Y 6 < 2.57 := by
  constructor
  · unfold mH Y; push_cast; linarith
  · unfold Y; push_cast; linarith [Astar_gt, pi_lt]
/-- a low vertex missing `F`, with `k ≤ 2`, `q ≤ 1` -/
theorem low_miss {k q : ℝ} (hk : k ≤ 2) (hq : q ≤ 1) : mL 4 k q 0 < 3 ∧ mL 5 k q 0 < 3 := by
  have := Astar_gt
  have := pi_lt
  unfold mL
  constructor <;> linarith
/-- a degree-five vertex seeing `F` and at most one `H` -/
theorem low_see : 0.48 + 2 * 0.581 + 2 * 0.763 - 0.46 * Y 5 < 3.228 := by
  linarith [Y5_bounds.1]

/-! ### The table, the edge term and the sum over the sphere -/

open Lab in
/-- (2.2), upper table -/
theorem weight_table : wt L = 1 ∧ wt H = 1.23 ∧ wt F = 1.46 ∧ sl L = 0.46 ∧ sl H = 0.04 ∧ sl F = 0 ∧
    ∀ l u, W l u = wt l + sl l * u := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
open Lab in
/-- (2.2), the price table; first argument: the corner itself -/
theorem price_table : price L L L = 0.48 ∧ price L H L = 0.581 ∧ price H L L = 0.38 ∧
    price L H H = 0.7195 ∧ price H H L = 0.545 ∧ price H H H = 0.62 ∧ price L F L = 0.763 ∧
    price F L L = 0.536 ∧ ∀ a b c, price a b c = price a c b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, price_symm⟩
open Lab in
/-- (2.3), the four rows, with `K = W_j + W_k` and `y = (b+c)/2`, and the coefficient `C` -/
theorem lam_table (b c : ℝ) :
    lam L L b c = 0.907 * (W L b + W L c) - 0.17 * ((b + c) / 2) ∧
    lam H L b c = 0.907 * (W H b + W L c) - 0.44 * ((b + c) / 2) ∧
    lam H H b c = (2.212 + 0.18 * ((b + c) / 2)) / (1 + (b + c) / 2) ^ (1 / 3 : ℝ) ∧
    lam F L b c = (2.218 + 0.14 * b + 0.36 * c) / (1 + (b + c) / 2) ^ (1 / 3 : ℝ) ∧
    (∀ j k, lam j k b c = lam k j c b) ∧
    ∀ j k t, Cedge j k b c t = max (W j b + W k c - lam j k b c * (1 + t) ^ (1 / 3 : ℝ)) 0 :=
  ⟨rfl, rfl, rfl, rfl, fun j k => lam_symm j k b c, fun _ _ _ => rfl⟩

/-- `A_* = arccos(1/3)` is the angle at three unit contacts, that is at three dots `1/2` -/
theorem Astar_contacts : contact 1 1 = 1 / 2 ∧ ang (1 / 2) (1 / 2) (1 / 2) = Astar := by
  refine ⟨by norm_num [contact], ?_⟩
  unfold ang Astar
  rw [Real.mul_self_sqrt (by norm_num)]; norm_num

/-- `C_i ≥ 0`, and it depends only on the edge and its endpoints -/
theorem C_edge (j k : Lab) (b c t : ℝ) : 0 ≤ Cedge j k b c t ∧ Cedge j k b c t = Cedge k j c b t :=
  ⟨le_max_right _ _, Cedge_symm j k b c t⟩

/-- the terms at a vertex other than the edge terms; `P` is the sum of the prices there -/
theorem vertex_terms (w s u P : ℝ) (d : ℕ) :
    (w + s * u) * (2 * Real.pi - d * Astar) + u * P = -w * Y d + (P - s * Y d) * u := by
  unfold Y; ring

/-- `H = 2 + ∑ [5 - d_i]₊` on fourteen vertices -/
theorem excess_fourteen (T : SphereTri 14) : T.excess = 2 + ∑ v, (5 - T.deg v) := by
  have h := sum_deg T
  have : ∑ v, T.deg v + ∑ v, (5 - T.deg v) = T.excess + ∑ _v : Fin 14, 5 := by
    unfold SphereTri.excess
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-! ### Excess at least four: counts and bounds -/

open Classical in
/-- among the `d` triangles at `v`, those with zero, one and two high neighbors number
`d - 2k + q`, `2(k - q)`, `q` (written without subtraction) -/
theorem triangle_counts {n : ℕ} (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) :
    pairs T (fun a => ¬ S a) v + 2 * nbrs T S v = T.deg v + pairs T S v ∧
    (T.faces.filter fun f => v ∈ f ∧ (∃ a ∈ f, a ≠ v ∧ S a) ∧ ∃ a ∈ f, a ≠ v ∧ ¬ S a).card
      + 2 * pairs T S v = 2 * nbrs T S v := by
  have h1 := count_split T S v
  have h1' : (T.faces.filter fun f => v ∈ f ∧ (∃ a ∈ f, a ≠ v ∧ S a) ∧
      ∃ a ∈ f, a ≠ v ∧ ¬ S a).card + 2 * pairs T S v = 2 * nbrs T S v := by convert h1
  refine ⟨?_, h1'⟩
  have h2 : T.deg v = pairs T S v + ((T.faces.filter fun f => v ∈ f ∧ (∃ a ∈ f, a ≠ v ∧ S a) ∧
      ∃ a ∈ f, a ≠ v ∧ ¬ S a).card + pairs T (fun a => ¬ S a) v) := by
    unfold SphereTri.deg pairs
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    by_cases hv : v ∈ f
    · obtain ⟨a, b, h1, h2, h3, rfl⟩ := face_form T hf hv
      by_cases ha : S a <;> by_cases hb : S b <;> simp [h1.symm, h2.symm, ha, hb]
    · simp [hv]
  omega

/-- `q ≤ k`, and `q ≤ k - 1` when `0 < k < d` -/
theorem q_bounds {n : ℕ} (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) :
    pairs T S v ≤ nbrs T S v ∧
      (0 < nbrs T S v → nbrs T S v < T.deg v → pairs T S v ≤ nbrs T S v - 1) :=
  ⟨pairs_le T S v, fun h0 h1 => by have := pairs_lt T S v h0 h1; omega⟩

/-- the right side of (2.5) is at least `B₁₄ + .23 H Y₆` when every high vertex is labelled `H` -/
theorem right_side (T : SphereTri 14) (l : Fin 14 → Lab)
    (hl : ∀ v, l v = if 6 ≤ T.deg v then .H else .L) :
    B 14 + 0.23 * T.excess * Y 6 ≤ B 14 + ∑ v, (wt (l v) - 1) * Y (T.deg v) := by
  have : 0.23 * T.excess * Y 6 ≤ ∑ v, (wt (l v) - 1) * Y (T.deg v) := by
    unfold SphereTri.excess
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : 6 ≤ T.deg v
    · rw [hl, ite_eq_left h]
      have := Y_ge h
      rw [Nat.cast_sub (by omega)]
      unfold wt; push_cast; linarith
    · rw [hl, ite_eq_right h, show T.deg v - 5 = 0 by omega]; simp [wt]
  linarith

/-- the bound at a high vertex, from `k ≤ H + 5 - d` -/
theorem high_bound {d k q H : ℝ} (hk : k ≤ H + 5 - d) (hq : 0 ≤ q) (hd : d ≤ H + 5) :
    mH d k q ≤ 0.08 * Real.pi + (0.38 - 0.04 * Astar) * (H + 5) := by
  unfold mH
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 slope_high.le)]
/-- `k ≤ H + 5 - d` at a high vertex -/
theorem high_count {n : ℕ} (T : SphereTri n) {v : Fin n} (hv : 6 ≤ T.deg v) :
    nbrs T (6 ≤ T.deg ·) v + T.deg v ≤ T.excess + 5 := by have := high_nbrs T v; omega
/-- `H ≥ 5`: the bound at a high vertex -/
theorem high_ge_five {H : ℝ} (hH : 5 ≤ H) :
    0.08 * Real.pi + (0.38 - 0.04 * Astar) * (H + 5) ≤ 3.66 + 0.331 * (H - 5) := by
  have := mul_nonneg (sub_nonneg.2 hH) (sub_nonneg.2 high_five.2.le)
  linarith [high_five.1]

/-! ### The numerical contradictions with (2.5), in the order of the text -/

theorem end_four : (0.52 : ℝ) * 3.2283 < 0.66448 + 0.92 * 1.10257 := by norm_num
theorem end_five {H : ℝ} (hH : 5 ≤ H) :
    0.52 * (3.66 + 0.331 * (H - 5)) < 0.66448 + 0.23 * H * 1.10257 := by linarith
theorem end_two : (0.52 : ℝ) * 3.216 < 0.66448 + 0.92 * 1.10257 := by norm_num
theorem end_indep : (0.52 : ℝ) * 3.88 < 0.66448 + 1.38 * 1.10257 := by norm_num
theorem end_pair : (0.52 : ℝ) * 3.228 < 0.66448 + 0.92 * 1.10257 := by norm_num
/-- the weights behind `.92`, `1.38` and `.92`: two `F`; three `F`; two `H` and one `F` -/
theorem end_weights : 2 * (1.46 - 1) = (0.92 : ℝ) ∧ 3 * (1.46 - 1) = (1.38 : ℝ) ∧
    (0.92 : ℝ) = 2 * (1.23 - 1) + (1.46 - 1) := by norm_num

end KeplerHand.Ch2
