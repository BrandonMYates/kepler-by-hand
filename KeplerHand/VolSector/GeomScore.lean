module

public import KeplerHand.VolSector.Angles
public import KeplerHand.VolSector.FlatStatements

/-! Chapter 23, section 3: relabelling the score, comparison with four contacts, the five kinds
of sector and the number of critical edges. -/

@[expose] public section

namespace KeplerHand.Vol

/-! ### The score does not depend on the labelling -/

theorem rad2_swap {x : ℝ} (hx : x ≠ 0) (p q : ℝ) : rad2 x q p = rad2 x p q := by
  unfold rad2 axial; field_simp; ring
theorem perp_swap {x : ℝ} (hx : x ≠ 0) (p q a b z : ℝ) :
    perp x q p b a z = perp x p q a b z := by
  unfold perp axial; field_simp; ring
theorem dih_s1 {x : ℝ} (hx : x ≠ 0) (p q a b z : ℝ) : dih x q p b a z = dih x p q a b z := by
  unfold dih; rw [rad2_swap hx p q, rad2_swap hx a b, perp_swap hx]
theorem dih_s2 (x p q a b z : ℝ) : dih x a b p q z = dih x p q a b z := by
  have : perp x a b p q z = perp x p q a b z := by unfold perp; ring
  unfold dih; rw [this, mul_comm (rad2 x a b)]
theorem tetW_s1 {x : ℝ} (hx : x ≠ 0) (p q a b z : ℝ) : tetW x q p b a z = tetW x p q a b z := by
  unfold tetW; rw [rad2_swap hx p q, rad2_swap hx a b, perp_swap hx]
theorem tetW_s2 (x p q a b z : ℝ) : tetW x a b p q z = tetW x p q a b z := by
  have : perp x a b p q z = perp x p q a b z := by unfold perp; ring
  unfold tetW; rw [this, mul_comm (rad2 x a b)]
theorem tetW_s3 {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (p a b z : ℝ) :
    tetW q p x z b a = tetW x p q a b z := by
  have k : ∀ {y : ℝ}, 0 < y → ∀ u, y * Real.sqrt u = Real.sqrt (y ^ 2 * u) := fun hy u => by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy.le]
  unfold tetW
  rw [k hx, k hq]
  congr 1
  unfold rad2 perp axial
  field_simp
  ring

theorem tetG_s1 {x p q a b z : ℝ} (hx : x ≠ 0) : tetG x q p b a z = tetG x p q a b z := by
  unfold tetG
  rw [tetW_s1 hx, dih_s1 hx, dih_s2 z p a q b x]; ring
theorem tetG_s2 {x p q a b z : ℝ} (hz : z ≠ 0) : tetG x a b p q z = tetG x p q a b z := by
  unfold tetG
  rw [tetW_s2, dih_s2 x p q a b z, dih_s1 hz p a q b x, dih_s2 a p z x b q, dih_s2 b q z x a p,
    dih_s2 p x q a z b, dih_s2 q x p b z a]; ring
theorem tetG_s3 {x p q a b z : ℝ} (hx : 0 < x) (hp : p ≠ 0) (hq : 0 < q) :
    tetG q p x z b a = tetG x p q a b z := by
  unfold tetG
  rw [tetW_s3 hx hq, dih_s1 hq.ne' x p b z a, dih_s1 hp x q a z b, dih_s1 hx.ne' p q a b z,
    dih_s2 b q z x a p]; ring

/-! ### The angle is largest when the spokes are contacts -/

theorem tt_mem {x z : ℝ} (hz : 0 ≤ z) : 0 ≤ tt x z ∧ tt x z ≤ Real.pi := by
  unfold tt
  have := Real.arctan_nonneg.2 (div_nonneg hz (Real.sqrt_nonneg (16 - x ^ 2 - z ^ 2)))
  have := Real.arctan_lt_pi_div_two (z / hh x z)
  unfold hh at *
  constructor <;> linarith

theorem cos_tt {x z : ℝ} (h : x ^ 2 + z ^ 2 < 16) :
    Real.cos (tt x z) = 1 - 2 * z ^ 2 / (16 - x ^ 2) := by
  have h1 : 0 < 16 - x ^ 2 - z ^ 2 := by linarith
  have h2 : hh x z ^ 2 = 16 - x ^ 2 - z ^ 2 := Real.sq_sqrt h1.le
  have h3 : (16 - x ^ 2) ≠ 0 := by nlinarith [sq_nonneg z]
  unfold tt
  rw [Real.cos_two_mul, Real.cos_sq_arctan, div_pow, h2]
  have : 1 + z ^ 2 / (16 - x ^ 2 - z ^ 2) = (16 - x ^ 2) / (16 - x ^ 2 - z ^ 2) := by
    field_simp; ring
  rw [this]; field_simp; ring

/-- `r² ≥ 4 - x²/4`: the corner projects between the ends of `x`. -/
theorem Corner.rad_ge {x p q : ℝ} (hx : 2 ≤ x) (h : Corner x p q) :
    (16 - x ^ 2) / 4 ≤ rad2 x p q := by
  have x0 : x ≠ 0 := by linarith
  have hs := h.sq_lt hx
  have e1 := sq_left x0 p q
  have e2 := sq_right x0 p q
  have p2 := h.1
  have q2 := h.2.1
  have P : 4 ≤ p ^ 2 := by nlinarith
  have Q : 4 ≤ q ^ 2 := by nlinarith
  have X : 4 ≤ x ^ 2 := by nlinarith
  have o1 : |off x p q| ≤ x := by
    rw [off, abs_div, abs_of_pos (show 0 < 2 * x by linarith), div_le_iff₀ (by linarith), abs_le]
    constructor <;> nlinarith
  obtain ⟨o2, o3⟩ := abs_le.1 o1
  rcases le_total 0 (off x p q) with h0 | h0 <;> nlinarith

/-- `θ ≤ t(x,z)` -/
theorem TetLen.dih_le {x p q a b z : ℝ} (h : TetLen x p q a b z) : dih x p q a b z ≤ tt x z := by
  have h2 := h.two_le
  have hs := h.sq_lt
  have hx : x ≠ 0 := by linarith
  have m := tt_mem (x := x) (z := z) (by linarith)
  rw [← Real.arccos_cos m.1 m.2]
  unfold dih
  refine Real.arccos_le_arccos ?_
  have R := h.corner.rad_ge h2.1
  have R' := h.corner'.rad_ge h2.1
  have p0 := h.corner.2.2.1
  have p0' := h.corner'.2.2.1
  have hs0 : 0 < Real.sqrt (rad2 x p q * rad2 x a b) := Real.sqrt_pos.2 (mul_pos p0 p0')
  have d : 0 < 16 - x ^ 2 := by linarith
  rw [cos_tt (by linarith), le_div_iff₀ hs0]
  have e := two_perp hx p q a b z
  have s1 := Real.sq_sqrt p0.le
  have s2 := Real.sq_sqrt p0'.le
  rw [Real.sqrt_mul p0.le] at hs0 ⊢
  set r := Real.sqrt (rad2 x p q)
  set r' := Real.sqrt (rad2 x a b)
  have k : (16 - x ^ 2) / 4 ≤ r * r' := by
    have := mul_le_mul R R' (by linarith) p0.le
    rw [← s1, ← s2] at this
    exact abs_le_of_sq_le_sq' (by nlinarith) hs0.le |>.2
  have k2 : z ^ 2 / 2 ≤ 2 * z ^ 2 / (16 - x ^ 2) * (r * r') := by
    have : 2 * z ^ 2 / (16 - x ^ 2) * ((16 - x ^ 2) / 4) = z ^ 2 / 2 := by
      field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left k (by positivity)
  nlinarith [sq_nonneg (r - r'), sq_nonneg (off x p q - off x a b)]

theorem lt_sqrt8 {i : ℝ} (h : i ^ 2 < 8) : i < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt h

/-! ### Counting long and critical edges -/

open Classical in
theorem filter_length (P : ℝ → Prop) (x p q a b z : ℝ) :
    ([x, p, q, a, b, z].filter (P ·)).length =
      (if P x then 1 else 0) + (if P p then 1 else 0) + (if P q then 1 else 0)
        + (if P a then 1 else 0) + (if P b then 1 else 0) + (if P z then 1 else 0) := by
  have : ∀ l : List ℝ, l.filter (P ·) = l.filter (fun i => decide (P i)) := fun _ => rfl
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split_ifs <;> simp

/-- There are at most three long edges. -/
theorem TetLen.longCount_le {x p q a b z : ℝ} (h : TetLen x p q a b z) :
    longCount x p q a b z ≤ 3 := by
  classical
  have h2 := h.two_le
  have k : ∀ i : ℝ, 2 ≤ i → 4 + 2.0688 * ((if 2.4635 ≤ i then 1 else 0 : ℕ) : ℝ) ≤ i ^ 2 := by
    intro i hi
    split_ifs with hl
    · push_cast; nlinarith
    · push_cast; nlinarith
  have := h.sum_lt
  have a1 := k x h2.1
  have a2 := k p h2.2.1
  have a3 := k q h2.2.2.1
  have a4 := k a h2.2.2.2.1
  have a5 := k b h2.2.2.2.2.1
  have a6 := k z h2.2.2.2.2.2
  unfold longCount
  rw [filter_length (fun i => 2.4635 ≤ i)]
  by_contra hc
  have hc' := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt (not_le.1 hc))
  push_cast at hc' a1 a2 a3 a4 a5 a6
  linarith

theorem two_le_longCount {x p q a b z : ℝ} (hx : Crit x) (hs : ¬ ShortSpokes p q a b) :
    2 ≤ longCount x p q a b z := by
  classical
  unfold longCount
  rw [filter_length (fun i => 2.4635 ≤ i), ite_eq_left hx.1]
  unfold ShortSpokes Short at hs
  by_cases h1 : 2.4635 ≤ p
  · rw [ite_eq_left h1]; omega
  by_cases h2 : 2.4635 ≤ q
  · rw [ite_eq_left h2]; omega
  by_cases h3 : 2.4635 ≤ a
  · rw [ite_eq_left h3]; omega
  by_cases h4 : 2.4635 ≤ b
  · rw [ite_eq_left h4]; omega
  exact absurd ⟨not_le.1 h1, not_le.1 h2, not_le.1 h3, not_le.1 h4⟩ hs

theorem sectorKinds : SectorKinds := by
  intro x p q a b z h hx
  by_cases hs : ShortSpokes p q a b
  · rcases lt_or_ge z 2.4635 with h1 | h1
    · exact .inl ⟨h, hx, hs, h1⟩
    rcases le_or_gt z 2.6508 with h2 | h2
    · exact .inr (.inl ⟨h, hx, hs, h1, h2⟩)
    · exact .inr (.inr (.inl ⟨h, hx, hs, h2⟩))
  · have a1 := two_le_longCount (z := z) hx hs
    have a2 := h.longCount_le
    rcases (show longCount x p q a b z = 2 ∨ longCount x p q a b z = 3 by omega) with h1 | h1
    · exact .inr (.inr (.inr (.inl ⟨h, hx, hs, h1⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h, hx, hs, h1⟩)))

theorem Short.not_crit {i : ℝ} (h : Short i) : ¬ Crit i := fun h' => absurd h'.1 (not_le.2 h)

theorem critCount_short {x p q a b z : ℝ} (hx : Crit x) (hs : ShortSpokes p q a b)
    (hz : ¬ Crit z) : critCount x p q a b z = 1 := by
  classical
  unfold critCount
  rw [filter_length Crit, ite_eq_left hx, ite_eq_right hs.1.not_crit, ite_eq_right hs.2.1.not_crit,
    ite_eq_right hs.2.2.1.not_crit, ite_eq_right hs.2.2.2.not_crit, ite_eq_right hz]
theorem critCount_H {x p q a b z : ℝ} (hx : Crit x) (hs : ShortSpokes p q a b)
    (hz : Crit z) : critCount x p q a b z = 2 := by
  classical
  unfold critCount
  rw [filter_length Crit, ite_eq_left hx, ite_eq_right hs.1.not_crit, ite_eq_right hs.2.1.not_crit,
    ite_eq_right hs.2.2.1.not_crit, ite_eq_right hs.2.2.2.not_crit, ite_eq_left hz]
theorem one_le_critCount {x p q a b z : ℝ} (hx : Crit x) : 1 ≤ critCount x p q a b z := by
  classical
  unfold critCount
  rw [filter_length Crit, ite_eq_left hx]; omega
theorem critCount_le_long (x p q a b z : ℝ) :
    critCount x p q a b z ≤ longCount x p q a b z := by
  classical
  unfold critCount longCount
  rw [filter_length Crit, filter_length (fun i => 2.4635 ≤ i)]
  have k : ∀ i : ℝ, (if Crit i then 1 else 0) ≤ (if 2.4635 ≤ i then 1 else 0 : ℕ) := fun i => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · exact Nat.zero_le _
    · exact le_rfl
  have := k x; have := k p; have := k q; have := k a; have := k b; have := k z
  omega

theorem betaCorr_of_not {x p q a b z : ℝ} (h : ¬ (Crit z ∧ ShortSpokes p q a b)) :
    betaCorr x p q a b z = 0 := by
  unfold betaCorr
  rw [ite_eq_right fun h' => h ⟨h'.2.1, h'.2.2⟩]

theorem bump_sub (x z : ℝ) : bump x - bump z = kap * ((z - 2.52) ^ 2 - (x - 2.52) ^ 2) := by
  unfold bump kap; ring

/-- In `Q` and `S` the charge is the score. -/
theorem charge_short {x p q a b z : ℝ} (hx : Crit x) (hs : ShortSpokes p q a b)
    (hz : ¬ Crit z) : charge x p q a b z = tetG x p q a b z := by
  unfold charge
  rw [critCount_short hx hs hz, betaCorr_of_not fun h => hz h.1]; simp
/-- In `H` the score is shared and the bump enters. -/
theorem charge_H {x p q a b z : ℝ} (hx : Crit x) (hs : ShortSpokes p q a b) (hz : Crit z) :
    charge x p q a b z =
      tetG x p q a b z / 2 + kap * ((z - 2.52) ^ 2 - (x - 2.52) ^ 2) := by
  unfold charge betaCorr
  rw [critCount_H hx hs hz, ite_eq_left ⟨hx, hz, hs⟩, bump_sub]; norm_num
/-- With a long spoke there is no correction. -/
theorem charge_A {x p q a b z : ℝ} (hs : ¬ ShortSpokes p q a b) :
    charge x p q a b z = tetG x p q a b z / critCount x p q a b z := by
  unfold charge
  rw [betaCorr_of_not fun h => hs h.2, add_zero]

end KeplerHand.Vol
