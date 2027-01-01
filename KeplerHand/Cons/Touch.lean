module

public import KeplerHand.Cons.BallArea
public import KeplerHand.Contracts.Cons
public import KeplerHand.Contracts.Iso

/-! Corollary E: a packing of `n ≥ 1` balls has less than `6 n - 1.383 n^(2/3)` touching pairs.
The proof is the one printed in Section 24, "Touching pairs". -/

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace KeplerHand
namespace Cons

/-- the centers of the balls that touch the ball at `v` -/
noncomputable def nbrs (S : Finset V3) (v : V3) : Finset V3 := {w ∈ S | dist v w = 2}

theorem mem_nbrs {S : Finset V3} {v w : V3} : w ∈ nbrs S v ↔ w ∈ S ∧ dist v w = 2 := by simp [nbrs]

/-- the direction from `v` to a touching neighbor -/
noncomputable def half (v w : V3) : V3 := (2⁻¹ : ℝ) • (w - v)

theorem norm_half {v w : V3} (h : dist v w = 2) : ‖half v w‖ = 1 := by
  rw [half, norm_smul, ← dist_eq_norm, dist_comm, h]; norm_num

theorem dist_half (v w w' : V3) : dist (half v w) (half v w') = dist w w' / 2 := by
  rw [half, half, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, ← dist_eq_norm]
  norm_num; ring

section
variable {S : Finset V3} (hS : Separated (S : Set V3)) {v : V3}
include hS

theorem one_le_half {w w' : V3} (h : w ∈ nbrs S v) (h' : w' ∈ nbrs S v) (hne : w ≠ w') :
    1 ≤ dist (half v w) (half v w') := by
  rw [dist_half]
  linarith [hS (mem_nbrs.1 h).1 (mem_nbrs.1 h').1 hne]

omit hS in
/-- a list of `d ≤ d_v` directions of touching neighbors -/
theorem exists_dirs {d : ℕ} (h : d ≤ (nbrs S v).card) : ∃ w : Fin d → V3,
    (∀ i, w i ∈ nbrs S v) ∧ ∀ i j, i ≠ j → w i ≠ w j := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq h
  let e := (T.equivFinOfCardEq hc).symm
  exact ⟨fun i => e i, fun i => hT (e i).2, fun i j hij he => hij (e.injective (Subtype.ext he))⟩

/-- at most twelve balls touch a ball -/
theorem card_nbrs_le (h13 : ThirteenBound) : (nbrs S v).card ≤ 12 := by
  by_contra hc
  obtain ⟨w, hw, hne⟩ := exists_dirs (S := S) (v := v) (d := 13) (by omega)
  have n1 : ∀ i, ‖half v (w i)‖ = 1 := fun i => norm_half (mem_nbrs.1 (hw i)).2
  have := h13 (fun i => half v (w i)) ⟨fun i => (n1 i).ge, fun i => by rw [n1]; norm_num,
    fun i j hij => one_le_half hS (hw i) (hw j) (hne i j hij)⟩
  simp only [U, lift, n1] at this
  norm_num at this

omit hS in
/-- the point `v + r u` is inside the ball of a touching neighbor when `u · w > .63` -/
theorem exposed_subset {u : sphere (0 : V3) 1} (hu : u ∈ exposed S (1 / 0.63) v) {w : V3}
    (hw : w ∈ nbrs S v) : ⟪(u : V3), half v w⟫ < 0.63 := by
  obtain ⟨h1, h2⟩ := mem_nbrs.1 hw
  have hne : w ≠ v := by rintro rfl; simp at h2
  have h := (lt_dist_iff (by norm_num) (norm_eq_of_mem_sphere u)).1 (hu w h1 hne)
  rw [← dist_eq_norm, dist_comm, h2] at h
  rw [half, inner_smul_right]
  norm_num at h ⊢
  linarith

/-- twelve touching neighbors leave nothing exposed: the point `1.26 u` would be a thirteenth -/
theorem exposed_twelve (h13 : ThirteenBound) (h : (nbrs S v).card = 12) :
    exposed S (1 / 0.63) v = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun u hu => ?_
  obtain ⟨w, hw, hne⟩ := exists_dirs (S := S) (v := v) (d := 12) h.ge
  have n1 : ∀ i, ‖half v (w i)‖ = 1 := fun i => norm_half (mem_nbrs.1 (hw i)).2
  have hu1 := norm_eq_of_mem_sphere u
  have n2 : ‖(1.26 : ℝ) • (u : V3)‖ = 1.26 := by rw [norm_smul, hu1]; norm_num
  have far : ∀ i, 1 ≤ dist ((1.26 : ℝ) • (u : V3)) (half v (w i)) := fun i => by
    have a := exposed_subset hu (hw i)
    -- `|1.26 u - w|² = 2.5876 - 2.52 u · w`
    have b : dist ((1.26 : ℝ) • (u : V3)) (half v (w i)) ^ 2
        = 2.5876 - 2.52 * ⟪(u : V3), half v (w i)⟫ := by
      rw [dist_eq_norm, norm_sub_sq_real, n2, n1, inner_smul_left]; simp; ring
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [b]; linarith
  have := h13 (Fin.cons ((1.26 : ℝ) • (u : V3)) fun i => half v (w i)) ⟨fun i => ?_, fun i => ?_,
    fun i j hij => ?_⟩
  · simp only [U, lift, Fin.sum_univ_succ (n := 12), Fin.cons_zero, Fin.cons_succ, n1, n2] at this
    norm_num at this
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, n2]; norm_num
    · rw [Fin.cons_succ, n1]
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, n2]
    · rw [Fin.cons_succ, n1]; norm_num
  · revert hij
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => absurd rfl h
    · intro _; simpa using far j
    · intro _; rw [dist_comm]; simpa using far i
    · intro h
      simpa using one_le_half hS (hw i) (hw j) (hne i j fun e => h (by rw [e]))

/-- the exposed area at `v` is at most `2.2026 (12 - d_v)` -/
theorem exposed_le (h13 : ThirteenBound) (hE : ExposedArea) :
    sphereArea.real (exposed S (1 / 0.63) v) ≤ 2.2026 * (12 - (nbrs S v).card) := by
  rcases (card_nbrs_le hS h13 (v := v)).eq_or_lt with h | h
  · rw [exposed_twelve hS h13 h, h]; simp
  · obtain ⟨w, hw, hne⟩ := exists_dirs (S := S) (v := v) le_rfl
    have n1 : ∀ i, ‖half v (w i)‖ = 1 := fun i => norm_half (mem_nbrs.1 (hw i)).2
    refine le_trans ?_ (hE _ (fun i => half v (w i)) (by omega) n1 fun i j hij => ?_).le
    · exact measureReal_mono fun u hu i => exposed_subset hu (hw i)
    · have a := one_le_half hS (hw i) (hw j) (hne i j hij)
      have b : dist (half v (w i)) (half v (w j)) ^ 2 = 2 - 2 * ⟪half v (w i), half v (w j)⟫ := by
        rw [dist_eq_norm, norm_sub_sq_real, n1, n1]; ring
      have : 1 ≤ dist (half v (w i)) (half v (w j)) ^ 2 := one_le_pow₀ a
      linarith

/-- the volume of `W` is at least `4 √2 n` -/
theorem volume_W (hF : FiniteUnion) :
    4 * √2 * S.card ≤ volume.real (ballUnion S (1 / 0.63)) := by
  refine (hF S hS).trans (measureReal_mono (biUnion_mono (fun _ h => h) fun v _ => ?_)
    (ballUnion_ne_top _ _))
  refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

end

/-- `15.353 < (36 π)^(1/3) (4 √2)^(2/3)`; the cube of the right side is `1152 π` -/
theorem const_lt : 15.353 < (36 * Real.pi) ^ (1 / 3 : ℝ) * (4 * √2) ^ (2 / 3 : ℝ) := by
  have h : ((36 * Real.pi) ^ (1 / 3 : ℝ) * (4 * √2) ^ (2 / 3 : ℝ)) ^ 3 = 1152 * Real.pi := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    norm_num
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [h]
  have := Real.pi_gt_d4
  norm_num at this ⊢
  linarith

/-- `∑ (12 - d_v) > 2.766 n^(2/3)` -/
theorem sum_deficit_gt (h13 : ThirteenBound) (hF : FiniteUnion) (hE : ExposedArea) (hI : Iso.IsoBalls')
    {S : Finset V3} (hS : Separated (S : Set V3)) (hn : S.Nonempty) :
    2.766 * (S.card : ℝ) ^ (2 / 3 : ℝ) < ∑ v ∈ S, (12 - ((nbrs S v).card : ℝ)) := by
  have n0 : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  have np : 0 < (S.card : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have a := hI S hn (1 / 0.63) (by norm_num) _ (hasDerivWithinAt_volume S (by norm_num))
  have b : (4 * √2) ^ (2 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)
      ≤ volume.real (ballUnion S (1 / 0.63)) ^ (2 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) n0.le]
    exact Real.rpow_le_rpow (by positivity) (volume_W hS hF) (by norm_num)
  have c : boundaryArea S (1 / 0.63) ≤ 2.2026 / 0.3969 * ∑ v ∈ S, (12 - ((nbrs S v).card : ℝ)) := by
    have := Finset.sum_le_sum fun v (_ : v ∈ S) => exposed_le hS h13 hE (v := v)
    rw [← Finset.mul_sum] at this
    unfold boundaryArea
    norm_num at this ⊢
    linarith
  have d := mul_lt_mul_of_pos_right const_lt np
  have e := mul_le_mul_of_nonneg_left b (show 0 ≤ (36 * Real.pi) ^ (1 / 3 : ℝ) by positivity)
  have f : 15.353 * (S.card : ℝ) ^ (2 / 3 : ℝ)
      < 2.2026 / 0.3969 * ∑ v ∈ S, (12 - ((nbrs S v).card : ℝ)) := by
    refine (d.trans_le ?_).trans_le (a.trans c)
    rw [mul_assoc]; exact e
  norm_num at f ⊢
  linarith

open Classical in
/-- the touching pairs, as unordered pairs -/
noncomputable def pairs (S : Finset V3) : Finset (Finset V3) :=
  {e ∈ S.powersetCard 2 | ∃ v w, e = {v, w} ∧ dist v w = 2}

theorem card_pairs (S : Finset V3) : (pairs S).card = touchingPairs S := by
  unfold pairs touchingPairs touchingPairsR
  congr 1
  ext e
  simp only [Finset.mem_filter, mul_one]

open Classical in
/-- every touching pair is counted at both of its ends -/
theorem sum_nbrs (S : Finset V3) : ∑ v ∈ S, (nbrs S v).card = 2 * (pairs S).card := by
  have h1 : ∀ v ∈ S, (nbrs S v).card = {e ∈ pairs S | v ∈ e}.card := by
    intro v hv
    refine Finset.card_bij (fun w _ => {v, w}) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw, hd⟩ := mem_nbrs.1 hw
      have hne : v ≠ w := by rintro rfl; simp at hd
      simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨?_, Finset.card_pair hne⟩, v, w, rfl, hd⟩, by simp⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hv
      · rwa [Finset.mem_singleton.1 hx]
    · intro w hw w' hw' h
      obtain ⟨-, hd⟩ := mem_nbrs.1 hw
      have hne : w ≠ v := by rintro rfl; simp at hd
      have : w ∈ ({v, w'} : Finset V3) := h ▸ (by simp : w ∈ ({v, w} : Finset V3))
      simpa [hne] using this
    · intro e he
      simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard] at he
      obtain ⟨⟨⟨hs, -⟩, a, b, rfl, hd⟩, hv'⟩ := he
      have ha : a ∈ S := hs (by simp)
      have hb : b ∈ S := hs (by simp)
      rcases Finset.mem_insert.1 hv' with rfl | h
      · exact ⟨b, mem_nbrs.2 ⟨hb, hd⟩, rfl⟩
      · rw [Finset.mem_singleton] at h; subst h
        exact ⟨a, mem_nbrs.2 ⟨ha, by rwa [dist_comm]⟩, Finset.pair_comm _ _⟩
  rw [Finset.sum_congr rfl h1]
  refine (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := pairs S) (fun v e => v ∈ e)).trans ?_
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard] at he
  rw [← he.1.2]
  congr 1
  ext x
  simp only [Finset.bipartiteBelow, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨he.1.1 h, h⟩⟩

/-- **Corollary E**, for unit balls, from Theorem B (thirteen points), Theorem A, Lemma 24.1 and the
isoperimetric inequality -/
theorem corollaryE1_of (h13 : ThirteenBound) (hF : FiniteUnion) (hE : ExposedArea)
    (hI : Iso.IsoBalls') : CorollaryE1 := by
  intro S hn hS
  have h := sum_deficit_gt h13 hF hE hI hS hn
  have e : ∑ v ∈ S, ((nbrs S v).card : ℝ) = 2 * touchingPairs S := by
    rw [← card_pairs]; exact_mod_cast sum_nbrs S
  rw [Finset.sum_sub_distrib, e, Finset.sum_const, nsmul_eq_mul] at h
  norm_num at h ⊢
  linarith

end Cons
end KeplerHand
