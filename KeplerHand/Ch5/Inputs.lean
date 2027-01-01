module

public import KeplerHand.Ch5.AdjFour
public import KeplerHand.Graph.NoSep
public import KeplerHand.Graph.Ring

/-! Chapter 5: the facts of Chapter 2, Appendix A, for twelve or thirteen vertices with at most two
exceptions: chordless four-cycles (`fourCycleTwo`), the count (A2) of the outside ring
(`ringCount`), and "two degree-four vertices cannot be adjacent" (`noAdjFour'`). -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand
open SphereTri

theorem fourCycleTwo {n : ℕ} (hn : n = 12 ∨ n = 13) : FourCycleTwo n :=
  fun T hT _ _ _ _ hac hbd hab hbc hcd hda nac nbd =>
    fourCycle_two T hn hT.1 hT.2 hab hbc hcd hda hac hbd nac nbd

theorem noAdjFour' {n : ℕ} (hn : n = 12 ∨ n = 13) : NoAdjFour n :=
  noAdjFour n hn noSepTriangle (fourCycleTwo hn)

theorem SphereTri.FewLow.good {n : ℕ} {T : SphereTri n} (hn : n = 12 ∨ n = 13) (hT : T.FewLow)
    (a : Fin n) : T.Good a := by
  refine ⟨hT.1, noSepTriangle n T (by omega) hT.1 hT.2, fun b c e h1 h2 h3 h5 h6 h7 h8 h9 => ?_⟩
  obtain ⟨x, x1, x2, x3, x5, x6⟩ := fourCycle_two T hn hT.1 hT.2 h1 h3.symm h5 h2.symm h7.symm h6
    (fun h => h9 h.symm) h8
  exact ⟨x, x1, x2, x3, x6, x5⟩

/-- (A2) with at most two exceptions. -/
theorem ringCount {n : ℕ} (hn : n = 12 ∨ n = 13) : RingCount n := by
  classical
  intro T hT A _
  have hE := card_E (T := T) (a := A)
  -- at least two vertices lie outside the star, by the degree sum
  have h2 : 2 ≤ (T.out A).card := by
    have hs := T.sum_deg
    have h1 : ∑ v ∈ Finset.univ.erase A, 5 ≤
        ∑ v ∈ Finset.univ.erase A, (T.deg v + if T.deg v = 4 then 1 else 0) :=
      Finset.sum_le_sum fun v _ => by have := hT.1 v; split_ifs <;> omega
    have h3 : ∑ v ∈ Finset.univ.erase A, (if T.deg v = 4 then 1 else 0) ≤ 2 := by
      refine (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans ?_
      rw [← Finset.card_filter]; convert hT.2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h4 := Finset.add_sum_erase Finset.univ T.deg (Finset.mem_univ A)
    omega
  have h := (hT.good hn A).ring_le eulerSides h2
  have hc : (Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card =
      ∑ v ∈ T.lk A, if T.deg v = 4 then 1 else 0 := by
    rw [← Finset.card_filter, lk, Finset.filter_filter]
  have h5 : ∑ v ∈ T.lk A, T.deg v + ∑ v ∈ T.lk A, (if T.deg v = 4 then 1 else 0) =
      5 * T.deg A + ∑ v ∈ T.lk A, (T.deg v - 5) := by
    rw [← card_R, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by have := hT.1 v; split_ifs <;> omega
  have e : ∑ v ∈ Finset.univ.filter (T.Adj A), (T.deg v - 5) = ∑ v ∈ T.lk A, (T.deg v - 5) := by
    unfold lk; congr!
  have hc' : (Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card + ∑ v ∈ T.lk A, T.deg v =
      5 * T.deg A + ∑ v ∈ T.lk A, (T.deg v - 5) := by rw [hc]; omega
  convert (show 2 * T.deg A + 1 + ∑ v ∈ Finset.univ.filter (T.Adj A), (T.deg v - 5) ≤
    n + (Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card by rw [e]; omega)

end KeplerHand
