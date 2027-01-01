module

public import KeplerHand.Contracts.Ch4A

/-! Chapter 4, "Four units of excess": a set of at most nine vertices that has all high vertices and
no low ones satisfies the numerical condition, since its degrees add up to `5|S| + 4`. -/

@[expose] public section

namespace KeplerHand
namespace Ch4B
open Finset

theorem sum_highs {T : SphereTri 13} (he : T.excess = 4) {S : Finset (Fin 13)}
    (hH : ∀ v, 6 ≤ T.deg v → v ∈ S) (h5 : ∀ v ∈ S, 5 ≤ T.deg v) :
    ∑ v ∈ S, T.deg v = 5 * S.card + 4 := by
  have h1 : ∑ v ∈ S, (T.deg v - 5) = 4 := by
    rw [← he, SphereTri.excess]
    refine sum_subset (subset_univ S) fun v _ hv => ?_
    have := mt (hH v) hv
    omega
  have h2 : ∑ v ∈ S, T.deg v = ∑ v ∈ S, ((T.deg v - 5) + 5) :=
    sum_congr rfl fun v hv => by have := h5 v hv; omega
  rw [h2, sum_add_distrib, h1, sum_const, smul_eq_mul]
  ring

theorem good_nine {T : SphereTri 13} (he : T.excess = 4) {S : Finset (Fin 13)}
    (hH : ∀ v, 6 ≤ T.deg v → v ∈ S) (h5 : ∀ v ∈ S, 5 ≤ T.deg v) (hc : S.card ≤ 9) :
    T.GoodSum S := by
  have := sum_highs he hH h5
  exact ⟨by omega, .inl (by omega)⟩

end Ch4B
end KeplerHand
