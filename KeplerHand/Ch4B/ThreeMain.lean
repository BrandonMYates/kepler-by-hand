module

public import KeplerHand.Ch4B.OneLowText

/-! Chapter 4, "One degree-three vertex `T` and one degree-four `X`": the cases `r = 0,…,3` together. -/

@[expose] public section

namespace KeplerHand
namespace Ch4B
open Finset SphereTri

/-- One vertex of degree three: there is a supported set with a large sum. -/
theorem three_good {T : SphereTri 13} (hs : T.SepThree) (he : T.excess = 4) (hI : T.NoIndepThree)
    (ho : ∀ a b c d, ({a, b, c} : Finset (Fin 13)) ∈ T.faces → ({a, b, d} : Finset (Fin 13)) ∈ T.faces →
      c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b → 5 ≤ T.deg c ∨ 5 ≤ T.deg d)
    {t : Fin 13} (ht : T.deg t = 3) : ∃ S, IsSupported T S ∧ T.GoodSum S := by
  obtain ⟨T', a, b, c, X, h⟩ := exists_del hs he ht
  by_cases ha : T'.deg a = 4 <;> by_cases hb : T'.deg b = 4 <;> by_cases hc : T'.deg c = 4
  · exact (h.not_three ha hb hc).elim
  · exact h.rot.rot.good he (h.rot.rot.two_case hc ha hb)
  · exact h.rot.good he (h.rot.two_case hb hc ha)
  · obtain ⟨p, q, m⟩ := h.one_case hI ho hb hc; exact h.good he m
  · exact h.good he (h.two_case ha hb hc)
  · obtain ⟨p, q, m⟩ := h.rot.one_case hI ho hc ha; exact h.good he m
  · obtain ⟨p, q, m⟩ := h.rot.rot.one_case hI ho ha hb; exact h.good he m
  · obtain ⟨p, q, m⟩ := h.one_case hI ho hb hc; exact h.good he m

end Ch4B
end KeplerHand
