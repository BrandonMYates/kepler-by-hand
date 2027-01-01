module

public import KeplerHand.Ch4B.Good
public import KeplerHand.Ch4A.Link
public import KeplerHand.Tri.Flag

/-! Chapter 4, "Four units of excess": a vertex `P` of degree seven. Every other high vertex `Q` is
adjacent to `P`. With `P`, these vertices and, for each, an opposite vertex of `PQ` which is not
low, one gets a supported set of at most five vertices. -/

@[expose] public section

namespace KeplerHand
namespace Ch4B
open Finset SphereTri

theorem seven_good {T : SphereTri 13} (hF : T.Flag) (he : T.excess = 4) (hI : T.NoIndepThree)
    (ho : ∀ a b c d, ({a, b, c} : Finset (Fin 13)) ∈ T.faces →
      ({a, b, d} : Finset (Fin 13)) ∈ T.faces → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d)
    {P : Fin 13} (hP : T.deg P = 7) : ∃ S, IsSupported T S ∧ T.GoodSum S := by
  classical
  have hadj : ∀ Q, Q ≠ P → 6 ≤ T.deg Q → T.Adj P Q := by
    intro Q hQP hQ
    by_contra hn
    have := hI {P, Q} (by
      intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab.1 rfl
      · exact hn hab
      · exact hn hab.symm4A
      · exact hab.1 rfl)
    rw [sum_pair hQP.symm] at this
    omega
  have hg : ∀ Q, ∃ g, Q ≠ P → 6 ≤ T.deg Q → T.Tri P Q g ∧ 5 ≤ T.deg g := by
    intro Q
    by_cases h : Q ≠ P ∧ 6 ≤ T.deg Q
    · obtain ⟨c, hc⟩ := (hadj Q h.1 h.2).tri
      obtain ⟨d, hdc, hd, -⟩ := hc.other
      rcases ho P Q c d hc hd hdc.symm (by omega) h.2 with h5 | h5
      · exact ⟨c, fun _ _ => ⟨hc, h5⟩⟩
      · exact ⟨d, fun _ _ => ⟨hd, h5⟩⟩
    · exact ⟨P, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose g hg using hg
  let H : Finset (Fin 13) := univ.filter fun Q => Q ≠ P ∧ 6 ≤ T.deg Q
  have mH : ∀ {Q}, Q ∈ H ↔ Q ≠ P ∧ 6 ≤ T.deg Q := by simp [H]
  have hH : H.card ≤ 2 := by
    have h1 : ∑ v ∈ insert P H, (T.deg v - 5) ≤ 4 := by
      rw [← he]; exact sum_le_sum_of_subset (subset_univ _)
    rw [sum_insert fun h => (mH.1 h).1 rfl] at h1
    have h2 : H.card ≤ ∑ v ∈ H, (T.deg v - 5) := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun v hv => by have := (mH.1 hv).2; omega
    omega
  let S : Finset (Fin 13) := insert P (H ∪ H.image g)
  have mS : ∀ {x}, x ∈ S ↔ x = P ∨ x ∈ H ∨ ∃ Q ∈ H, g Q = x := by simp [S]
  have sub : ∀ {Q}, Q ∈ H → ({P, Q, g Q} : Finset (Fin 13)) ⊆ S := by
    intro Q hQ x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mS.2 (.inl rfl)
    · exact mS.2 (.inr (.inl hQ))
    · exact mS.2 (.inr (.inr ⟨Q, hQ, rfl⟩))
  -- every other member lies with `P` on a face in `S`
  have face : ∀ x ∈ S, x ≠ P → T.Adj P x ∧ ∃ f ∈ T.faces, P ∈ f ∧ x ∈ f ∧ f ⊆ S := by
    intro x hx hxP
    rcases mS.1 hx with h | h | ⟨Q, h, rfl⟩
    · exact absurd h hxP
    · have h1 := (hg x (mH.1 h).1 (mH.1 h).2).1
      exact ⟨h1.adj, _, h1, by simp, by simp, sub h⟩
    · have h1 := (hg Q (mH.1 h).1 (mH.1 h).2).1
      exact ⟨h1.swap.adj, _, h1, by simp, by simp, sub h⟩
  refine ⟨S, ?_, good_nine he ?_ ?_ ?_⟩
  · intro a ha b hb hab
    by_cases haP : a = P
    · subst haP; exact (face b hb hab.1.symm).2
    by_cases hbP : b = P
    · subst hbP
      obtain ⟨-, f, hf, h1, h2, h3⟩ := face a ha haP
      exact ⟨f, hf, h2, h1, h3⟩
    refine ⟨{P, a, b}, hF P a b (face a ha haP).1 hab (face b hb hbP).1, by simp, by simp, ?_⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mS.2 (.inl rfl)
    · exact ha
    · exact hb
  · intro v hv
    by_cases h : v = P
    · exact mS.2 (.inl h)
    · exact mS.2 (.inr (.inl (mH.2 ⟨h, hv⟩)))
  · intro v hv
    rcases mS.1 hv with rfl | h | ⟨Q, h, rfl⟩
    · omega
    · have := (mH.1 h).2; omega
    · exact (hg Q (mH.1 h).1 (mH.1 h).2).2
  · have h1 := card_insert_le P (H ∪ H.image g)
    have h2 := card_union_le H (H.image g)
    have h3 := card_image_le (s := H) (f := g)
    change (insert P (H ∪ H.image g)).card ≤ 9
    omega

end Ch4B
end KeplerHand
