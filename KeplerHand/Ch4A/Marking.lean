module

public import KeplerHand.Ch4A.Link

/-! Chapter 4, "What a failed marking would force". Mark all low vertices, then an ordinary
end of any defect as long as possible. `S` is the set of unmarked vertices. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n}

/-- What the marking rule keeps true. -/
structure MarkInv (T : SphereTri n) (S : Finset (Fin n)) : Prop where
  high : ∀ v, 6 ≤ T.deg v → v ∈ S
  low : ∀ v ∈ S, 5 ≤ T.deg v
  /-- a marked ordinary vertex has no three consecutive unmarked neighbors -/
  three : ∀ u, u ∉ S → T.deg u = 5 → ∀ a b c, T.Tri u a b → T.Tri u b c → a ≠ c →
    ¬ (a ∈ S ∧ b ∈ S ∧ c ∈ S)
  /-- the picture at a marked ordinary vertex opposite a high edge -/
  pic : ∀ v, v ∉ S → T.deg v = 5 → ∀ P Q, 6 ≤ T.deg P → 6 ≤ T.deg Q → T.Tri v P Q →
    ∃ y R x, T.Link5 v P Q y R x ∧ T.deg x < 5 ∧ T.deg y < 5 ∧ 5 ≤ T.deg R

/-- One step of the marking: `a` is an ordinary end of a defect `a b`. -/
theorem MarkInv.step {S : Finset (Fin n)} (h : MarkInv T S) {a b : Fin n} (ha : a ∈ S)
    (hb : b ∈ S) (hab : T.Adj a b) (hd : T.deg a = 5) (hdef : ∀ c, T.Tri a b c → c ∉ S) :
    MarkInv T (S.erase a) := by
  obtain ⟨y, hy⟩ := hab.tri
  obtain ⟨r, s, x, L⟩ := exists_link5 hd hy
  have hyS := hdef _ L.pq
  have hxS := hdef _ L.tp.swap
  have nd := L.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  -- near `a` the unmarked vertices are among `b, r, s`
  have near : ∀ p q t, T.Tri a p q → T.Tri a q t → p ≠ t → ¬ (p ∈ S ∧ q ∈ S ∧ t ∈ S) := by
    rintro p q t h1 h2 hpt ⟨hp, hq, ht⟩
    have h1 := h1.swap
    rcases L.mem h2 with rfl | rfl | rfl | rfl | rfl
    · exact hdef _ h1 hp
    · exact hyS hq
    · have e1 := L.rot.rot.nb h1
      have e2 := L.rot.rot.nb h2
      rcases e1 with rfl | rfl
      · rcases e2 with rfl | rfl
        exacts [hpt rfl, hyS ht]
      · exact hyS hp
    · have e1 := L.rot.rot.rot.nb h1
      have e2 := L.rot.rot.rot.nb h2
      rcases e1 with rfl | rfl
      · exact hxS hp
      · rcases e2 with rfl | rfl
        exacts [hxS ht, hpt rfl]
    · exact hxS hq
  refine ⟨fun v hv => ?_, fun v hv => h.low v (Finset.mem_of_mem_erase hv), ?_, ?_⟩
  · refine Finset.mem_erase.2 ⟨?_, h.high v hv⟩
    rintro rfl; omega
  · intro u hu hdu p q t h1 h2 hpt h3
    have h3' : p ∈ S ∧ q ∈ S ∧ t ∈ S :=
      ⟨Finset.mem_of_mem_erase h3.1, Finset.mem_of_mem_erase h3.2.1,
        Finset.mem_of_mem_erase h3.2.2⟩
    by_cases hua : u = a
    · subst hua; exact near p q t h1 h2 hpt h3'
    · exact h.three u (fun hh => hu (Finset.mem_erase.2 ⟨hua, hh⟩)) hdu p q t h1 h2 hpt h3'
  · intro v hv hdv P Q hP hQ hvPQ
    by_cases hva : v = a
    swap
    · exact h.pic v (fun hh => hv (Finset.mem_erase.2 ⟨hva, hh⟩)) hdv P Q hP hQ hvPQ
    subst hva
    obtain ⟨y', R, x', L'⟩ := exists_link5 hd hvPQ
    have hPS := h.high P hP
    have hQS := h.high Q hQ
    have nd' := L'.nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at nd'
    have hR : b = R := by
      rcases L'.mem hy with e | e | e | e | e
      · subst e; exact absurd hQS (hdef _ L'.pq)
      · subst e; exact absurd hPS (hdef _ L'.pq.swap)
      · subst e; exact absurd hQS (hdef _ L'.qr.swap)
      · exact e
      · subst e; exact absurd hPS (hdef _ L'.tp)
    subst hR
    have hy' := hdef _ L'.rs.swap
    have hx' := hdef _ L'.st
    refine ⟨y', b, x', L', ?_, ?_, h.low b hb⟩
    · by_contra hc
      have h5 : T.deg x' = 5 := by
        by_contra h6; exact hx' (h.high _ (by omega))
      exact h.three x' hx' h5 P v b L'.tp.rot L'.st.rot.rot
        (by tauto) ⟨hPS, ha, hb⟩
    · by_contra hc
      have h5 : T.deg y' = 5 := by
        by_contra h6; exact hy' (h.high _ (by omega))
      exact h.three y' hy' h5 Q v b L'.qr.rot.rot.swap L'.rs.rot.swap
        (by tauto) ⟨hQS, ha, hb⟩

/-- The marking rule ends. Only high edges can remain as defects, with the picture `pic` at any
ordinary vertex opposite such an edge. -/
theorem exists_marking (T : SphereTri n) : ∃ S : Finset (Fin n), MarkInv T S ∧
    ∀ a ∈ S, ∀ b ∈ S, T.Adj a b → (∀ c, T.Tri a b c → c ∉ S) → 6 ≤ T.deg a ∧ 6 ≤ T.deg b := by
  have key : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → MarkInv T S →
      ∃ S : Finset (Fin n), MarkInv T S ∧ ∀ a ∈ S, ∀ b ∈ S, T.Adj a b →
        (∀ c, T.Tri a b c → c ∉ S) → 6 ≤ T.deg a ∧ 6 ≤ T.deg b := by
    intro k
    induction k with
    | zero =>
      intro S hS h
      refine ⟨S, h, fun a ha => ?_⟩
      rw [Finset.card_eq_zero.1 hS] at ha; simp at ha
    | succ k ih =>
      intro S hS h
      by_cases hc : ∃ a ∈ S, ∃ b ∈ S, T.Adj a b ∧ (∀ c, T.Tri a b c → c ∉ S) ∧ T.deg a = 5
      · obtain ⟨a, ha, b, hb, hab, hdef, hd⟩ := hc
        exact ih _ (by rw [Finset.card_erase_of_mem ha, hS]; rfl) (h.step ha hb hab hd hdef)
      · push Not at hc
        refine ⟨S, h, fun a ha b hb hab hdef => ⟨?_, ?_⟩⟩
        · have := hc a ha b hb hab hdef
          have := h.low a ha; omega
        · have := hc b hb a ha (SphereTri.Adj.symm4A hab) fun c hcc => hdef c hcc.rot.swap
          have := h.low b hb; omega
  refine key _ (Finset.univ.filter fun v => 5 ≤ T.deg v) rfl
    ⟨fun v hv => ?_, fun v hv => (Finset.mem_filter.1 hv).2, ?_, ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  · intro u hu hd; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩) hu
  · intro u hu hd; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩) hu

end SphereTri
end KeplerHand
