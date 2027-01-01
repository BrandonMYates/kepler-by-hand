module

public import KeplerHand.Graph.Basic

/-! Tools to build a `SphereTri` from another one (part Ch4B). The two connectedness fields are
restated through closed sets of vertices, which suits local changes of the face set. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ}

theorem link_conn_of_closed {F : Finset (Finset (Fin n))} (hF : ∀ f ∈ F, f.card = 3) {v : Fin n}
    (hne : ∃ f ∈ F, v ∈ f)
    (h : ∀ C : Set (Fin n), (∀ a b, a ≠ v → b ≠ v → ({v, a, b} : Finset (Fin n)) ∈ F → a ∈ C → b ∈ C) →
      ∀ a b, a ≠ v → b ≠ v → (∃ f ∈ F, v ∈ f ∧ a ∈ f) → (∃ f ∈ F, v ∈ f ∧ b ∈ f) → a ∈ C → b ∈ C) :
    ((SimpleGraph.fromRel
      (fun a b : Fin n => ({v, a, b} : Finset (Fin n)) ∈ F ∧ a ≠ v ∧ b ≠ v)).induce
      {a | a ≠ v ∧ ∃ f ∈ F, v ∈ f ∧ a ∈ f}).Connected := by
  set G := (SimpleGraph.fromRel
      (fun a b : Fin n => ({v, a, b} : Finset (Fin n)) ∈ F ∧ a ≠ v ∧ b ≠ v)).induce
      {a | a ≠ v ∧ ∃ f ∈ F, v ∈ f ∧ a ∈ f} with hG
  obtain ⟨f, hf, hv⟩ := hne
  obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne (by rw [hF f hf]; norm_num) v
  have : Nonempty {a | a ≠ v ∧ ∃ f ∈ F, v ∈ f ∧ a ∈ f} := ⟨⟨a, hav, f, hf, hv, ha⟩⟩
  refine ⟨?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have key := h {z | ∃ hz : z ≠ v ∧ ∃ f ∈ F, v ∈ f ∧ z ∈ f, G.Reachable ⟨x, hx⟩ ⟨z, hz⟩} ?_ x y hx.1 hy.1
    hx.2 hy.2 ⟨hx, SimpleGraph.Reachable.refl _⟩
  · exact key.2
  · rintro a b hav hbv hab ⟨ha, hr⟩
    have hb : b ≠ v ∧ ∃ f ∈ F, v ∈ f ∧ b ∈ f := ⟨hbv, _, hab, by simp, by simp⟩
    refine ⟨hb, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
    have hne : a ≠ b := by
      rintro rfl
      have h3 := hF _ hab
      have : ({v, a, a} : Finset (Fin n)).card ≤ 2 := by
        rw [Finset.pair_eq_singleton]; exact Finset.card_le_two
      omega
    simp only [hG, SimpleGraph.comap_adj, Function.Embedding.subtype_apply, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl ⟨hab, hav, hbv⟩⟩

theorem link_closed_set (T : SphereTri n) {v : Fin n} {C : Set (Fin n)}
    (hC : ∀ a b, a ≠ v → b ≠ v → ({v, a, b} : Finset (Fin n)) ∈ T.faces → a ∈ C → b ∈ C) {a b : Fin n}
    (ha : a ≠ v) (hb : b ≠ v) (ha' : ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f) (hb' : ∃ f ∈ T.faces, v ∈ f ∧ b ∈ f)
    (hac : a ∈ C) : b ∈ C := by
  have hr := (T.link_conn v).preconnected ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
  have key : ∀ x y : {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f},
      ((SimpleGraph.fromRel (fun a b : Fin n =>
        ({v, a, b} : Finset (Fin n)) ∈ T.faces ∧ a ≠ v ∧ b ≠ v)).induce
        {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f}).Reachable x y → x.1 ∈ C → y.1 ∈ C := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact id
    | cons h _ ih =>
      rename_i x y z _
      intro hx
      apply ih
      simp only [SimpleGraph.comap_adj, SimpleGraph.fromRel_adj, Function.Embedding.subtype_apply] at h
      refine hC x.1 y.1 x.2.1 y.2.1 ?_ hx
      rcases h.2 with h | h
      · exact h.1
      · rw [Finset.pair_comm]; exact h.1
  exact key _ _ hr hac

theorem conn_of_closed {F : Finset (Finset (Fin n))} (hn : 0 < n)
    (h : ∀ C : Set (Fin n), (∀ a b, (∃ f ∈ F, a ∈ f ∧ b ∈ f) → a ∈ C → b ∈ C) → ∀ a b, a ∈ C → b ∈ C) :
    (SimpleGraph.fromRel (fun a b : Fin n => ∃ f ∈ F, a ∈ f ∧ b ∈ f)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun x y => ?_⟩
  refine h {z | (SimpleGraph.fromRel (fun a b : Fin n => ∃ f ∈ F, a ∈ f ∧ b ∈ f)).Reachable x z} ?_ x y
    (SimpleGraph.Reachable.refl _)
  intro a b hab ha
  by_cases hne : a = b
  · exact hne ▸ ha
  · exact SimpleGraph.Reachable.trans ha
      (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl hab⟩))

theorem closed_all (T : SphereTri n) {C : Set (Fin n)}
    (hC : ∀ a b, (∃ f ∈ T.faces, a ∈ f ∧ b ∈ f) → a ∈ C → b ∈ C) {a b : Fin n} (ha : a ∈ C) : b ∈ C := by
  obtain ⟨w⟩ := T.conn.preconnected a b
  induction w with
  | nil => exact ha
  | cons h _ ih =>
    apply ih
    obtain ⟨-, h | ⟨f, hf, h1, h2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    · exact hC _ _ h ha
    · exact hC _ _ ⟨f, hf, h2, h1⟩ ha

end SphereTri
end KeplerHand
