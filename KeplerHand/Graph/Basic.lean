module

public import KeplerHand.Defs

/-! Elementary facts on `SphereTri`: degrees, Euler's count, and closure of a set of faces. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} (T : SphereTri n)

theorem face_eq_of_mem {f : Finset (Fin n)} (hf : f ∈ T.faces) {v a : Fin n} (hv : v ∈ f)
    (ha : a ∈ f) (hva : a ≠ v) : ∃ b, b ≠ v ∧ b ≠ a ∧ f = {v, a, b} := by
  have h3 := T.card_face f hf
  have hs : ({v, a} : Finset (Fin n)) ⊆ f := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2 : ({v, a} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hva)
  have h1 : (f \ {v, a}).card = 1 := by rw [Finset.card_sdiff_of_subset hs]; omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
  have hb' : b ∈ f \ {v, a} := by rw [hb]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb'
  refine ⟨b, hb'.2.1, hb'.2.2, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hx' : x ∈ ({v, a} : Finset (Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢; tauto
    · have : x ∈ f \ {v, a} := Finset.mem_sdiff.2 ⟨hx, hx'⟩
      rw [hb] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
  · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hv, ha, hb'.1]

theorem exists_face (v : Fin n) : ∃ a b, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
    ({v, a, b} : Finset (Fin n)) ∈ T.faces := by
  obtain ⟨⟨a, hav, f, hf, hv, ha⟩⟩ := (T.link_conn v).nonempty
  obtain ⟨b, h1, h2, rfl⟩ := T.face_eq_of_mem hf hv ha hav
  exact ⟨a, b, hav, h1, h2.symm, hf⟩

/-- Across the edge `v a` of the face `v a b` there is another face. -/
theorem exists_other {v a b : Fin n} (hav : a ≠ v) (hb : b ≠ v) (hab : a ≠ b)
    (hf : ({v, a, b} : Finset (Fin n)) ∈ T.faces) :
    ∃ c, c ≠ v ∧ c ≠ a ∧ c ≠ b ∧ ({v, a, c} : Finset (Fin n)) ∈ T.faces ∧
      ∀ g ∈ T.faces, v ∈ g → a ∈ g → g = {v, a, b} ∨ g = {v, a, c} := by
  have hsub : ({v, a} : Finset (Fin n)) ⊆ {v, a, b} := by
    intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have h2 := T.edge_two _ hf {v, a} hsub (Finset.card_pair hav.symm)
  have hm : ({v, a, b} : Finset (Fin n)) ∈ T.faces.filter (({v, a} : Finset (Fin n)) ⊆ ·) :=
    Finset.mem_filter.2 ⟨hf, hsub⟩
  obtain ⟨g, hg, hne⟩ := Finset.exists_mem_ne (by omega) ({v, a, b} : Finset (Fin n))
    (s := T.faces.filter (({v, a} : Finset (Fin n)) ⊆ ·))
  obtain ⟨hgf, hgs⟩ := Finset.mem_filter.1 hg
  obtain ⟨c, h1, h3, rfl⟩ := T.face_eq_of_mem hgf (hgs (by simp)) (hgs (by simp)) hav
  refine ⟨c, h1, h3, fun h => hne (by rw [h]), hgf, fun g' hg' hv ha => ?_⟩
  by_contra hcon
  push Not at hcon
  have : ({{v, a, b}, {v, a, c}, g'} : Finset (Finset (Fin n))).card ≤ 2 := by
    rw [← h2]; apply Finset.card_le_card
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hm
    · exact hg
    · refine Finset.mem_filter.2 ⟨hg', ?_⟩
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
  rw [Finset.card_eq_three.2 ⟨_, _, _, hne.symm, hcon.1.symm, hcon.2.symm, rfl⟩] at this
  omega

theorem three_le_deg (v : Fin n) : 3 ≤ T.deg v := by
  obtain ⟨a, b, ha, hb, hab, hf⟩ := T.exists_face v
  obtain ⟨c, hc1, hc2, hc3, hfc, -⟩ := T.exists_other ha hb hab hf
  have hf' : ({v, b, a} : Finset (Fin n)) ∈ T.faces := by rwa [Finset.pair_comm b a]
  obtain ⟨d, hd1, hd2, hd3, hfd, -⟩ := T.exists_other hb ha hab.symm hf'
  have h1 : ({v, a, b} : Finset (Fin n)) ≠ {v, a, c} := fun h => by
    have : c ∈ ({v, a, b} : Finset (Fin n)) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have h2 : ({v, a, b} : Finset (Fin n)) ≠ {v, b, d} := fun h => by
    have : d ∈ ({v, a, b} : Finset (Fin n)) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have h3 : ({v, a, c} : Finset (Fin n)) ≠ {v, b, d} := fun h => by
    have : b ∈ ({v, a, c} : Finset (Fin n)) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    exacts [hb h, hab h.symm, hc3 h.symm]
  rw [deg, ← Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩]
  apply Finset.card_le_card
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp [hf, hfc, hfd]

theorem sum_deg : ∑ v, T.deg v + 12 = 6 * n := by
  have h : ∑ v, T.deg v = 3 * T.faces.card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm, mul_comm, ← smul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun f hf => ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, T.card_face f hf]
  have := T.card_faces
  omega

theorem excess_add : T.excess + 12 = n + ∑ v, (5 - T.deg v) := by
  have h1 : ∑ v, (T.deg v - 5) + 5 * n = ∑ v, T.deg v + ∑ v, (5 - T.deg v) := by
    have : 5 * n = ∑ _v : Fin n, 5 := by simp [mul_comm]
    rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by omega
  have := T.sum_deg
  unfold excess
  omega

/-- All faces at `v` lie in `G` once one does, if `G` is closed under crossing edges at `v`. -/
theorem faces_at_mem {G : Finset (Finset (Fin n))} {v : Fin n}
    (hcl : ∀ f ∈ G, ∀ a ∈ f, a ≠ v → v ∈ f → ∀ g ∈ T.faces, v ∈ g → a ∈ g → g ∈ G)
    {f : Finset (Fin n)} (hf : f ∈ G) (hfT : f ∈ T.faces) (hv : v ∈ f) :
    ∀ g ∈ T.faces, v ∈ g → g ∈ G := by
  have hne : ∀ g ∈ T.faces, v ∈ g → ∃ a ∈ g, a ≠ v := fun g hg _ =>
    Finset.exists_mem_ne (by rw [T.card_face g hg]; norm_num) v
  obtain ⟨a, haf, hav⟩ := hne f hfT hv
  intro g hg hvg
  obtain ⟨b, hbg, hbv⟩ := hne g hg hvg
  have hreach := (T.link_conn v).preconnected ⟨a, hav, f, hfT, hv, haf⟩ ⟨b, hbv, g, hg, hvg, hbg⟩
  have key : ∀ x y : {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f},
      ((SimpleGraph.fromRel (fun a b : Fin n =>
        ({v, a, b} : Finset (Fin n)) ∈ T.faces ∧ a ≠ v ∧ b ≠ v)).induce
        {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f}).Reachable x y →
      (∀ g ∈ T.faces, v ∈ g → x.1 ∈ g → g ∈ G) → ∀ g ∈ T.faces, v ∈ g → y.1 ∈ g → g ∈ G := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact id
    | cons h _ ih =>
      rename_i x y z _
      intro hx
      apply ih
      have h' := h
      simp only [SimpleGraph.comap_adj, SimpleGraph.fromRel_adj, Function.Embedding.subtype_apply] at h'
      have hF : ({v, x.1, y.1} : Finset (Fin n)) ∈ T.faces := by
        rcases h'.2 with h | h
        · exact h.1
        · rw [Finset.pair_comm]; exact h.1
      have hG := hx _ hF (by simp) (by simp)
      exact hcl _ hG y.1 (by simp) y.2.1 (by simp)
  exact key _ _ hreach (hcl f hf a haf hav hv) g hg hvg hbg

/-- A nonempty set of faces closed under crossing edges consists of all faces. -/
theorem eq_faces_of_closed {G : Finset (Finset (Fin n))} (hG : G ⊆ T.faces) (h0 : G.Nonempty)
    (hcl : ∀ f ∈ G, ∀ a ∈ f, ∀ b ∈ f, a ≠ b → ∀ g ∈ T.faces, a ∈ g → b ∈ g → g ∈ G) :
    G = T.faces := by
  apply Finset.Subset.antisymm hG
  have at_v : ∀ v : Fin n, (∃ f ∈ G, v ∈ f) → ∀ g ∈ T.faces, v ∈ g → g ∈ G := by
    rintro v ⟨f, hf, hv⟩
    exact T.faces_at_mem (fun f hf a ha hav hv g hg hvg hag => hcl f hf v hv a ha hav.symm g hg hvg hag)
      hf (hG hf) hv
  obtain ⟨f₀, hf₀⟩ := h0
  obtain ⟨v₀, hv₀⟩ : f₀.Nonempty := Finset.card_pos.1 (by rw [T.card_face _ (hG hf₀)]; norm_num)
  have key : ∀ x y, (SimpleGraph.fromRel
      (fun a b : Fin n => ∃ f ∈ T.faces, a ∈ f ∧ b ∈ f)).Reachable x y →
      (∀ g ∈ T.faces, x ∈ g → g ∈ G) → ∀ g ∈ T.faces, y ∈ g → g ∈ G := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact id
    | cons h _ ih =>
      intro hx
      apply ih
      rw [SimpleGraph.fromRel_adj] at h
      obtain ⟨-, ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩⟩ := h
      · exact at_v _ ⟨f, hx f hf h1, h2⟩
      · exact at_v _ ⟨f, hx f hf h2, h1⟩
  intro g hg
  obtain ⟨v, hv⟩ : g.Nonempty := Finset.card_pos.1 (by rw [T.card_face _ hg]; norm_num)
  exact key v₀ v (T.conn.preconnected v₀ v) (at_v v₀ ⟨f₀, hf₀, hv₀⟩) g hg hv

end SphereTri
end KeplerHand
