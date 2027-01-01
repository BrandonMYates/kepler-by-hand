module

public import KeplerHand.Ch2Sum.Sphere

/-! Chapter 2, section 2: counts at a vertex (`LinkCounts`). -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Ch2
variable {n : ℕ}
open Classical in
theorem count_split (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) :
    (T.faces.filter fun f => v ∈ f ∧ (∃ a ∈ f, a ≠ v ∧ S a) ∧ ∃ a ∈ f, a ≠ v ∧ ¬ S a).card
      + 2 * pairs T S v = 2 * nbrs T S v := by
  have e1 : ∑ f ∈ T.faces.filter (v ∈ ·), ((f.erase v).filter S).card = 2 * nbrs T S v := by
    have : ∀ f ∈ T.faces.filter (v ∈ ·), ((f.erase v).filter S).card
        = ∑ a, if a ≠ v ∧ a ∈ f ∧ S a then 1 else 0 := by
      intro f _
      rw [← Finset.card_filter]; congr 1; ext a; simp; tauto
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    unfold nbrs
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.card_filter]
    by_cases h : T.Adj v a ∧ S a
    · rw [ite_eq_left h]
      obtain ⟨⟨hva, f, hf, hvf, haf⟩, hS⟩ := h
      have := T.edge_two f hf {v, a} (by intro x; simp; rintro (rfl | rfl) <;> assumption)
        (Finset.card_pair hva)
      rw [mul_one, ← this, Finset.filter_filter]
      congr 1; ext g; simp only [Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      have := hva.symm; tauto
    · rw [ite_eq_right h, mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf h2
      rw [Finset.mem_filter] at hf
      exact h ⟨⟨h2.1.symm, f, hf.1, hf.2, h2.2.1⟩, h2.2.2⟩
  rw [← e1]
  have e2 : ∀ f ∈ T.faces.filter (v ∈ ·), ((f.erase v).filter S).card
      = (if (∃ a ∈ f, a ≠ v ∧ S a) ∧ ∃ a ∈ f, a ≠ v ∧ ¬ S a then 1 else 0)
        + 2 * (if ∀ a ∈ f, a ≠ v → S a then 1 else 0) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨a, b, hva, hvb, hab, rfl⟩ := face_form T hf.1 hf.2
    have h1 : ({v, a, b} : Finset (Fin n)).erase v = {a, b} := by
      rw [Finset.erase_insert]; simp [hva, hvb]
    rw [h1]
    by_cases ha : S a <;> by_cases hb : S b <;>
      simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hva.symm, hvb.symm, hab]
  rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter,
    ← Finset.card_filter, Finset.filter_filter, Finset.filter_filter]
  rfl

theorem nbrs_true (T : SphereTri n) (v : Fin n) : nbrs T (fun _ => True) v = T.deg v := by
  classical
  have h := count_split T (fun _ => True) v
  have h0 : pairs T (fun _ => True) v = T.deg v := by
    unfold pairs SphereTri.deg; congr 1; ext f; simp
  simp only [h0, not_true_eq_false, and_false, exists_false, Finset.filter_false,
    Finset.card_empty] at h
  omega

theorem nbrs_le (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) : nbrs T S v ≤ T.deg v := by
  classical
  rw [← nbrs_true]; unfold nbrs
  apply Finset.card_le_card; intro a; simp; tauto

theorem pairs_le (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) :
    pairs T S v ≤ nbrs T S v := by
  have := count_split T S v; omega

theorem pairs_lt (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) (h0 : 0 < nbrs T S v)
    (h1 : nbrs T S v < T.deg v) : pairs T S v + 1 ≤ nbrs T S v := by
  classical
  by_contra hc
  have h := count_split T S v
  have hz : (T.faces.filter fun f => v ∈ f ∧ (∃ a ∈ f, a ≠ v ∧ S a) ∧
      ∃ a ∈ f, a ≠ v ∧ ¬ S a).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  obtain ⟨a, ha⟩ := Finset.card_pos.1 h0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have hb : ∃ b, T.Adj v b ∧ ¬ S b := by
    by_contra hb
    push Not at hb
    apply h1.ne
    rw [← nbrs_true]; unfold nbrs; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, hb x h⟩⟩
  obtain ⟨b, hb, hSb⟩ := hb
  have hconn := T.link_conn v
  let a' : {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f} := ⟨a, ha.1.1.symm, ha.1.2⟩
  let b' : {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f} := ⟨b, hb.1.symm, hb.2⟩
  obtain ⟨w⟩ := hconn.preconnected a' b'
  have step : ∀ x y : {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f},
      ∀ _ : ((SimpleGraph.fromRel
      (fun a b : Fin n => ({v, a, b} : Finset (Fin n)) ∈ T.faces ∧ a ≠ v ∧ b ≠ v)).induce
      {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f}).Walk x y, S x → S y := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      rename_i x y z _
      intro hx
      apply ih
      rw [SimpleGraph.comap_adj, SimpleGraph.fromRel_adj] at hadj
      by_contra hy
      rcases hadj with ⟨_, h | h⟩
      · exact hz h.1 ⟨by simp, ⟨x, by simp, h.2.1, hx⟩, ⟨y, by simp, h.2.2, hy⟩⟩
      · exact hz h.1 ⟨by simp, ⟨x, by simp, h.2.2, hx⟩, ⟨y, by simp, h.2.1, hy⟩⟩
  exact hSb (step a' b' w ha.2)

theorem three_le_deg (T : SphereTri n) (hn : 2 ≤ n) (v : Fin n) : 3 ≤ T.deg v := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨u, hu⟩ := exists_ne v
  obtain ⟨w⟩ := T.conn.preconnected v u
  have : ∃ f ∈ T.faces, v ∈ f := by
    cases w with
    | nil => exact absurd rfl hu
    | cons h _ =>
      rw [SimpleGraph.fromRel_adj] at h
      rcases h with ⟨_, ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩⟩
      · exact ⟨f, hf, h1⟩
      · exact ⟨f, hf, h2⟩
  obtain ⟨f, hf, hv⟩ := this
  obtain ⟨a, b, hva, hvb, hab, rfl⟩ := face_form T hf hv
  obtain ⟨c, hcb, hcv, hca, hf', _⟩ := third_two T hva hvb hab hf
  rw [← nbrs_true]; unfold nbrs
  rw [← Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  rcases hx with rfl | rfl | rfl
  · exact ⟨hva, _, hf, by simp, by simp⟩
  · exact ⟨hvb, _, hf, by simp, by simp⟩
  · exact ⟨hcv.symm, _, hf', by simp, by simp⟩

theorem linkCounts : LinkCounts := by
  intro n T hn
  refine ⟨three_le_deg T hn, sum_deg T, fun S v => ⟨nbrs_le T S v, pairs_le T S v,
    pairs_lt T S v, ?_⟩⟩
  convert count_split T S v

end KeplerHand.Ch2
