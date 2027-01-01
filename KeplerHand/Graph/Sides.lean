module

public import KeplerHand.Graph.Basic

/-! The two sides of a cycle in a `SphereTri` (used for the disks of Appendix A, Chapter 2).
Over `ZMod 2`, Euler's count and the connectedness of vertices and faces show that every set of
edges with an even number at each vertex is the boundary of a set of faces. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} (T : SphereTri n)

/-- the edges, as pairs of vertices -/
def edges : Finset (Finset (Fin n)) := T.faces.biUnion (Finset.powersetCard 2)

variable {T}
theorem mem_edges {e : Finset (Fin n)} : e ∈ T.edges ↔ e.card = 2 ∧ ∃ f ∈ T.faces, e ⊆ f := by
  simp only [edges, Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨f, hf, h1, h2⟩; exact ⟨h2, f, hf, h1⟩
  · rintro ⟨h2, f, hf, h1⟩; exact ⟨f, hf, h1, h2⟩
theorem edge_faces {e : Finset (Fin n)} (he : e ∈ T.edges) : (T.faces.filter (e ⊆ ·)).card = 2 := by
  obtain ⟨h, f, hf, hs⟩ := mem_edges.1 he
  exact T.edge_two f hf e hs h
theorem face_edges {f : Finset (Fin n)} (hf : f ∈ T.faces) :
    T.edges.filter (· ⊆ f) = f.powersetCard 2 := by
  ext e; simp only [Finset.mem_filter, mem_edges, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, f, hf, h.1⟩, h.1⟩⟩
theorem card_edges : 2 * T.edges.card = 3 * T.faces.card := by
  have h1 : ∑ e ∈ T.edges, (T.faces.filter (e ⊆ ·)).card = 2 * T.edges.card := by
    rw [Finset.sum_congr rfl fun e he => edge_faces he, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ f ∈ T.faces, (T.edges.filter (· ⊆ f)).card = 3 * T.faces.card := by
    rw [Finset.sum_congr rfl fun f hf => by
      rw [face_edges hf, Finset.card_powersetCard, T.card_face f hf], Finset.sum_const, smul_eq_mul,
      mul_comm]; rfl
  rw [← h1, ← h2]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- A set of faces with, at each edge, both faces or none, is empty or everything. -/
theorem eq_empty_or_faces {W : Finset (Finset (Fin n))} (hW : W ⊆ T.faces)
    (h : ∀ e ∈ T.edges, (W.filter (e ⊆ ·)).card ≠ 1) : W = ∅ ∨ W = T.faces := by
  rcases W.eq_empty_or_nonempty with h0 | h0
  · exact .inl h0
  refine .inr (T.eq_faces_of_closed hW h0 ?_)
  intro f hf a ha b hb hab g hg hag hbg
  have hs : ∀ k : Finset (Fin n), a ∈ k → b ∈ k → ({a, b} : Finset (Fin n)) ⊆ k := by
    intro k h1 h2 x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have he : ({a, b} : Finset (Fin n)) ∈ T.edges :=
    mem_edges.2 ⟨Finset.card_pair hab, f, hW hf, hs f ha hb⟩
  have hsub := Finset.filter_subset_filter (({a, b} : Finset (Fin n)) ⊆ ·) hW
  have h1 := Finset.card_le_card hsub
  have h2 := edge_faces he
  have h3 : 0 < (W.filter (({a, b} : Finset (Fin n)) ⊆ ·)).card :=
    Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hf, hs f ha hb⟩⟩
  have h4 := h _ he
  have := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hm : g ∈ T.faces.filter (({a, b} : Finset (Fin n)) ⊆ ·) :=
    Finset.mem_filter.2 ⟨hg, hs g hag hbg⟩
  rw [← this] at hm
  exact (Finset.mem_filter.1 hm).1

/-- A function on the vertices which agrees along edges is constant. -/
theorem const_of_adj {α : Type*} (φ : Fin n → α)
    (h : ∀ f ∈ T.faces, ∀ a ∈ f, ∀ b ∈ f, a ≠ b → φ a = φ b) (x y : Fin n) : φ x = φ y := by
  obtain ⟨w⟩ := T.conn.preconnected x y
  induction w with
  | nil => rfl
  | cons hadj _ ih =>
    rw [SimpleGraph.fromRel_adj] at hadj
    obtain ⟨hne, ⟨f, hf, h1, h2⟩ | ⟨f, hf, h1, h2⟩⟩ := hadj
    · exact (h f hf _ h1 _ h2 hne).trans ih
    · exact (h f hf _ h2 _ h1 hne).trans ih

variable (T)
/-- vertices by edges, and edges by faces -/
def M₁ : Matrix (Fin n) T.edges (ZMod 2) := fun v e => if v ∈ e.1 then 1 else 0
def M₂ : Matrix T.edges T.faces (ZMod 2) := fun e f => if e.1 ⊆ f.1 then 1 else 0
variable {T}

theorem M₁_mul_M₂ : T.M₁ * T.M₂ = 0 := by
  ext v f
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [M₁, M₂, ← ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_coe_sort T.edges (fun e => if e ⊆ f.1 ∧ v ∈ e then (1 : ZMod 2) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_one, ← Finset.filter_filter, face_edges f.2]
  have h3 := T.card_face _ f.2
  obtain ⟨a, b, c, hab, hac, hbc, hf⟩ := Finset.card_eq_three.1 h3
  rw [hf]
  have e : ({a, b, c} : Finset (Fin n)).powersetCard 2 = {{a, b}, {a, c}, {b, c}} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_powersetCard]
      rcases hx with rfl | rfl | rfl
      · exact ⟨by intro y; simp; tauto, Finset.card_pair hab⟩
      · exact ⟨by intro y; simp; tauto, Finset.card_pair hac⟩
      · exact ⟨by intro y; simp; tauto, Finset.card_pair hbc⟩
    · rw [Finset.card_powersetCard, ← hf, h3]
      have n1 : ({a, b} : Finset (Fin n)) ≠ {a, c} := fun h => by
        have : b ∈ ({a, c} : Finset (Fin n)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      have n2 : ({a, b} : Finset (Fin n)) ≠ {b, c} := fun h => by
        have : a ∈ ({b, c} : Finset (Fin n)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      have n3 : ({a, c} : Finset (Fin n)) ≠ {b, c} := fun h => by
        have : a ∈ ({b, c} : Finset (Fin n)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      rw [Finset.card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩]; decide
  rw [e]
  have two : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [Finset.card_filter, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : v = a
    · subst h1; simp only [hab, hac, true_or, or_self, ite_true, ite_false]; exact two
    by_cases h2 : v = b
    · subst h2; simp only [h1, hbc, true_or, or_true, or_self, ite_true, ite_false]; exact two
    by_cases h3 : v = c
    · subst h3; simp only [h1, h2, or_true, or_self, ite_true, ite_false]; exact two
    · simp only [h1, h2, h3, or_self, ite_false]; rfl
  all_goals
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
  · have : a ∈ ({b, c} : Finset (Fin n)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
  · rcases h with h | h
    · have : b ∈ ({a, c} : Finset (Fin n)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    · have : a ∈ ({b, c} : Finset (Fin n)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto

theorem z2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- the set of faces where a vector is one -/
def supp (w : T.faces → ZMod 2) : Finset (Finset (Fin n)) :=
  (T.faces.attach.filter fun f => w f = 1).image (·.1)
theorem mem_supp {w : T.faces → ZMod 2} {f : Finset (Fin n)} :
    f ∈ supp w ↔ ∃ h : f ∈ T.faces, w ⟨f, h⟩ = 1 := by
  simp [supp]
theorem supp_sub (w : T.faces → ZMod 2) : supp w ⊆ T.faces := fun _ hf => (mem_supp.1 hf).1
theorem M₂_mulVec (w : T.faces → ZMod 2) (e : T.edges) :
    T.M₂.mulVec w e = (((supp w).filter (e.1 ⊆ ·)).card : ZMod 2) := by
  rw [Matrix.mulVec, dotProduct, Finset.card_filter, supp,
    Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold M₂
  rcases z2 (w f) with h | h <;> by_cases h' : e.1 ⊆ f.1 <;> simp [h, h']

theorem finrank_ker_M₂ : Module.finrank (ZMod 2) (LinearMap.ker T.M₂.mulVecLin) ≤ 1 := by
  refine finrank_le_one (⟨fun _ => 1, ?_⟩ : LinearMap.ker T.M₂.mulVecLin) ?_
  · rw [LinearMap.mem_ker]; ext e
    rw [Matrix.mulVecLin_apply, M₂_mulVec]
    have : supp (fun _ : T.faces => (1 : ZMod 2)) = T.faces := by ext f; simp [mem_supp]
    rw [this, edge_faces e.2]; rfl
  · rintro ⟨w, hw⟩
    rw [LinearMap.mem_ker] at hw
    have := eq_empty_or_faces (supp_sub w) fun e he h1 => by
      have := congrFun hw ⟨e, he⟩
      rw [Matrix.mulVecLin_apply, M₂_mulVec, h1] at this
      simp at this
    rcases this with h | h
    · refine ⟨0, Subtype.ext (funext fun f => ?_)⟩
      rcases z2 (w f) with h' | h'
      · simp [h']
      · have : f.1 ∈ supp w := mem_supp.2 ⟨f.2, h'⟩
        rw [h] at this; simp at this
    · refine ⟨1, Subtype.ext (funext fun f => ?_)⟩
      have : f.1 ∈ supp w := by rw [h]; exact f.2
      obtain ⟨_, h'⟩ := mem_supp.1 this
      simp [h']

theorem finrank_ker_M₁T : Module.finrank (ZMod 2) (LinearMap.ker T.M₁.transpose.mulVecLin) ≤ 1 := by
  refine finrank_le_one (⟨fun _ => 1, ?_⟩ : LinearMap.ker T.M₁.transpose.mulVecLin) ?_
  · rw [LinearMap.mem_ker]; ext e
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    simp only [M₁, Matrix.transpose_apply, mul_one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter, (mem_edges.1 e.2).1]; rfl
  · rintro ⟨φ, hφ⟩
    rw [LinearMap.mem_ker] at hφ
    have key := const_of_adj (T := T) φ fun f hf a ha b hb hab => by
      have he : ({a, b} : Finset (Fin n)) ∈ T.edges :=
        mem_edges.2 ⟨Finset.card_pair hab, f, hf, by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption⟩
      have := congrFun hφ ⟨_, he⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this
      simp only [M₁, Matrix.transpose_apply, ite_mul, one_mul, zero_mul, Pi.zero_apply] at this
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_pair hab] at this
      rcases z2 (φ a) with h1 | h1 <;> rcases z2 (φ b) with h2 | h2 <;> rw [h1, h2] at this ⊢ <;>
        simp at this
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact ⟨0, Subtype.ext (funext fun x => absurd x.2 (by omega))⟩
    · exact ⟨φ ⟨0, h0⟩, Subtype.ext (funext fun x => by simp [key x ⟨0, h0⟩])⟩

theorem range_eq_ker : LinearMap.range T.M₂.mulVecLin = LinearMap.ker T.M₁.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      M₁_mul_M₂, Matrix.zero_mulVec]
  · have a1 := T.M₁.mulVecLin.finrank_range_add_finrank_ker
    have a2 := T.M₂.mulVecLin.finrank_range_add_finrank_ker
    have a3 := T.M₁.transpose.mulVecLin.finrank_range_add_finrank_ker
    have a4 : Module.finrank (ZMod 2) (LinearMap.range T.M₁.transpose.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range T.M₁.mulVecLin) := by
      rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
    have b1 := finrank_ker_M₂ (T := T)
    have b2 := finrank_ker_M₁T (T := T)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at a1 a2 a3
    have c1 := card_edges (T := T)
    have c2 := T.card_faces
    omega

/-- **The two sides.** A set of edges with an even number at every vertex is the boundary of a
set `W` of faces: an edge belongs to it exactly when one of its two faces is in `W`. -/
theorem exists_side {Z : Finset (Finset (Fin n))} (hZ : Z ⊆ T.edges)
    (hev : ∀ v, Even (Z.filter (v ∈ ·)).card) :
    ∃ W ⊆ T.faces, ∀ e ∈ T.edges, e ∈ Z ↔ (W.filter (e ⊆ ·)).card = 1 := by
  let z : T.edges → ZMod 2 := fun e => if e.1 ∈ Z then 1 else 0
  have hz : z ∈ LinearMap.ker T.M₁.mulVecLin := by
    rw [LinearMap.mem_ker]; ext v
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    simp only [M₁, z, mul_ite, mul_one, mul_zero, ← ite_and]
    rw [Finset.sum_coe_sort T.edges (fun e => if e ∈ Z ∧ v ∈ e then (1 : ZMod 2) else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_one, ← Finset.filter_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hZ]
    exact (ZMod.natCast_eq_zero_iff_even).2 (hev v)
  rw [← range_eq_ker] at hz
  obtain ⟨w, hw⟩ := hz
  refine ⟨supp w, supp_sub w, fun e he => ?_⟩
  have h1 := congrFun hw ⟨e, he⟩
  rw [Matrix.mulVecLin_apply, M₂_mulVec] at h1
  have h2 := Finset.card_le_card (Finset.filter_subset_filter (e ⊆ ·) (supp_sub w))
  rw [edge_faces he] at h2
  simp only [z] at h1
  generalize ((supp w).filter (e ⊆ ·)).card = c at *
  constructor
  · intro h; rw [ite_eq_left h] at h1
    interval_cases c
    · exact absurd h1 (by decide)
    · rfl
    · exact absurd h1 (by decide)
  · rintro rfl
    by_contra h; rw [ite_eq_right h] at h1; exact absurd h1 (by decide)

/-- The two sides are determined up to exchange. -/
theorem side_unique {W W' : Finset (Finset (Fin n))} (hW : W ⊆ T.faces) (hW' : W' ⊆ T.faces)
    (h : ∀ e ∈ T.edges, (W.filter (e ⊆ ·)).card = 1 ↔ (W'.filter (e ⊆ ·)).card = 1) :
    W' = W ∨ W' = T.faces \ W := by
  have := eq_empty_or_faces (T := T) (W := symmDiff W W') (by
    intro f hf; rcases Finset.mem_symmDiff.1 hf with h | h
    exacts [hW h.1, hW' h.1]) ?_
  · rcases this with h | h
    · left; exact (symmDiff_eq_bot.1 h).symm
    · right; ext f; rw [Finset.mem_sdiff]
      have hf : f ∈ symmDiff W W' ↔ f ∈ T.faces := by rw [h]
      rw [Finset.mem_symmDiff] at hf
      have := @hW f; have := @hW' f; tauto
  · intro e he
    have h2 := edge_faces he
    obtain ⟨f, g, hfg, hS⟩ := Finset.card_eq_two.1 h2
    have cnt : ∀ X ⊆ T.faces, (X.filter (e ⊆ ·)).card =
        (if f ∈ X then 1 else 0) + if g ∈ X then 1 else 0 := by
      intro X hX
      have : X.filter (e ⊆ ·) = ({f, g} : Finset _).filter (· ∈ X) := by
        rw [← hS]; ext x; simp only [Finset.mem_filter]
        have := @hX x; tauto
      rw [this, Finset.card_filter, Finset.sum_pair hfg]
    have h' := h e he
    rw [cnt W hW, cnt W' hW'] at h'
    rw [cnt _ (by
      intro f hf; rcases Finset.mem_symmDiff.1 hf with h | h
      exacts [hW h.1, hW' h.1])]
    simp only [Finset.mem_symmDiff]
    by_cases a1 : f ∈ W <;> by_cases a2 : g ∈ W <;> by_cases a3 : f ∈ W' <;>
      by_cases a4 : g ∈ W' <;> simp [a1, a2, a3, a4] at h' ⊢

end SphereTri
end KeplerHand
