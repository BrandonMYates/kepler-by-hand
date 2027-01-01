module

public import KeplerHand.Graph.PrintedCounts
public import KeplerHand.Graph.Ring
public import KeplerHand.Graph.Four14
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Section 2.9, the exterior walk as a simple cycle, triangulated polygons and their dual trees,
and the fans of exterior neighbors that make up the cycle `S` of (A2). -/

@[expose] public section

open scoped BigOperators
open Classical
namespace KeplerHand.SphereTri
variable {n : ℕ} {T : SphereTri n} {S X : Finset (Fin n)} {u v a e : Fin n}

/-! ### Sets of faces inside `S` -/

variable (T) in
/-- the faces with all corners in `S` -/
def inFaces (S : Finset (Fin n)) : Finset (Finset (Fin n)) := T.faces.filter (· ⊆ S)
theorem mem_inFaces {f : Finset (Fin n)} : f ∈ T.inFaces S ↔ f ∈ T.faces ∧ f ⊆ S := by
  simp [inFaces]
theorem card_inFaces : (T.inFaces S).card = T.facesMeet S 3 := by
  unfold inFaces facesMeet; congr 1
  refine Finset.filter_congr fun f hf => ?_
  constructor
  · intro h; rw [Finset.inter_eq_left.2 h, T.card_face f hf]
  · intro h
    exact Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [h, T.card_face f hf]))
theorem s_inFaces (hu : u ∈ S) : T.s S u v = ((T.inFaces S).filter fun f => u ∈ f ∧ v ∈ f).card := by
  unfold s inFaces; rw [Finset.filter_filter]; congr 1
  refine Finset.filter_congr fun f _ => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => by by_cases e : x = u; exacts [e ▸ hu, h3 x hx e], h1, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, fun x hx _ => h1 hx⟩

/-- at a vertex that the exterior walk passes once, exactly two edges of `S` lie on that walk -/
theorem two_walk_edges (hw : T.w S u = 1) (hk : 2 ≤ T.k S u) :
    (S.filter fun v => T.Adj u v ∧ T.s S u v = 1).card = 2 ∧
    ∀ v ∈ S, T.Adj u v → T.s S u v = 1 ∨ T.s S u v = 2 := by
  have hpos : ∀ v ∈ S, T.Adj u v → 1 ≤ T.s S u v := by
    intro v hv huv
    by_contra h0
    have := k_of_s_zero hw huv hv (by omega); omega
  have h12 : ∀ v ∈ S, T.Adj u v → T.s S u v = 1 ∨ T.s S u v = 2 := fun v hv huv => by
    have := hpos v hv huv; have := s_le_two (S := S) huv; omega
  refine ⟨?_, h12⟩
  have h1 := T.sum_s (S := S) (u := u)
  have h2 := T.k_eq S u
  have h3 : T.k S u = (S.filter (T.Adj u)).card := T.k_eq_card S u
  have h4 : ∑ v ∈ S.filter (T.Adj u), T.s S u v +
      ((S.filter (T.Adj u)).filter fun v => T.s S u v = 1).card = 2 * (S.filter (T.Adj u)).card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hv, huv⟩ := Finset.mem_filter.1 hv
    rcases h12 v hv huv with h | h <;> simp [h]
  rw [Finset.filter_filter] at h4
  omega

/-- closed under crossing the edges that have both faces inside `S` -/
def DualClosed (T : SphereTri n) (S : Finset (Fin n)) (X : Finset (Finset (Fin n))) : Prop :=
  X ⊆ T.inFaces S ∧ ∀ f ∈ X, ∀ g ∈ T.inFaces S, ∀ x y, x ≠ y → x ∈ f → y ∈ f → x ∈ g → y ∈ g → g ∈ X

theorem DualClosed.compl {X : Finset (Finset (Fin n))} (h : DualClosed T S X) :
    DualClosed T S (T.inFaces S \ X) :=
  ⟨Finset.sdiff_subset, fun f hf g hg x y hxy h1 h2 h3 h4 => by
    obtain ⟨hf, hfX⟩ := Finset.mem_sdiff.1 hf
    exact Finset.mem_sdiff.2 ⟨hg, fun hgX => hfX (h.2 g hgX f hf x y hxy h3 h4 h1 h2)⟩⟩

/-- if no edge of the exterior walk at `u` touches `X`, then `X` has no face at `u`, or all -/
private theorem closed_at {X : Finset (Finset (Fin n))} (h : DualClosed T S X) (hu : u ∈ S)
    (hs : ∀ v ∈ S, T.Adj u v → T.s S u v = 1 → ¬ ∃ f ∈ X, u ∈ f ∧ v ∈ f)
    (hp : ∀ v ∈ S, T.Adj u v → T.s S u v = 1 ∨ T.s S u v = 2)
    {f : Finset (Fin n)} (hf : f ∈ X) (huf : u ∈ f) : ∀ g ∈ T.faces, u ∈ g → g ∈ X := by
  have hXT : ∀ f ∈ X, f ∈ T.faces ∧ f ⊆ S := fun f hf => mem_inFaces.1 (h.1 hf)
  refine T.faces_at_mem (fun f hf a ha hau huf g hg hug hag => ?_) hf (hXT f hf).1 huf
  have haS := (hXT f hf).2 ha
  have hua : T.Adj u a := ⟨hau.symm, f, (hXT f hf).1, huf, ha⟩
  have h2 : T.s S u a = 2 := (hp a haS hua).resolve_left fun h1 => hs a haS hua h1 ⟨f, hf, huf, ha⟩
  have h3 : (T.inFaces S).filter (fun f => u ∈ f ∧ a ∈ f) = T.faces.filter fun f => u ∈ f ∧ a ∈ f :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      (by rw [two_at hua, ← s_inFaces hu, h2])
  have h4 : g ∈ (T.inFaces S).filter fun f => u ∈ f ∧ a ∈ f := by
    rw [h3]; exact Finset.mem_filter.2 ⟨hg, hug, hag⟩
  exact h.2 f hf g (Finset.mem_filter.1 h4).1 u a hau.symm huf ha hug hag

/-- the number of walk edges at `u` that touch `X` is even -/
private theorem touch_even {X : Finset (Finset (Fin n))} (h : DualClosed T S X) (hu : u ∈ S)
    (hp : ∀ v ∈ S, T.Adj u v → T.s S u v = 1 ∨ T.s S u v = 2) :
    Even ((S.filter fun v => T.Adj u v ∧ T.s S u v = 1).filter
      fun v => ∃ f ∈ X, u ∈ f ∧ v ∈ f).card := by
  have hXT : ∀ f ∈ X, f ∈ T.faces ∧ f ⊆ S := fun f hf => mem_inFaces.1 (h.1 hf)
  -- twice the number of faces of `X` at `u`
  have e1 : ∑ v ∈ S.filter (T.Adj u), (X.filter fun f => u ∈ f ∧ v ∈ f).card =
      2 * (X.filter (u ∈ ·)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    by_cases huf : u ∈ f
    · rw [ite_eq_left huf, ← Finset.card_filter, mul_one]
      have : (S.filter (T.Adj u)).filter (fun v => u ∈ f ∧ v ∈ f) = f.erase u := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨-, h1⟩, -, h2⟩; exact ⟨h1.1.symm, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨(hXT f hf).2 h2, h1.symm, f, (hXT f hf).1, huf, h2⟩, huf, h2⟩
      rw [this, Finset.card_erase_of_mem huf, T.card_face f (hXT f hf).1]
    · simp [huf]
  have e2 : ∀ v ∈ S.filter (T.Adj u), (X.filter fun f => u ∈ f ∧ v ∈ f).card +
      (if T.s S u v = 1 ∧ ∃ f ∈ X, u ∈ f ∧ v ∈ f then 1 else 0) =
      2 * if ∃ f ∈ X, u ∈ f ∧ v ∈ f then 1 else 0 := by
    intro v hv
    obtain ⟨hvS, huv⟩ := Finset.mem_filter.1 hv
    by_cases hex : ∃ f ∈ X, u ∈ f ∧ v ∈ f
    · have : (X.filter fun f => u ∈ f ∧ v ∈ f).card = T.s S u v := by
        obtain ⟨f, hf, h1, h2⟩ := hex
        rw [s_inFaces hu]; congr 1
        apply Finset.Subset.antisymm (Finset.filter_subset_filter _ h.1)
        intro g hg
        obtain ⟨hg, h3, h4⟩ := Finset.mem_filter.1 hg
        exact Finset.mem_filter.2 ⟨h.2 f hf g hg u v huv.1 h1 h2 h3 h4, h3, h4⟩
      rw [this]
      rcases hp v hvS huv with h1 | h1 <;> simp [h1, hex]
    · have : (X.filter fun f => u ∈ f ∧ v ∈ f).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun f hf h' => hex ⟨f, hf, h'⟩
      rw [this]; simp [hex]
  have e3 := Finset.sum_congr rfl e2
  rw [Finset.sum_add_distrib, e1, ← Finset.mul_sum, ← Finset.card_filter, Finset.filter_filter] at e3
  rw [Finset.filter_filter]
  have e4 : (S.filter fun v => T.Adj u v ∧ T.s S u v = 1 ∧ ∃ f ∈ X, u ∈ f ∧ v ∈ f).card =
      (S.filter fun v => (T.Adj u v ∧ T.s S u v = 1) ∧ ∃ f ∈ X, u ∈ f ∧ v ∈ f).card := by
    congr 1; ext v; simp only [Finset.mem_filter]; tauto
  rw [← e4, Nat.even_iff]
  omega

theorem s_of_w_zero (hw : T.w S u = 0) (hv : v ∈ S) (huv : T.Adj u v) : T.s S u v = 2 := by
  have h1 := T.sum_s (S := S) (u := u)
  have h2 := T.k_eq S u
  have h3 : T.k S u = (S.filter (T.Adj u)).card := T.k_eq_card S u
  by_contra hne
  have h4 := s_le_two (S := S) huv
  have : ∑ v ∈ S.filter (T.Adj u), T.s S u v < ∑ v ∈ S.filter (T.Adj u), 2 :=
    Finset.sum_lt_sum (fun v hv => s_le_two (Finset.mem_filter.1 hv).2)
      ⟨v, Finset.mem_filter.2 ⟨hv, huv⟩, by omega⟩
  rw [Finset.sum_const, smul_eq_mul] at this
  omega

theorem s_pos_of (hw : T.w S u ≤ 1) (hk : 2 ≤ T.k S u) (hv : v ∈ S) (huv : T.Adj u v) :
    T.s S u v = 1 ∨ T.s S u v = 2 := by
  obtain h | h : T.w S u = 0 ∨ T.w S u = 1 := by omega
  · exact .inr (s_of_w_zero h hv huv)
  · exact (two_walk_edges h hk).2 v hv huv

/-- a dual-closed set with one face at `u` has all faces of `S` at `u` -/
theorem DualClosed.at_vertex {X : Finset (Finset (Fin n))} (h : DualClosed T S X) (hu : u ∈ S)
    (hw : T.w S u ≤ 1) (hk : 2 ≤ T.k S u) (hex : ∃ f ∈ X, u ∈ f) :
    ∀ g ∈ T.inFaces S, u ∈ g → g ∈ X := by
  have hp := fun v hv huv => s_pos_of (T := T) (v := v) hw hk hv huv
  obtain h0 | h1 : T.w S u = 0 ∨ T.w S u = 1 := by omega
  · obtain ⟨f, hf, huf⟩ := hex
    intro g hg hug
    refine closed_at h hu (fun v hv huv h1 => ?_) hp hf huf g (mem_inFaces.1 hg).1 hug
    have := s_of_w_zero h0 hv huv; omega
  · have hA := (two_walk_edges h1 hk).1
    -- a closed set with a face at `u` touches both walk edges
    have both : ∀ X, DualClosed T S X → (∃ f ∈ X, u ∈ f) →
        ∀ v ∈ S, T.Adj u v → T.s S u v = 1 → ∃ f ∈ X, u ∈ f ∧ v ∈ f := by
      intro X hX hex v hv huv hs
      have hev := touch_even hX hu hp
      have hsub := Finset.filter_subset (fun v => ∃ f ∈ X, u ∈ f ∧ v ∈ f)
        (S.filter fun v => T.Adj u v ∧ T.s S u v = 1)
      have hle := Finset.card_le_card hsub
      rw [hA] at hle
      have hvA : v ∈ S.filter fun v => T.Adj u v ∧ T.s S u v = 1 :=
        Finset.mem_filter.2 ⟨hv, huv, hs⟩
      obtain h0 | h2 : ((S.filter fun v => T.Adj u v ∧ T.s S u v = 1).filter
          fun v => ∃ f ∈ X, u ∈ f ∧ v ∈ f).card = 0 ∨ ((S.filter fun v => T.Adj u v ∧ T.s S u v = 1).filter
          fun v => ∃ f ∈ X, u ∈ f ∧ v ∈ f).card = 2 := by
        rw [Nat.even_iff] at hev; omega
      · exfalso
        obtain ⟨f, hf, huf⟩ := hex
        have hall := closed_at hX hu (fun w hw huw hs hex => by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
          exact h0 (Finset.mem_filter.2 ⟨hw, huw, hs⟩) hex) hp hf huf
        have : T.s S u v = 2 := by
          rw [s_inFaces hu, ← two_at huv]; congr 1
          apply Finset.Subset.antisymm (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          intro g hg
          obtain ⟨hg, h3, h4⟩ := Finset.mem_filter.1 hg
          exact Finset.mem_filter.2 ⟨hX.1 (hall g hg h3), h3, h4⟩
        omega
      · have := Finset.eq_of_subset_of_card_le hsub (by rw [hA, h2])
        rw [← this] at hvA
        exact (Finset.mem_filter.1 hvA).2
    intro g hg hug
    by_contra hgX
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [hA]; norm_num :
      0 < (S.filter fun v => T.Adj u v ∧ T.s S u v = 1).card)
    obtain ⟨hv, huv, hs⟩ := Finset.mem_filter.1 hv
    obtain ⟨f, hf, f1, f2⟩ := both X h hex v hv huv hs
    obtain ⟨f', hf', f1', f2'⟩ := both _ h.compl ⟨g, Finset.mem_sdiff.2 ⟨hg, hgX⟩, hug⟩ v hv huv hs
    obtain ⟨hf'P, hf'X⟩ := Finset.mem_sdiff.1 hf'
    rw [s_inFaces hu] at hs
    have := Finset.card_le_one.1 hs.le f (Finset.mem_filter.2 ⟨h.1 hf, f1, f2⟩) f'
      (Finset.mem_filter.2 ⟨hf'P, f1', f2'⟩)
    exact hf'X (this ▸ hf)

/-- the faces inside `S` are connected across the edges inside `S` -/
theorem dual_conn (hc : T.Conn S) (hw : ∀ u ∈ S, T.w S u ≤ 1) (hk : ∀ u ∈ S, 2 ≤ T.k S u)
    {X : Finset (Finset (Fin n))} (h : DualClosed T S X) (h0 : X.Nonempty) : X = T.inFaces S := by
  have hD := hc.2 (S.filter fun u => ∃ f ∈ X, u ∈ f) (Finset.filter_subset _ _) (by
    obtain ⟨f, hf⟩ := h0
    obtain ⟨h1, h2⟩ := mem_inFaces.1 (h.1 hf)
    obtain ⟨u, hu⟩ : f.Nonempty := Finset.card_pos.1 (by rw [T.card_face f h1]; norm_num)
    exact ⟨u, Finset.mem_filter.2 ⟨h2 hu, f, hf, hu⟩⟩) (by
    intro u hu v hv huv
    obtain ⟨hu, hex⟩ := Finset.mem_filter.1 hu
    have : 0 < T.s S u v := by rcases s_pos_of (hw u hu) (hk u hu) hv huv with h | h <;> omega
    rw [s_inFaces hu] at this
    obtain ⟨g, hg⟩ := Finset.card_pos.1 this
    obtain ⟨hg, h1, h2⟩ := Finset.mem_filter.1 hg
    exact Finset.mem_filter.2 ⟨hv, g, h.at_vertex hu (hw u hu) (hk u hu) hex g hg h1, h2⟩)
  refine Finset.Subset.antisymm h.1 fun g hg => ?_
  obtain ⟨h1, h2⟩ := mem_inFaces.1 hg
  obtain ⟨u, hu⟩ : g.Nonempty := Finset.card_pos.1 (by rw [T.card_face g h1]; norm_num)
  have huS := h2 hu
  have : u ∈ S.filter fun u => ∃ f ∈ X, u ∈ f := by rw [hD]; exact huS
  exact h.at_vertex huS (hw u huS) (hk u huS) (Finset.mem_filter.1 this).2 g hg hu

/-! ### The exterior walk is a simple cycle -/

private theorem w_rim (hu : u ∈ T.rim S) (hw : T.w S u ≤ 1) (hk : 2 ≤ T.k S u) : T.w S u = 1 := by
  obtain ⟨huS, w, hwS, huw⟩ := mem_rim.1 hu
  have := T.one_le_w S u (by omega) (k_lt_of_out huw hwS)
  omega

/-- **The exterior walk as a simple cycle.** If the walk passes each vertex at most once and every
vertex of `S` has two neighbors in `S`, the walk edges (those with one face inside `S`) form a
simple cycle through the `m` vertices of the rim: two at each vertex, and connected; its length `l`
is `m`. -/
theorem exterior_cycle (h : T.Side S) (hw : ∀ u ∈ S, T.w S u ≤ 1) (hk : ∀ u ∈ S, 2 ≤ T.k S u) :
    (∀ u ∈ T.rim S, ((T.rim S).filter fun v => T.Adj u v ∧ T.s S u v = 1).card = 2) ∧
    (∀ D ⊆ T.rim S, D.Nonempty →
      (∀ u ∈ D, ∀ v ∈ T.rim S, T.Adj u v → T.s S u v = 1 → v ∈ D) → D = T.rim S) ∧
    T.facesMeet S 2 = (T.rim S).card := by
  have hrS := rim_sub (T := T) S
  -- the end of a walk edge is on the rim
  have hend : ∀ u ∈ S, ∀ v ∈ S, T.Adj u v → T.s S u v = 1 → v ∈ T.rim S := by
    intro u hu v hv huv hs
    by_contra hr
    have : T.w S v = 0 := by
      have h0 : T.k Sᶜ v = 0 := T.k_zero.2 fun a ha hva =>
        hr (mem_rim.2 ⟨hv, a, Finset.mem_compl.1 ha, hva⟩)
      have := T.k_eq Sᶜ v
      have := T.w_compl S v
      omega
    rw [s_symm hu hv, s_of_w_zero this hu huv.symm] at hs
    omega
  have hfil : ∀ u ∈ T.rim S, ((T.rim S).filter fun v => T.Adj u v ∧ T.s S u v = 1) =
      S.filter fun v => T.Adj u v ∧ T.s S u v = 1 := by
    intro u hu; ext v; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hrS h.1, h.2⟩, fun h => ⟨hend u (hrS hu) v h.1 h.2.1 h.2.2, h.2⟩⟩
  have h2 : ∀ u ∈ T.rim S, ((T.rim S).filter fun v => T.Adj u v ∧ T.s S u v = 1).card = 2 :=
    fun u hu => by
      rw [hfil u hu]
      exact (two_walk_edges (w_rim hu (hw u (hrS hu)) (hk u (hrS hu))) (hk u (hrS hu))).1
  refine ⟨h2, fun D hD h0 hcl => ?_, ?_⟩
  · let Z := T.edges.filter fun e => ∃ u ∈ D, ∃ v ∈ T.rim S, T.Adj u v ∧ T.s S u v = 1 ∧ e = {u, v}
    have hZmem : ∀ v, v ∉ D → ∀ e ∈ Z, v ∉ e := by
      intro v hv e he hve
      obtain ⟨-, x, hx, y, hy, h3, h4, rfl⟩ := Finset.mem_filter.1 he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      exacts [hv hx, hv (hcl x hx _ hy h3 h4)]
    obtain ⟨W, hW, hb⟩ := exists_side (Z := Z) (Finset.filter_subset _ _) (by
      intro v
      by_cases hv : v ∈ D
      · have : Z.filter (v ∈ ·) =
            ((T.rim S).filter fun w => T.Adj v w ∧ T.s S v w = 1).image fun w => {v, w} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_image, Z]
          constructor
          · rintro ⟨⟨-, x, hx, y, hy, h3, h4, rfl⟩, hve⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with rfl | rfl
            · exact ⟨y, ⟨hy, h3, h4⟩, rfl⟩
            · exact ⟨x, ⟨hD hx, h3.symm, by rw [s_symm (hrS hy) (hrS (hD hx))]; exact h4⟩,
                Finset.pair_comm _ _⟩
          · rintro ⟨w, ⟨hw, h3, h4⟩, rfl⟩
            exact ⟨⟨adj_edge h3, v, hv, w, hw, h3, h4, rfl⟩, by simp⟩
        rw [this, Finset.card_image_of_injOn, h2 v (hD hv)]
        · exact even_two
        · intro x hx y hy hxy
          have h3 : T.Adj v x := (Finset.mem_filter.1 hx).2.1
          have : x ∈ ({v, y} : Finset (Fin n)) := by
            have hxy : ({v, x} : Finset (Fin n)) = {v, y} := hxy
            rw [← hxy]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_left h3.1.symm
      · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he => hZmem v hv e he)]
        exact Even.zero)
    -- crossing an edge outside `Z`
    have cross : ∀ X ⊆ T.faces, (∀ e ∈ T.edges, e ∈ Z ↔ (X.filter (e ⊆ ·)).card = 1) →
        ∀ e ∈ T.edges, e ∉ Z → ∀ f ∈ X, e ⊆ f → ∀ g ∈ T.faces, e ⊆ g → g ∈ X := by
      intro X hX hb e he heZ f hf hef g hg heg
      by_contra hgX
      have h3 : 1 ≤ (X.filter (e ⊆ ·)).card := Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hf, hef⟩⟩
      have h4 : 1 ≤ ((T.faces \ X).filter (e ⊆ ·)).card :=
        Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hg, hgX⟩, heg⟩⟩
      have := count_compl hX he
      exact heZ ((hb e he).2 (by omega))
    -- all faces with a corner outside `S` lie on the same side
    have out : ∀ X ⊆ T.faces, (∀ e ∈ T.edges, e ∈ Z ↔ (X.filter (e ⊆ ·)).card = 1) →
        (∃ f ∈ X, ¬ f ⊆ S) → ∀ g ∈ T.faces, ¬ g ⊆ S → g ∈ X := by
      intro X hX hb hex
      have at_y : ∀ y ∉ S, ∀ f ∈ X, y ∈ f → ∀ g ∈ T.faces, y ∈ g → g ∈ X := by
        intro y hy f hf hyf
        refine T.faces_at_mem (fun f hf a ha hay hyf g hg hyg hag => ?_) hf (hX hf) hyf
        obtain ⟨h3, h4⟩ := pair_edge (hX hf) hyf ha hay.symm
        exact cross X hX hb _ h3 (fun hz => hZmem y (fun h' => hy (hrS (hD h'))) _ hz (by simp)) f hf h4
          g hg (pair_edge hg hyg hag hay.symm).2
      have hall := h.2.2 (Sᶜ.filter fun y => ∃ f ∈ X, y ∈ f) (Finset.filter_subset _ _) (by
        obtain ⟨f, hf, hfS⟩ := hex
        obtain ⟨y, hyf, hy⟩ := Finset.not_subset.1 hfS
        exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_compl.2 hy, f, hf, hyf⟩⟩) (by
        rintro a ha b hb' ⟨-, g, hg, hag, hbg⟩
        obtain ⟨ha, f, hf, haf⟩ := Finset.mem_filter.1 ha
        exact Finset.mem_filter.2
          ⟨hb', g, at_y a (Finset.mem_compl.1 ha) f hf haf g hg hag, hbg⟩)
      intro g hg hgS
      obtain ⟨y, hyg, hy⟩ := Finset.not_subset.1 hgS
      have hy' : y ∈ Sᶜ.filter fun y => ∃ f ∈ X, y ∈ f := by rw [hall]; exact Finset.mem_compl.2 hy
      obtain ⟨-, f, hf, hyf⟩ := Finset.mem_filter.1 hy'
      exact at_y y hy f hf hyf g hg hyg
    -- the side without those faces
    obtain ⟨X, hX, hXb, hXS⟩ : ∃ X ⊆ T.faces,
        (∀ e ∈ T.edges, e ∈ Z ↔ (X.filter (e ⊆ ·)).card = 1) ∧ ∀ f ∈ X, f ⊆ S := by
      by_cases hex : ∃ f ∈ W, ¬ f ⊆ S
      · refine ⟨T.faces \ W, Finset.sdiff_subset, fun e he => ?_, fun f hf => ?_⟩
        · rw [hb e he]; have := count_compl hW he; omega
        · by_contra hfS
          obtain ⟨hf, hfW⟩ := Finset.mem_sdiff.1 hf
          exact hfW (out W hW hb hex f hf hfS)
      · push Not at hex; exact ⟨W, hW, hb, hex⟩
    have hXc : DualClosed T S X := by
      refine ⟨fun f hf => mem_inFaces.2 ⟨hX hf, hXS f hf⟩, fun f hf g hg x y hxy f1 f2 g1 g2 => ?_⟩
      by_cases hfg : f = g
      · exact hfg ▸ hf
      obtain ⟨h3, h4⟩ := pair_edge (hX hf) f1 f2 hxy
      obtain ⟨hgT, hgS⟩ := mem_inFaces.1 hg
      refine cross X hX hXb _ h3 (fun hz => ?_) f hf h4 g hgT (pair_edge hgT g1 g2 hxy).2
      obtain ⟨-, p, hp, q, hq, -, h5, h6⟩ := Finset.mem_filter.1 hz
      rw [s_inFaces (hrS (hD hp))] at h5
      have hp' : p ∈ ({x, y} : Finset (Fin n)) := by rw [h6]; simp
      have hq' : q ∈ ({x, y} : Finset (Fin n)) := by rw [h6]; simp
      have h7 := (pair_edge hgT g1 g2 hxy).2
      exact hfg (Finset.card_le_one.1 h5.le f
        (Finset.mem_filter.2 ⟨mem_inFaces.2 ⟨hX hf, hXS f hf⟩, h4 hp', h4 hq'⟩) g
        (Finset.mem_filter.2 ⟨hg, h7 hp', h7 hq'⟩))
    have hXall : X = T.inFaces S := by
      refine dual_conn h.1 hw hk hXc ?_
      obtain ⟨u, hu⟩ := h0
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h2 u (hD hu)]; norm_num :
        0 < ((T.rim S).filter fun v => T.Adj u v ∧ T.s S u v = 1).card)
      obtain ⟨hv, h3, h4⟩ := Finset.mem_filter.1 hv
      have : (X.filter (({u, v} : Finset (Fin n)) ⊆ ·)).card = 1 :=
        (hXb _ (adj_edge h3)).1 (Finset.mem_filter.2 ⟨adj_edge h3, u, hu, v, hv, h3, h4, rfl⟩)
      obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (X.filter (({u, v} : Finset (Fin n)) ⊆ ·)).card)
      exact ⟨f, (Finset.mem_filter.1 hf).1⟩
    refine Finset.Subset.antisymm hD fun u hu => ?_
    by_contra huD
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h2 u hu]; norm_num :
      0 < ((T.rim S).filter fun v => T.Adj u v ∧ T.s S u v = 1).card)
    obtain ⟨hv, h3, h4⟩ := Finset.mem_filter.1 hv
    have h5 : ({u, v} : Finset (Fin n)) ∈ Z := by
      refine (hXb _ (adj_edge h3)).2 ?_
      rw [hXall, ← h4, s_inFaces (hrS hu)]; congr 1; ext f
      simp [Finset.insert_subset_iff]
    exact hZmem u huD _ h5 (by simp)
  · rw [x_eq, Finset.card_eq_sum_ones, ← Finset.sum_sdiff hrS]
    have a1 : ∑ v ∈ S \ T.rim S, T.w S v = 0 := Finset.sum_eq_zero fun v hv => by
      obtain ⟨hvS, hr⟩ := Finset.mem_sdiff.1 hv
      have h0 : T.k Sᶜ v = 0 := T.k_zero.2 fun a ha hva =>
        hr (mem_rim.2 ⟨hvS, a, Finset.mem_compl.1 ha, hva⟩)
      have := T.k_eq Sᶜ v
      have := T.w_compl S v
      omega
    rw [a1, zero_add]
    exact Finset.sum_congr rfl fun v hv => w_rim hv (hw v (hrS hv)) (hk v (hrS hv))

/-! ### Triangulated polygons and the dual tree -/

variable (T) in
/-- the diagonals: edges inside `S` with both faces inside `S` -/
def diagonals (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  T.edges.filter fun e => ((T.inFaces S).filter (e ⊆ ·)).card = 2
variable (T) in
/-- the dual graph: triangles inside `S`, joined across the diagonals -/
def dual (S : Finset (Fin n)) : SimpleGraph (T.inFaces S) where
  Adj f g := f ≠ g ∧ (f.1 ∩ g.1).card = 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A triangulated polygon with `r` corners has `r - 2` triangles and `r - 3` diagonals. -/
theorem poly_counts (hχ : T.chi S = 2) (hw : ∀ u ∈ S, T.w S u = 1) (hk : ∀ u ∈ S, 2 ≤ T.k S u) :
    (T.inFaces S).card + 2 = S.card ∧ (T.diagonals S).card + 3 = S.card := by
  have h1 : T.facesMeet S 2 = S.card := by
    rw [x_eq, Finset.sum_congr rfl hw, Finset.card_eq_sum_ones]
  have h2 := card_inFaces (T := T) (S := S)
  unfold chi at hχ
  have h3 : (T.inFaces S).card + 2 = S.card := by omega
  refine ⟨h3, ?_⟩
  -- edges inside `S`, counted by the triangles
  let E := T.edges.filter (· ⊆ S)
  have h4 : 2 * E.card = T.facesMeet S 2 + 3 * T.facesMeet S 3 := by
    rw [← two_edges]; unfold edgesIn; congr 2; ext e
    simp only [E, Finset.mem_filter, mem_edges, Finset.mem_powersetCard]; tauto
  have h5 : ∑ e ∈ E, ((T.inFaces S).filter (e ⊆ ·)).card = 3 * (T.inFaces S).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨hf, hfS⟩ := mem_inFaces.1 hf
    rw [← Finset.card_filter]
    have : E.filter (· ⊆ f) = f.powersetCard 2 := by
      rw [← face_edges hf, Finset.filter_filter]; congr 1; ext e
      exact ⟨fun h => h.2, fun h => ⟨h.trans hfS, h⟩⟩
    rw [this, Finset.card_powersetCard, T.card_face f hf]; rfl
  have h6 : ∀ e ∈ E, ((T.inFaces S).filter (e ⊆ ·)).card =
      1 + if ((T.inFaces S).filter (e ⊆ ·)).card = 2 then 1 else 0 := by
    intro e he
    obtain ⟨he, heS⟩ := Finset.mem_filter.1 he
    obtain ⟨u, v, huv, rfl⟩ := edge_adj he
    have hu : u ∈ S := heS (by simp)
    have hv : v ∈ S := heS (by simp)
    have h7 : ((T.inFaces S).filter (({u, v} : Finset (Fin n)) ⊆ ·)).card = T.s S u v := by
      rw [s_inFaces hu]; congr 1; ext f; simp [Finset.insert_subset_iff]
    rw [h7]
    rcases s_pos_of (hw u hu).le (hk u hu) hv huv with h | h <;> simp [h]
  rw [Finset.sum_congr rfl h6, Finset.sum_add_distrib, ← Finset.card_eq_sum_ones,
    ← Finset.card_filter] at h5
  have h8 : T.diagonals S = E.filter fun e => ((T.inFaces S).filter (e ⊆ ·)).card = 2 := by
    ext e; simp only [diagonals, E, Finset.mem_filter]
    constructor
    · rintro ⟨he, h9⟩
      obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < ((T.inFaces S).filter (e ⊆ ·)).card)
      obtain ⟨hf, hef⟩ := Finset.mem_filter.1 hf
      exact ⟨⟨he, hef.trans (mem_inFaces.1 hf).2⟩, h9⟩
    · rintro ⟨⟨he, -⟩, h9⟩; exact ⟨he, h9⟩
  rw [h8]
  omega

/-- **The triangles joined across the diagonals form a tree**, by connectedness and the count of
triangles and diagonals. -/
theorem dual_tree (hc : T.Conn S) (hχ : T.chi S = 2) (hw : ∀ u ∈ S, T.w S u = 1)
    (hk : ∀ u ∈ S, 2 ≤ T.k S u) : (T.dual S).IsTree := by
  obtain ⟨c1, c2⟩ := poly_counts hχ hw hk
  have hcard : 3 ≤ S.card := by omega
  have hne : (T.inFaces S).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨f₀, hf₀⟩ := hne
  have hconn : (T.dual S).Connected := by
    have hall : ∀ g, (T.dual S).Reachable ⟨f₀, hf₀⟩ g := by
      let X := (Finset.univ.filter fun g => (T.dual S).Reachable ⟨f₀, hf₀⟩ g).image Subtype.val
      have hX : DualClosed T S X := by
        refine ⟨fun f hf => ?_, fun f hf g hg x y hxy f1 f2 g1 g2 => ?_⟩
        · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hf; exact g.2
        · obtain ⟨f, hf₁, rfl⟩ := Finset.mem_image.1 hf
          clear hf
          have hf := (Finset.mem_filter.1 hf₁).2
          refine Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          by_cases hfg : f = ⟨g, hg⟩
          · exact hfg ▸ hf
          refine hf.trans (SimpleGraph.Adj.reachable ⟨hfg, ?_⟩)
          have h1 : ({x, y} : Finset (Fin n)) ⊆ f.1 ∩ g := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.2 ⟨by assumption, by assumption⟩
          have h2 := Finset.card_le_card h1
          rw [Finset.card_pair hxy] at h2
          have h3 := T.card_face _ (mem_inFaces.1 f.2).1
          have h4 := T.card_face _ (mem_inFaces.1 hg).1
          have h5 := Finset.card_le_card (Finset.inter_subset_left (s₁ := f.1) (s₂ := g))
          by_contra h6
          have h6 : (f.1 ∩ g).card ≠ 2 := h6
          have h7 : f.1 ∩ g = f.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          exact hfg (Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h7)
            (by show g.card ≤ _; omega)))
      have := dual_conn hc (fun u hu => (hw u hu).le) hk hX
        ⟨f₀, Finset.mem_image.2 ⟨⟨f₀, hf₀⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _⟩, rfl⟩⟩
      intro g
      have hg : g.1 ∈ X := by rw [this]; exact g.2
      obtain ⟨g', h1, h2⟩ := Finset.mem_image.1 hg
      rw [← Subtype.ext h2]; exact (Finset.mem_filter.1 h1).2
    have : Nonempty (T.inFaces S) := ⟨⟨f₀, hf₀⟩⟩
    exact ⟨fun f g => (hall f).symm.trans (hall g)⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (T.dual S).edgeSet ≤ (T.diagonals S).card := by
    let φ : Sym2 (T.inFaces S) → Finset (Fin n) :=
      Sym2.lift ⟨fun f g => f.1 ∩ g.1, fun f g => Finset.inter_comm _ _⟩
    rw [← Nat.card_eq_finsetCard]
    have hmem : ∀ f g, (T.dual S).Adj f g → f.1 ∩ g.1 ∈ T.diagonals S := by
      intro f g hfg
      have he : f.1 ∩ g.1 ∈ T.edges :=
        mem_edges.2 ⟨hfg.2, f.1, (mem_inFaces.1 f.2).1, Finset.inter_subset_left⟩
      refine Finset.mem_filter.2 ⟨he, le_antisymm ?_ ?_⟩
      · rw [← edge_faces he]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      · rw [← Finset.card_pair (fun e => hfg.1 (Subtype.ext e) : f.1 ≠ g.1)]
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [Finset.mem_filter.2 ⟨f.2, Finset.inter_subset_left⟩,
          Finset.mem_filter.2 ⟨g.2, Finset.inter_subset_right⟩]
    refine Nat.card_le_card_of_injective
      (fun e : (T.dual S).edgeSet => (⟨φ e.1, ?_⟩ : T.diagonals S)) ?_
    · obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ f g => exact hmem f g he
    · rintro ⟨e, he⟩ ⟨e', he'⟩ h
      induction e using Sym2.ind with
      | _ f g =>
      induction e' using Sym2.ind with
      | _ f' g' =>
      have h : f.1 ∩ g.1 = f'.1 ∩ g'.1 := congrArg Subtype.val h
      have h3 := (Finset.mem_filter.1 (hmem f g he)).2
      have hfg : f.1 ≠ g.1 := fun e => he.1 (Subtype.ext e)
      have h4 : ({f.1, g.1} : Finset (Finset (Fin n))) =
          (T.inFaces S).filter (f.1 ∩ g.1 ⊆ ·) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          exacts [Finset.mem_filter.2 ⟨f.2, Finset.inter_subset_left⟩,
            Finset.mem_filter.2 ⟨g.2, Finset.inter_subset_right⟩]
        · rw [h3, Finset.card_pair hfg]
      have h5 : f'.1 ∈ ({f.1, g.1} : Finset (Finset (Fin n))) := by
        rw [h4, h]; exact Finset.mem_filter.2 ⟨f'.2, Finset.inter_subset_left⟩
      have h6 : g'.1 ∈ ({f.1, g.1} : Finset (Finset (Fin n))) := by
        rw [h4, h]; exact Finset.mem_filter.2 ⟨g'.2, Finset.inter_subset_right⟩
      have hne' : f' ≠ g' := he'.1
      apply Subtype.ext
      show s(f, g) = s(f', g')
      simp only [Finset.mem_insert, Finset.mem_singleton, ← Subtype.ext_iff] at h5 h6
      rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl
      · exact absurd rfl hne'
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne'
  have h3 : Nat.card (T.inFaces S) = (T.inFaces S).card := Nat.card_eq_finsetCard _
  omega

/-- For four or more corners there are two ears, with corners of degree two in the polygon that are
not adjacent. -/
theorem ears (hc : T.Conn S) (h4 : 4 ≤ S.card) (hχ : T.chi S = 2) (hw : ∀ u ∈ S, T.w S u = 1)
    (hk : ∀ u ∈ S, 2 ≤ T.k S u) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ T.k S u = 2 ∧ T.k S v = 2 ∧ ¬ T.Adj u v := by
  obtain ⟨u, hu, v, hv, huv, h1, h2⟩ := two_ears hχ hw hk
  exact ⟨u, hu, v, hv, huv, h1, h2, ears_apart hc h4 hw hu hv h1 h2⟩

/-! ### The fans -/

/-- the exterior neighbors of a member `v` of the link: `d - 3` of them -/
theorem Good.fan_card (h : T.Good a) (hv : T.Adj a v) :
    ((T.out a).filter (T.Adj v)).card + 3 = T.deg v := by
  have h1 := T.deg_split a v
  have h2 := (h.member hv).1
  have h3 : T.k (T.out a) v = ((T.out a).filter (T.Adj v)).card := T.k_eq_card _ _
  omega

/-- two members of the star at `x` -/
private theorem two_le_k {x y z : Fin n} (hy : y ∈ T.star a) (hz : z ∈ T.star a) (hyz : y ≠ z)
    (h1 : T.Adj x y) (h2 : T.Adj x z) : 2 ≤ T.k (T.star a) x := by
  rw [k_eq_card, ← Finset.card_pair hyz]
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  exacts [Finset.mem_filter.2 ⟨hy, h1⟩, Finset.mem_filter.2 ⟨hz, h2⟩]

/-- **The fan at a member `v` of the link of degree `d ≥ 5`.** Its exterior neighbors are the two
third vertices `e`, `e'` on the link edges at `v`, which are distinct, and `d - 5` intervening ones
that meet no other member of the link. -/
theorem Good.fan (h : T.Good a) (hv : T.Adj a v) (h5 : 5 ≤ T.deg v) :
    ∃ p q e e', T.F a v p ∧ T.F a v q ∧ p ≠ q ∧ T.F v p e ∧ T.F v q e' ∧ e ≠ e' ∧
      e ∈ T.out a ∧ e' ∈ T.out a ∧
      (∀ x ∈ T.out a, T.Adj v x → x ≠ e → x ≠ e' → ∀ y, T.Adj a y → T.Adj x y → y = v) ∧
      (((T.out a).filter (T.Adj v)).filter fun x => x ≠ e ∧ x ≠ e').card + 5 = T.deg v := by
  obtain ⟨p, hp⟩ := Four14.exF hv
  obtain ⟨q, hqp, hq⟩ := hp.other
  have hp' : T.F v p a := by fx hp
  have hq' : T.F v q a := by fx hq
  obtain ⟨e, hea, he⟩ := hp'.other
  obtain ⟨e', hea', he'⟩ := hq'.other
  have third : ∀ {p e}, T.F a v p → T.F v p e → e ≠ a → e ∈ T.out a := by
    intro p e h1 h2 h3
    refine mem_E.2 ⟨h3, fun hae => ?_⟩
    have h6 : T.F v e a := Four14.of_mem (h.tri v e a h2.swap.adj hae.symm hv.symm)
    have := Four14.closes3 (by fx h1 : T.F v a p) h2 h6
    omega
  have heo := third hp he hea
  have heo' := third hq he' hea'
  have hne : e ≠ e' := by
    rintro rfl
    have := Four14.closes4 hp' (by fx hq : T.F v a q) he' he.swap hqp.symm hea.symm
    omega
  have h2 : 2 ≤ (T.out a).card := by
    rw [← Finset.card_pair hne]
    refine Finset.card_le_card fun t ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  -- an exterior neighbor that meets another member of the link is a third vertex
  have key : ∀ x ∈ T.out a, T.Adj v x → 2 ≤ T.k (T.star a) x → x = e ∨ x = e' := by
    intro x hx hvx hk
    have hw1 : T.w (T.star a) x = 1 := by
      have := h.w_ring eulerSides h2 (Finset.mem_filter.2 ⟨hx, by omega⟩ : x ∈ T.ring a)
      unfold out at this; rwa [w_compl] at this
    have hs : T.s (T.star a) x v ≠ 0 := fun h0 => by
      have := k_of_s_zero hw1 hvx.symm (mem_N.2 (.inr hv)) h0; omega
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hs)
    obtain ⟨hf, hxf, hvf, hall⟩ := Finset.mem_filter.1 hf
    obtain ⟨z, hz1, hz2, rfl⟩ := T.face_eq_of_mem hf hvf hxf hvx.1.symm
    have hxz : T.F v x z := Four14.of_mem hf
    have haz : T.Adj a z := by
      rcases mem_N.1 (hall z (by simp) hz2) with rfl | h'
      · exact absurd hxz.adj'.symm (mem_E.1 hx).2
      · exact h'
    have hzF : T.F a v z := Four14.of_mem (h.tri a v z hv hxz.swap.adj haz)
    by_cases hzp : z = p
    · subst hzp
      exact .inl (hp'.uniq hxz.swap he (fun e => (mem_E.1 hx).1 e) hea)
    · have : z = q := hp.uniq hzF hq hzp hqp
      subst this
      exact .inr (hq'.uniq hxz.swap he' (fun e => (mem_E.1 hx).1 e) hea')
  refine ⟨p, q, e, e', hp, hq, hqp.symm, he, he', hne, heo, heo', ?_, ?_⟩
  · intro x hx hvx h1 h1' y hay hxy
    by_contra hyv
    rcases key x hx hvx (two_le_k (mem_N.2 (.inr hv)) (mem_N.2 (.inr hay)) (Ne.symm hyv) hvx.symm hxy)
      with h6 | h6
    exacts [h1 h6, h1' h6]
  · have h6 := h.fan_card hv
    have h7 : ((T.out a).filter (T.Adj v)).filter (fun x => x ≠ e ∧ x ≠ e') =
        ((T.out a).filter (T.Adj v)) \ {e, e'} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    have h8 : ({e, e'} : Finset (Fin n)) ⊆ (T.out a).filter (T.Adj v) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨heo, he.swap.adj⟩, Finset.mem_filter.2 ⟨heo', he'.swap.adj⟩]
    have h9 := Finset.card_sdiff_add_card_eq_card h8
    rw [Finset.card_pair hne] at h9
    rw [h7]; omega

/-- **The merger.** At a member `v` of the link of degree four the two third vertices coincide; the
merged vertex `e` is the only exterior neighbor of `v`, and its neighbors on the link are `v` and
the two members next to `v`. -/
theorem Good.merger (h : T.Good a) (hU : ∀ x y, T.Adj x a → T.Adj y a → T.deg x = 4 →
    T.deg y = 4 → x = y) (hv : T.Adj a v) (h4 : T.deg v = 4) :
    ∃ p q e, T.F a v p ∧ T.F a v q ∧ p ≠ q ∧ T.F v p e ∧ T.F v q e ∧ e ∈ T.out a ∧
      (∀ x ∈ T.out a, T.Adj v x → x = e) ∧ ∀ y, T.Adj a y → (T.Adj e y ↔ y = p ∨ y = v ∨ y = q) := by
  obtain ⟨p, hp⟩ := Four14.exF hv
  obtain ⟨q, hqp, hq⟩ := hp.other
  have hp' : T.F v p a := by fx hp
  have hq' : T.F v q a := by fx hq
  obtain ⟨e, hea, he⟩ := hp'.other
  obtain ⟨e', hea', he'⟩ := hq'.other
  have third : ∀ {p e}, T.F a v p → T.F v p e → e ≠ a → e ∈ T.out a := by
    intro p e h1 h2 h3
    refine mem_E.2 ⟨h3, fun hae => ?_⟩
    have h6 : T.F v e a := Four14.of_mem (h.tri v e a h2.swap.adj hae.symm hv.symm)
    have := Four14.closes3 (by fx h1 : T.F v a p) h2 h6
    omega
  have heo := third hp he hea
  have heo' := third hq he' hea'
  have hone := fun x (hx : x ∈ T.out a) y (hy : y ∈ T.out a) h1 h2 =>
    h.one_out h4 hv.symm hx hy h1 h2
  obtain rfl : e' = e := hone _ heo' _ heo he'.swap.adj he.swap.adj
  refine ⟨p, q, e', hp, hq, hqp.symm, he, he', heo, fun x hx hvx => hone x hx _ heo hvx he.swap.adj, ?_⟩
  have hsub : ({p, v, q} : Finset (Fin n)) ⊆ (T.star a).filter (T.Adj e') := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨mem_N.2 (.inr hp.swap.adj), he.adj'.symm⟩
    · exact Finset.mem_filter.2 ⟨mem_N.2 (.inr hv), he.swap.adj.symm⟩
    · exact Finset.mem_filter.2 ⟨mem_N.2 (.inr hq.swap.adj), he'.adj'.symm⟩
  have hle := (h.nbrs' hU heo).1
  rw [k_eq_card] at hle
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_eq_three.2 ⟨p, v, q, hp.ne₃.symm, hqp.symm, hq.ne₃, rfl⟩]; exact hle)
  intro y hy
  have : y ∈ ({p, v, q} : Finset (Fin n)) ↔ y ∈ (T.star a).filter (T.Adj e') := by rw [heq]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at this
  rw [this]
  exact ⟨fun h1 => ⟨mem_N.2 (.inr hy), h1⟩, fun h1 => h1.2⟩

/-- **(A2)**: `|S| = d + ∑ (d_i - 5) ≤ n - 1 - d`, for the ring `S` of exterior neighbors of the
link, written with integers. The bound is strict by `Good.ring_ne`. -/
theorem Good.A2 (h : T.Good a) (hU : T.OneLow) (h2 : 2 ≤ (T.out a).card) :
    ((T.ring a).card : ℤ) = T.deg a + ∑ i ∈ T.lk a, ((T.deg i : ℤ) - 5) ∧
    (T.deg a : ℤ) + ∑ i ∈ T.lk a, ((T.deg i : ℤ) - 5) ≤ n - 1 - T.deg a ∧
    2 * (T.deg a : ℤ) + ∑ i ∈ T.lk a, ((T.deg i : ℤ) - 5) ≤ n - 2 := by
  have h1 := h.ring_card eulerSides h2
  have h3 := h.ring_lt eulerSides hU h2
  have h4 : ∑ i ∈ T.lk a, ((T.deg i : ℤ) - 5) = (∑ i ∈ T.lk a, T.deg i : ℕ) - 5 * T.deg a := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_R]; push_cast; ring
  rw [h4]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- the ring of `a` is the rim of the exterior of the star, and it is a simple cycle -/
theorem Good.ring_cycle (h : T.Good a) (hU : T.OneLow) (h2 : 2 ≤ (T.out a).card) :
    T.ring a = T.rim (T.out a) ∧
    (∀ u ∈ T.ring a, ((T.ring a).filter fun v => T.Adj u v ∧ T.s (T.out a) u v = 1).card = 2) ∧
    ∀ D ⊆ T.ring a, D.Nonempty →
      (∀ u ∈ D, ∀ v ∈ T.ring a, T.Adj u v → T.s (T.out a) u v = 1 → v ∈ D) → D = T.ring a := by
  have hr : T.ring a = T.rim (T.out a) := by
    ext e; rw [ring, Finset.mem_filter, mem_rim]
    refine and_congr_right fun _ => ?_
    rw [T.k_pos]
    simp only [out, Finset.mem_compl, not_not]
  have hS := h.side eulerSides (Finset.card_pos.1 (by omega))
  have := exterior_cycle hS (fun u hu => ?_) fun u hu => ?_
  · rw [hr]; exact ⟨rfl, this.1, this.2.1⟩
  · unfold out; rw [w_compl]; exact h.arc hu
  · have h3 := T.deg_split a u
    have h4 := h.nbrs hU hu
    have h5 := h.four u
    by_contra hlt
    obtain ⟨x, x4, xa, xu⟩ := h4.2 (by omega)
    have : u = x := hU u x (by omega) x4
    exact xu.1 this.symm

end KeplerHand.SphereTri
