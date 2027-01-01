module

public import KeplerHand.Cons.ShellFaces

/-! Theorem 24.1, "Seven long edges: the regions". Removing a long edge whose two faces have no other
long side leaves a quadrilateral. Its corners at a point `x` are listed by `Q x`: the edge itself, if
`x` is one of its ends (the corner consists of two triangle angles), or else the face with corner `x`.
`regions` collects what the count uses. -/

@[expose] public section

open Finset
open scoped RealInnerProductSpace Classical
namespace KeplerHand
namespace Shell
variable (v : Fin 12 → V3) (T : SphereTri 12)

/-- a long edge that is the diagonal of a quadrilateral -/
def Good (e : Finset (Fin 12)) : Prop :=
  e ∈ longEdges v T ∧ ∀ f ∈ T.faces, e ⊆ f → longSides v f = {e}
/-- a face that is half of a quadrilateral -/
def GF (f : Finset (Fin 12)) : Prop := ∃ e, Good v T e ∧ longSides v f = {e}
/-- the faces of the pentagon -/
def Bad (f : Finset (Fin 12)) : Prop := longSides v f ≠ ∅ ∧ ¬ GF v T f

noncomputable def endE (x : Fin 12) : Finset (Finset (Fin 12)) :=
  (longEdges v T).filter fun e => Good v T e ∧ x ∈ e
noncomputable def apexF (x : Fin 12) : Finset (Finset (Fin 12)) :=
  T.faces.filter fun f => ∃ e, Good v T e ∧ longSides v f = {e} ∧ x ∈ f ∧ x ∉ e
/-- the quadrilateral corners at `x` -/
noncomputable def Q (x : Fin 12) : Finset (Finset (Fin 12)) := endE v T x ∪ apexF v T x
/-- the angle of the corner `s` at `x` -/
noncomputable def ca (x : Fin 12) (s : Finset (Fin 12)) : ℝ :=
  ∑ f ∈ T.faces.filter (s ⊆ ·), angFace v x f
/-- the number of triangle corners at `x` -/
noncomputable def tri (x : Fin 12) : ℕ := (T.faces.filter fun f => x ∈ f ∧ longSides v f = ∅).card
/-- the pentagon angle at `x` -/
noncomputable def pen (x : Fin 12) : ℝ := ∑ f ∈ T.faces.filter fun f => x ∈ f ∧ Bad v T f, angFace v x f
noncomputable def badF (x : Fin 12) : ℕ := (T.faces.filter fun f => x ∈ f ∧ Bad v T f).card
noncomputable def badE (x : Fin 12) : ℕ := ((longEdges v T).filter fun e => ¬ Good v T e ∧ x ∈ e).card

variable {v T}

theorem face_eq {f f' : Finset (Fin 12)} (h : f ∈ T.faces) (h' : f' ∈ T.faces) (hs : f ⊆ f') : f = f' :=
  eq_of_subset_of_card_le hs (by rw [T.card_face _ h, T.card_face _ h'])

theorem long_card {e : Finset (Fin 12)} (h : e ∈ longEdges v T) : e.card = 2 := by
  obtain ⟨f, _, he⟩ := mem_longEdges.1 h; exact (long_sub he).2

theorem Q_filter {x : Fin 12} {f : Finset (Fin 12)} (hf : f ∈ T.faces) (hx : x ∈ f) (hG : GF v T f) :
    ((Q v T x).filter (· ⊆ f)).card = 1 := by
  obtain ⟨e, he, hfe⟩ := hG
  have hef : e ⊆ f := (long_sub (v := v) (hfe ▸ mem_singleton_self e)).1
  rw [card_eq_one]
  refine ⟨if x ∈ e then e else f, ?_⟩
  ext s
  simp only [mem_filter, Q, mem_union, endE, apexF, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩ | ⟨h1, e', h2, h3, h4, h5⟩, hs⟩
    · have : ({e} : Finset (Finset (Fin 12))) = {s} := hfe ▸ h2.2 f hf hs
      rw [singleton_inj] at this
      subst this; rw [ite_eq_left h3]
    · have := face_eq h1 hf hs
      subst this
      rw [hfe, singleton_inj] at h3
      subst h3; rw [ite_eq_right h5]
  · rintro rfl
    split_ifs with h
    · exact ⟨.inl ⟨he.1, he, h⟩, hef⟩
    · exact ⟨.inr ⟨hf, e, he, hfe, hx, h⟩, Subset.refl _⟩

theorem Q_mem {x : Fin 12} {s : Finset (Fin 12)} (hs : s ∈ Q v T x) :
    x ∈ s ∧ ∀ f ∈ T.faces, s ⊆ f → GF v T f := by
  simp only [mem_filter, Q, mem_union, endE, apexF] at hs
  rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, e', h2, h3, h4, h5⟩
  · exact ⟨h3, fun f hf h => ⟨s, h2, h2.2 f hf h⟩⟩
  · exact ⟨h4, fun f hf h => face_eq h1 hf h ▸ ⟨e', h2, h3⟩⟩

/-- the corners in `Q x` use each half quadrilateral at `x` once -/
theorem Q_sum {M : Type*} [AddCommMonoid M] (φ : Finset (Fin 12) → M) (x : Fin 12) :
    ∑ s ∈ Q v T x, ∑ f ∈ T.faces.filter (s ⊆ ·), φ f =
      ∑ f ∈ T.faces.filter fun f => x ∈ f ∧ GF v T f, φ f := by
  rw [sum_comm' (t' := T.faces.filter fun f => x ∈ f ∧ GF v T f)
    (s' := fun f => (Q v T x).filter (· ⊆ f))]
  · refine sum_congr rfl fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hf
    rw [sum_const, Q_filter h1 h2 h3, one_smul]
  · intro s f
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, h2, h3 (Q_mem h1).1, (Q_mem h1).2 f h2 h3⟩
    · rintro ⟨⟨h1, h3⟩, h2, -⟩
      exact ⟨h1, h2, h3⟩

theorem faces_split {M : Type*} [AddCommMonoid M] (φ : Finset (Fin 12) → M) (x : Fin 12) :
    ∑ f ∈ T.faces.filter (x ∈ ·), φ f = ∑ f ∈ T.faces.filter fun f => x ∈ f ∧ longSides v f = ∅, φ f +
      ∑ f ∈ T.faces.filter fun f => x ∈ f ∧ GF v T f, φ f +
      ∑ f ∈ T.faces.filter fun f => x ∈ f ∧ Bad v T f, φ f := by
  rw [← sum_filter_add_sum_filter_not (T.faces.filter (x ∈ ·)) (fun f => longSides v f = ∅),
    ← sum_filter_add_sum_filter_not ((T.faces.filter (x ∈ ·)).filter fun f => ¬ longSides v f = ∅)
      (fun f => GF v T f), ← add_assoc]
  simp only [filter_filter]
  have hG : ∀ f, GF v T f → longSides v f ≠ ∅ := by
    rintro f ⟨e, -, h⟩; rw [h]; exact (singleton_nonempty e).ne_empty
  congr 1
  · congr 1
    exact sum_congr (filter_congr fun f _ => by have := hG f; tauto) fun _ _ => rfl
  · exact sum_congr (filter_congr fun f _ => by unfold Bad; tauto) fun _ _ => rfl

theorem angle_total (hT : IsShellTri v T) (x : Fin 12) :
    tri v T x * Astar + ((Q v T x).val.map (ca v T x)).sum + pen v T x = 2 * Real.pi := by
  rw [← hT.angle_sum x, faces_split (v := v) (T := T) (fun f => angFace v x f) x,
    ← Q_sum (v := v) (T := T) (fun f => angFace v x f) x]
  congr 2
  rw [sum_congr rfl (g := fun _ => Astar) (fun f hf => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hf
    exact angFace_empty h1 h3 h2), sum_const, nsmul_eq_mul]
  rfl

/-! ### Contacts at a point -/

noncomputable def nbrC (v : Fin 12 → V3) (x : Fin 12) : Finset (Fin 12) := univ.filter (Contact v x)

theorem adj_iff_face {a b : Fin 12} : T.Adj a b ↔ a ≠ b ∧ ∃ f ∈ T.faces, ({a, b} : Finset (Fin 12)) ⊆ f := by
  unfold SphereTri.Adj
  simp only [insert_subset_iff, singleton_subset_iff]

theorem pair_longEdge {a b : Fin 12} : ({a, b} : Finset (Fin 12)) ∈ longEdges v T ↔ T.Adj a b ∧ ¬ Contact v a b := by
  rw [mem_longEdges, adj_iff_face]
  constructor
  · rintro ⟨f, hf, h⟩
    have hs := long_sub h
    have hab : a ≠ b := by rintro rfl; simp at hs
    refine ⟨⟨hab, f, hf, hs.1⟩, (pair_long hab (hs.1 (by simp)) (hs.1 (by simp))).1 h⟩
  · rintro ⟨⟨hab, f, hf, hs⟩, h⟩
    exact ⟨f, hf, (pair_long hab (hs (by simp)) (hs (by simp))).2 h⟩

theorem card_nbrC (hT : IsShellTri v T) (x : Fin 12) :
    (nbrC v x).card + ((longEdges v T).filter (x ∈ ·)).card = T.deg x := by
  rw [SphereTri.deg_eq_nb, SphereTri.nb,
    ← card_filter_add_card_filter_not (s := univ.filter (T.Adj x)) (fun u => Contact v x u)]
  congr 1
  · congr 1; ext u
    simp only [nbrC, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hT.contact_edge _ _ h.1 h.2, h⟩, fun h => h.2⟩
  · symm
    refine card_bij (fun u _ => {x, u}) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact mem_filter.2 ⟨pair_longEdge.2 hu, by simp⟩
    · intro a ha b hb h
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have : a ∈ ({x, b} : Finset (Fin 12)) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at this
      exact this.resolve_left ha.1.1.symm
    · intro e he
      obtain ⟨he, hx⟩ := mem_filter.1 he
      obtain ⟨f, hf, h⟩ := mem_longEdges.1 he
      obtain ⟨a, b, rfl, hab, -, -, -⟩ := mem_longSides.1 h
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨b, by simpa using pair_longEdge.1 he, rfl⟩
      · rw [pair_comm] at he
        exact ⟨a, by simpa using pair_longEdge.1 he, pair_comm _ _⟩

theorem card_corners (hT : IsShellTri v T) (x : Fin 12) :
    (nbrC v x).card + badE v T x = tri v T x + (Q v T x).card + badF v T x := by
  have h1 := card_nbrC hT x
  have h2 : ((longEdges v T).filter (x ∈ ·)).card = (endE v T x).card + badE v T x := by
    rw [← card_filter_add_card_filter_not (s := (longEdges v T).filter (x ∈ ·)) (fun e => Good v T e)]
    simp only [filter_filter, endE, badE, and_comm]
  have h3 : T.deg x = tri v T x + ∑ f ∈ T.faces.filter (fun f => x ∈ f ∧ GF v T f), 1 + badF v T x := by
    have := faces_split (v := v) (T := T) (fun _ => 1) x
    simp only [sum_const, smul_eq_mul, mul_one] at this ⊢
    exact this
  rw [← Q_sum (fun _ => 1) x] at h3
  have hd : Disjoint (endE v T x) (apexF v T x) := by
    rw [disjoint_left]
    intro s h h'
    have a1 := long_card (mem_filter.1 h).1
    have a2 := T.card_face _ (mem_filter.1 h').1
    omega
  have h4 : ∑ s ∈ Q v T x, ∑ f ∈ T.faces.filter (s ⊆ ·), 1 = 2 * (endE v T x).card + (apexF v T x).card := by
    unfold Q
    rw [sum_union hd, sum_congr rfl (g := fun _ => 2) (fun s hs => by
        rw [sum_const, smul_eq_mul, mul_one]; exact two_faces (mem_filter.1 hs).1),
      sum_congr rfl (s₁ := apexF v T x) (g := fun _ => 1) (fun s hs => by
        rw [sum_const, smul_eq_mul, mul_one, card_eq_one]
        refine ⟨s, ?_⟩
        ext f
        rw [mem_filter, mem_singleton]
        have := (mem_filter.1 hs).1
        exact ⟨fun h => (face_eq this h.1 h.2).symm, fun h => by rw [h]; exact ⟨this, Subset.refl _⟩⟩)]
    simp [mul_comm]
  have h5 : (Q v T x).card = (endE v T x).card + (apexF v T x).card := card_union_of_disjoint hd
  omega

theorem sum_nbrC (hT : IsShellTri v T) (h7 : (longEdges v T).card = 7) : ∑ x, (nbrC v x).card = 46 := by
  have h1 : ∑ x, ((longEdges v T).filter (x ∈ ·)).card = 14 := by
    simp_rw [card_filter]
    rw [sum_comm, sum_congr rfl (g := fun _ => 2) (fun e he => by
      rw [← card_filter, filter_mem_eq_inter, univ_inter]; exact long_card he), sum_const, h7]; rfl
  have h2 := T.sum_deg
  rw [← sum_congr rfl fun x _ => card_nbrC hT x, sum_add_distrib] at h2
  omega

/-! ### Angles of the quadrilaterals -/

theorem ca_face {x : Fin 12} {f : Finset (Fin 12)} (hf : f ∈ T.faces) : ca v T x f = angFace v x f := by
  unfold ca
  rw [show T.faces.filter (f ⊆ ·) = {f} by
    ext f'; rw [mem_filter, mem_singleton]
    exact ⟨fun h => (face_eq hf h.1 h.2).symm, fun h => by rw [h]; exact ⟨hf, Subset.refl _⟩⟩, sum_singleton]

/-- The four corners of a quadrilateral: `g(y)` at the ends of the diagonal, `g(x)` at the others. -/
theorem Good.angles (hD : Diag) (hv : IsShell v) (hT : IsShellTri v T) {e : Finset (Fin 12)} (h : Good v T e) :
    ∃ x y : ℝ, -0.172 < x ∧ x ≤ 0.207 ∧ -0.172 < y ∧ y ≤ 0.207 ∧ (1 + x) * (1 + y) = 1 ∧
      (∀ z ∈ e, ca v T z e = g y) ∧ ∀ f ∈ T.faces, e ⊆ f → ∀ z ∈ f, z ∉ e → ca v T z f = g x := by
  obtain ⟨f₁, f₂, h12, hff⟩ := card_eq_two.1 (two_faces h.1)
  have m1 : f₁ ∈ T.faces.filter (e ⊆ ·) := hff ▸ by simp
  have m2 : f₂ ∈ T.faces.filter (e ⊆ ·) := hff ▸ by simp
  rw [mem_filter] at m1 m2
  obtain ⟨a, b, c, rfl, rfl, hab, hac, hbc⟩ := face_one m1.1 (h.2 _ m1.1 m1.2)
  have third : ∀ f ∈ T.faces, ({a, b} : Finset (Fin 12)) ⊆ f → ∃ d, f = {a, b, d} ∧ Contact v a d ∧ Contact v b d := by
    intro f hf hs
    obtain ⟨a', b', d, rfl, e', hab', h1, h2⟩ := face_one hf (h.2 _ hf hs)
    refine ⟨d, ?_, ?_, ?_⟩
    · have u : ∀ p q : Fin 12, ({p, q, d} : Finset (Fin 12)) = {p, q} ∪ {d} := fun p q => by
        ext; simp [or_assoc]
      rw [u, u, e']
    · have ha : a ∈ ({a', b'} : Finset (Fin 12)) := e' ▸ by simp
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    · have ha : b ∈ ({a', b'} : Finset (Fin 12)) := e' ▸ by simp
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
  obtain ⟨d, rfl, had, hbd⟩ := third f₂ m2.1 m2.2
  have hcd : c ≠ d := by rintro rfl; exact h12 rfl
  have h0 := hD v T hv hT a b c d hab hcd m1.1 m2.1 hac hbc had hbd
  have h1 : ⟪v a, v b⟫ ≤ 0.207 := (hv.gap a b hab).resolve_left fun h' =>
    (pair_longEdge.1 h.1).2 ⟨hab, h'⟩
  set x := ⟪v a, v b⟫ with hx
  have hx' : ⟪v b, v a⟫ = x := real_inner_comm _ _
  have hy : (1 + x) * (1 + (1 / (1 + x) - 1)) = 1 := by field_simp; ring
  have half : ∀ w, Contact v a w → Contact v b w → angFace v a {a, b, w} = angX x (1 / 2) (1 / 2) ∧
      angFace v b {a, b, w} = angX x (1 / 2) (1 / 2) ∧ angFace v w {a, b, w} = g x := by
    intro w h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [angFace_corner hab h2.1 h1.1, h1.2, h2.2]
    · rw [insert_comm, angFace_corner hab.symm h1.1 h2.1, h1.2, h2.2, hx']
    · rw [show ({a, b, w} : Finset (Fin 12)) = {w, a, b} by ext; simp; tauto,
        angFace_corner h1.1.symm hab h2.1.symm, h1.symm.2, h2.symm.2]; rfl
  refine ⟨x, 1 / (1 + x) - 1, by linarith, h1, ?_, ?_, hy, ?_, ?_⟩
  · have : 1 / 1.207 ≤ 1 / (1 + x) := one_div_le_one_div_of_le (by linarith) (by linarith)
    norm_num at this ⊢; linarith
  · have : 1 / (1 + x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · intro z hz
    rw [← two_ends h0 (by linarith)]
    unfold ca
    rw [hff, sum_pair h12]
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [(half c hac hbc).1, (half d had hbd).1]; ring
    · rw [(half c hac hbc).2.1, (half d had hbd).2.1]; ring
  · intro f hf hs z hz hze
    obtain ⟨w, rfl, h1, h2⟩ := third f hf hs
    rw [ca_face hf]
    simp only [mem_insert, mem_singleton] at hz hze
    obtain rfl : z = w := by tauto
    exact (half z h1 h2).2.2

/-- The regions, as the count uses them, for any list of quadrilaterals and at most one pentagon. -/
theorem regions (hD : Diag) (hr : QuadRange) (hadj : QuadAdj) (hv : IsShell v) (hT : IsShellTri v T)
    (h7 : (longEdges v T).card = 7) {P : Finset (Fin 12)}
    (hP : ∀ x, badF v T x = badE v T x + if x ∈ P then 1 else 0) (hP' : ∀ x, x ∉ P → badF v T x = 0) :
    Regions (Contact v) P (tri v T) (fun x => (Q v T x).val.map (ca v T x)) (pen v T) := by
  have hc : ∀ x, (nbrC v x).card = tri v T x + (Q v T x).card + if x ∈ P then 1 else 0 := fun x => by
    have := card_corners hT x; have := hP x; omega
  have hcard : ∀ x, Multiset.card ((Q v T x).val.map (ca v T x)) = (Q v T x).card := fun x =>
    Multiset.card_map _ _
  have empt : ∀ x, x ∉ P → ∀ f ∈ T.faces, x ∈ f → ¬ Bad v T f := fun x hx f hf hxf hb => by
    have := card_eq_zero.1 (hP' x hx)
    exact absurd (this ▸ mem_filter.2 ⟨hf, hxf, hb⟩ : f ∈ (∅ : Finset _)) (notMem_empty _)
  refine ⟨fun _ _ h => h.symm, fun _ h => h.1 rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← angle_total hT x]
    congr 1
    split_ifs with h
    · rfl
    · have := card_eq_zero.1 (hP' x h)
      unfold pen; rw [this, sum_empty]
  · intro x θ hθ
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hθ
    have hs : s ∈ Q v T x := hs
    simp only [mem_filter, Q, mem_union, endE, apexF] at hs
    rcases hs with ⟨-, h2, h3⟩ | ⟨h1, e, h2, h3, h4, h5⟩
    · obtain ⟨a, b, a1, a2, b1, b2, -, ha, -⟩ := h2.angles hD hv hT
      rw [ha x h3]; exact hr b b1.le b2
    · obtain ⟨a, b, a1, a2, b1, b2, -, -, ha⟩ := h2.angles hD hv hT
      rw [ha s h1 (long_sub (v := v) (h3 ▸ mem_singleton_self e)).1 x h4 h5]; exact hr a a1.le a2
  · intro x
    exact ⟨nbrC v x, fun u => by simp [nbrC], by rw [hcard]; exact hc x⟩
  · rw [← sum_nbrC hT h7]
    exact sum_congr rfl fun x _ => by rw [hcard, hc x]
  · intro x u hxu hxP ht
    obtain ⟨-, f, hf, hs⟩ := adj_iff_face.1 (hT.contact_edge x u hxu.1 hxu.2)
    obtain ⟨f₁, f₂, h12, hff⟩ := card_eq_two.1 (T.edge_two f hf {x, u} hs (card_pair hxu.1))
    -- on either side of the contact `x u` there is a quadrilateral
    have side : ∀ f ∈ T.faces, ({x, u} : Finset (Fin 12)) ⊆ f → ∃ s s' : Finset (Fin 12), s ∈ Q v T x ∧
        s' ∈ Q v T u ∧ s' ⊆ f ∧ (∃ z ∈ s', z ∉ ({x, u} : Finset (Fin 12))) ∧
        ca v T x s + ca v T u s' ≤ 2 * Bs := by
      intro f hf hs
      have hxf : x ∈ f := hs (by simp)
      have huf : u ∈ f := hs (by simp)
      have hne : longSides v f ≠ ∅ := fun h0 => by
        have := card_eq_zero.1 ht
        exact absurd (this ▸ mem_filter.2 ⟨hf, hxf, h0⟩ : f ∈ (∅ : Finset _)) (notMem_empty _)
      obtain ⟨e, he, hfe⟩ : GF v T f := by
        by_contra hcon; exact empt x hxP f hf hxf ⟨hne, hcon⟩
      have hef := long_sub (v := v) (hfe ▸ mem_singleton_self e : e ∈ longSides v f)
      have hexu : e ≠ {x, u} := by
        rintro rfl; exact (pair_longEdge.1 he.1).2 hxu
      obtain ⟨z, hze, hz⟩ : ∃ z ∈ e, z ∉ ({x, u} : Finset (Fin 12)) := by
        by_contra hcon
        push Not at hcon
        exact hexu (eq_of_subset_of_card_le hcon (by rw [hef.2, card_pair hxu.1]))
      obtain ⟨a, b, a1, a2, b1, b2, hab, h1, h2⟩ := he.angles hD hv hT
      have hle := hadj a b a1 a2 b1 b2 hab
      have hsq := sq_nonneg a
      have hz' := hz
      simp only [mem_insert, mem_singleton, not_or] at hz'
      by_cases hxe : x ∈ e
      · have hue : u ∉ e := fun hue => hexu (eq_of_subset_of_card_le (s := {x, u}) (by
          simp [insert_subset_iff, hxe, hue]) (by rw [hef.2, card_pair hxu.1])).symm
        refine ⟨e, f, mem_union_left _ (mem_filter.2 ⟨he.1, he, hxe⟩),
          mem_union_right _ (mem_filter.2 ⟨hf, e, he, hfe, huf, hue⟩), Subset.refl _, ⟨z, hef.1 hze, hz⟩, ?_⟩
        rw [h1 x hxe, h2 f hf hef.1 u huf hue]; linarith
      · have hue : u ∈ e := by
          by_contra hue
          have : e ⊆ f \ {x, u} := fun w hw => mem_sdiff.2 ⟨hef.1 hw, by
            simp only [mem_insert, mem_singleton]; rintro (rfl | rfl); exacts [hxe hw, hue hw]⟩
          have := card_le_card this
          rw [card_sdiff_of_subset hs, T.card_face f hf, card_pair hxu.1, hef.2] at this
          omega
        refine ⟨f, e, mem_union_right _ (mem_filter.2 ⟨hf, e, he, hfe, hxf, hxe⟩),
          mem_union_left _ (mem_filter.2 ⟨he.1, he, hue⟩), hef.1, ⟨z, hze, hz⟩, ?_⟩
        rw [h1 u hue, h2 f hf hef.1 x hxf hxe]; linarith
    have m1 : f₁ ∈ T.faces.filter (({x, u} : Finset (Fin 12)) ⊆ ·) := hff ▸ by simp
    have m2 : f₂ ∈ T.faces.filter (({x, u} : Finset (Fin 12)) ⊆ ·) := hff ▸ by simp
    rw [mem_filter] at m1 m2
    obtain ⟨s₁, s₁', a1, a2, a3, ⟨z, hz, hz'⟩, a5⟩ := side f₁ m1.1 m1.2
    obtain ⟨s₂, s₂', b1, b2, b3, -, b5⟩ := side f₂ m2.1 m2.2
    have hne : s₁' ≠ s₂' := by
      rintro rfl
      apply h12
      have sub : ∀ f ∈ T.faces, ({x, u} : Finset (Fin 12)) ⊆ f → s₁' ⊆ f → insert z {x, u} = f := by
        intro f hf h1 h2
        refine eq_of_subset_of_card_le (insert_subset (h2 hz) h1) ?_
        rw [T.card_face f hf, card_insert_of_notMem hz', card_pair hxu.1]
      rw [← sub f₁ m1.1 m1.2 a3, ← sub f₂ m2.1 m2.2 b3]
    refine ⟨ca v T x s₁, ca v T x s₂, ca v T u s₁', ca v T u s₂', ?_, Multiset.mem_map_of_mem _ a1,
      Multiset.mem_map_of_mem _ b1, a5, b5⟩
    have : ({s₁', s₂'} : Finset (Finset (Fin 12))).val ≤ (Q v T u).val :=
      val_le_iff.2 (by simp [insert_subset_iff, a2, b2])
    have := Multiset.map_le_map (f := ca v T u) this
    rwa [insert_val_of_notMem (by simpa using hne), singleton_val, Multiset.map_cons, Multiset.map_singleton] at this

end Shell
end KeplerHand
