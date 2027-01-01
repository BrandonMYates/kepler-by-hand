module

public import KeplerHand.Graph.Sides
public import KeplerHand.Contracts.Disk

/-! `EulerSides` (Contracts/Disk.lean): for a set `S` of vertices of a `SphereTri`,
`r - t + φ = c(S) + 1 - c(Sᶜ)`. The cycles inside `S` are the boundaries of the sets of faces
that are constant around each component of the complement. -/

@[expose] public section

open Classical
namespace KeplerHand
namespace SphereTri

/-- Functions constant along the edges of a graph: one value for each component. -/
theorem finrank_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Submodule (ZMod 2) (V → ZMod 2)) (hK : ∀ φ, φ ∈ K ↔ ∀ a b, G.Adj a b → φ a = φ b) :
    Module.finrank (ZMod 2) K = Nat.card G.ConnectedComponent := by
  let L : (G.ConnectedComponent → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) G.connectedComponentMk
  have hL : ∀ y v, L y v = y (G.connectedComponentMk v) := fun _ _ => rfl
  have inj : Function.Injective L := by
    intro y y' h; funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact congrFun h v
  have hr : LinearMap.range L = K := by
    ext φ; rw [hK, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩ a b h
      rw [hL, hL, SimpleGraph.ConnectedComponent.sound h.reachable]
    · intro h
      have hw : ∀ (a b : V) (p : G.Walk a b), φ a = φ b := by
        intro a b p
        induction p with
        | nil => rfl
        | cons h' _ ih => exact (h _ _ h').trans ih
      refine ⟨fun c => c.lift φ fun a b p _ => hw a b p, funext fun v => ?_⟩
      rw [hL]; rfl
  rw [← hr, LinearMap.finrank_range_of_inj inj, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

variable {n : ℕ} {T : SphereTri n}

theorem adj_edge {a b : Fin n} (h : T.Adj a b) : ({a, b} : Finset (Fin n)) ∈ T.edges := by
  obtain ⟨hne, f, hf, h1, h2⟩ := h
  refine mem_edges.2 ⟨Finset.card_pair hne, f, hf, ?_⟩
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption
theorem edge_adj {e : Finset (Fin n)} (he : e ∈ T.edges) : ∃ a b, T.Adj a b ∧ e = {a, b} := by
  obtain ⟨h2, f, hf, hs⟩ := mem_edges.1 he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  exact ⟨a, b, ⟨hab, f, hf, hs (by simp), hs (by simp)⟩, rfl⟩

/-- the value of `M₂ w` at an edge, from its two faces -/
theorem M₂_edge (e : T.edges) : ∃ f g : T.faces, (∀ h : T.faces, e.1 ⊆ h.1 → h = f ∨ h = g) ∧
    e.1 ⊆ f.1 ∧ e.1 ⊆ g.1 ∧ ∀ w : T.faces → ZMod 2, T.M₂.mulVec w e = w f + w g := by
  obtain ⟨f, g, hfg, hS⟩ := Finset.card_eq_two.1 (edge_faces e.2)
  have hf : f ∈ T.faces.filter (e.1 ⊆ ·) := by rw [hS]; simp
  have hg : g ∈ T.faces.filter (e.1 ⊆ ·) := by rw [hS]; simp
  obtain ⟨hf, hf'⟩ := Finset.mem_filter.1 hf
  obtain ⟨hg, hg'⟩ := Finset.mem_filter.1 hg
  have hall : ∀ h : T.faces, e.1 ⊆ h.1 ↔ h = ⟨f, hf⟩ ∨ h = ⟨g, hg⟩ := by
    intro h
    have : h.1 ∈ T.faces.filter (e.1 ⊆ ·) ↔ h.1 ∈ ({f, g} : Finset _) := by rw [hS]
    simpa [Subtype.ext_iff] using this
  refine ⟨⟨f, hf⟩, ⟨g, hg⟩, fun h => (hall h).1, hf', hg', fun w => ?_⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [M₂, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun h : T.faces => e.1 ⊆ h.1) = {⟨f, hf⟩, ⟨g, hg⟩} := by
    ext h; simp [hall h]
  rw [this, Finset.sum_pair (by simpa using hfg)]

theorem z2_add {x y : ZMod 2} : x + y = 0 ↔ x = y := by revert x y; decide

/-- A vector whose boundary misses the edges at `v` is constant on the faces at `v`. -/
theorem const_at {w : T.faces → ZMod 2} {v : Fin n}
    (hw : ∀ e : T.edges, v ∈ e.1 → T.M₂.mulVec w e = 0) (f g : T.faces) (hf : v ∈ f.1)
    (hg : v ∈ g.1) : w g = w f := by
  let G := T.faces.filter fun h => ∃ h' : h ∈ T.faces, w ⟨h, h'⟩ = w f
  have hG : ∀ h : T.faces, h.1 ∈ G ↔ w h = w f := by
    intro h; simp only [G, Finset.mem_filter]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h' => ⟨h.2, h.2, h'⟩⟩
  refine (hG g).1 (T.faces_at_mem ?_ ((hG f).2 rfl) f.2 hf g.1 g.2 hg)
  intro k hk a ha hav hvk m hm hvm ham
  have hkT := (Finset.mem_filter.1 hk).1
  have hadj : T.Adj v a := ⟨hav.symm, k, hkT, hvk, ha⟩
  obtain ⟨p, q, h1, -, -, h4⟩ := M₂_edge ⟨_, adj_edge hadj⟩
  have h5 := hw ⟨_, adj_edge hadj⟩ (by simp)
  rw [h4, z2_add] at h5
  have hs : ∀ k : Finset (Fin n), v ∈ k → a ∈ k → ({v, a} : Finset (Fin n)) ⊆ k := by
    intro k h1 h2 x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have e1 := h1 ⟨k, hkT⟩ (hs k hvk ha)
  have e2 := h1 ⟨m, hm⟩ (hs m hvm ham)
  have e3 := (hG ⟨k, hkT⟩).1 hk
  refine (hG ⟨m, hm⟩).2 ?_
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1] at e3 <;> rw [e2]
  · exact e3
  · rw [← h5]; exact e3
  · rw [h5]; exact e3
  · exact e3

variable (T) (S : Finset (Fin n))
/-- the edges inside `S` -/
abbrev ES := {e : T.edges // e.1 ⊆ S}
abbrev Comp := (T.graph.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n))).ConnectedComponent
abbrev FS := {f : T.faces // f.1 ⊆ S}
/-- vertices of `S` by edges in `S` -/
def N : Matrix S (ES T S) (ZMod 2) := fun v e => if v.1 ∈ e.1.1 then 1 else 0
variable {T S}

theorem exists_outside {f : T.faces} (h : ¬ f.1 ⊆ S) : ∃ v ∈ f.1, v ∈ ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
  obtain ⟨v, h1, h2⟩ := Finset.not_subset.1 h
  exact ⟨v, h1, by simpa using h2⟩

/-- the component of the complement met by a face -/
noncomputable def cmp (f : T.faces) (h : ¬ f.1 ⊆ S) : Comp T S :=
  SimpleGraph.connectedComponentMk _ ⟨_, (exists_outside h).choose_spec.2⟩
theorem cmp_eq (f : T.faces) (h : ¬ f.1 ⊆ S) {v : Fin n} (hv : v ∈ f.1)
    (hvS : v ∈ ((Sᶜ : Finset (Fin n)) : Set (Fin n))) :
    cmp f h = SimpleGraph.connectedComponentMk _ ⟨v, hvS⟩ := by
  unfold cmp
  have h1 := (exists_outside h).choose_spec.1
  have h2 := (exists_outside h).choose_spec.2
  by_cases e : (exists_outside h).choose = v
  · congr 1; exact Subtype.ext e
  · exact SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (show T.Adj _ _ from ⟨e, f.1, f.2, h1, hv⟩))

/-- a value for each component of the complement and each face inside `S` -/
noncomputable def L : ((Comp T S ⊕ FS T S) → ZMod 2) →ₗ[ZMod 2] (T.faces → ZMod 2) where
  toFun y f := if h : f.1 ⊆ S then y (.inr ⟨f, h⟩) else y (.inl (cmp f h))
  map_add' y y' := by funext f; simp only [Pi.add_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
  map_smul' c y := by funext f; simp only [Pi.add_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
theorem L_in (y) (f : T.faces) (h : f.1 ⊆ S) : L (S := S) y f = y (.inr ⟨f, h⟩) := dite_eq_left h
theorem L_out (y) (f : T.faces) {v : Fin n} (hv : v ∈ f.1)
    (hvS : v ∈ ((Sᶜ : Finset (Fin n)) : Set (Fin n))) :
    L (S := S) y f = y (.inl (SimpleGraph.connectedComponentMk _ ⟨v, hvS⟩)) := by
  have h : ¬ f.1 ⊆ S := fun h => by have := h hv; simp at hvS; exact hvS this
  rw [← cmp_eq f h hv hvS]; exact dite_eq_right h

theorem M₂_L_out (y) (e : T.edges) (he : ¬ e.1 ⊆ S) : T.M₂.mulVec (L (S := S) y) e = 0 := by
  obtain ⟨v, h1, h2⟩ := Finset.not_subset.1 he
  have hvS : v ∈ ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by simpa using h2
  obtain ⟨f, g, -, hf, hg, h⟩ := M₂_edge e
  rw [h, z2_add, L_out y f (hf h1) hvS, L_out y g (hg h1) hvS]

/-- boundary, read on the edges inside `S` -/
noncomputable def D : ((Comp T S ⊕ FS T S) → ZMod 2) →ₗ[ZMod 2] (ES T S → ZMod 2) :=
  (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : ES T S → T.edges)) ∘ₗ T.M₂.mulVecLin ∘ₗ L
theorem D_apply (y) (e : ES T S) : D (S := S) y e = T.M₂.mulVec (L y) e.1 := rfl

/-- extension of an edge vector by zero -/
theorem M₁_ext (z : T.edges → ZMod 2) (hz : ∀ e, ¬ e.1 ⊆ S → z e = 0) (v : Fin n) :
    T.M₁.mulVec z v = if hv : v ∈ S then (N T S).mulVec (fun e => z e.1) ⟨v, hv⟩ else 0 := by
  have e1 : T.M₁.mulVec z v = ∑ e : ES T S, (if v ∈ e.1.1 then 1 else 0) * z e.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun e : T.edges => e.1 ⊆ S) (by simp)
      (fun e : T.edges => (if v ∈ e.1 then 1 else 0) * z e), Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.1 ⊆ S
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, hz e h, mul_zero]
  rw [e1]
  split_ifs with hv
  · rfl
  · refine Finset.sum_eq_zero fun e _ => ?_
    rw [ite_eq_right (fun h => hv (e.2 h)), zero_mul]

theorem range_D : LinearMap.range (D (T := T) (S := S)) = LinearMap.ker (N T S).mulVecLin := by
  ext z; rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    ext v
    have h1 := M₁_ext (S := S) (T.M₂.mulVec (L y)) (M₂_L_out y) v.1
    rw [dite_eq_left v.2, Matrix.mulVec_mulVec, M₁_mul_M₂, Matrix.zero_mulVec] at h1
    exact h1.symm
  · intro hz
    let z' : T.edges → ZMod 2 := fun e => if h : e.1 ⊆ S then z ⟨e, h⟩ else 0
    have hz' : (fun e : ES T S => z' e.1) = z := funext fun e => dite_eq_left e.2
    have hk : z' ∈ LinearMap.ker T.M₁.mulVecLin := by
      rw [LinearMap.mem_ker]; ext v
      rw [Matrix.mulVecLin_apply, M₁_ext (S := S) z' (fun e he => dite_eq_right he), hz']
      split_ifs with hv
      · exact congrFun hz ⟨v, hv⟩
      · rfl
    rw [← range_eq_ker] at hk
    obtain ⟨w, hw⟩ := hk
    have hw' : ∀ e, T.M₂.mulVec w e = z' e := fun e => congrFun hw e
    have hc : ∀ v ∈ ((Sᶜ : Finset (Fin n)) : Set (Fin n)), ∀ f g : T.faces, v ∈ f.1 → v ∈ g.1 →
        w f = w g := by
      intro v hv f g h1 h2
      refine const_at (fun e he => ?_) g f h2 h1
      rw [hw']; refine dite_eq_right fun h => ?_
      have := h he; simp at hv; exact hv this
    have hf : ∀ v : Fin n, ∃ f : T.faces, v ∈ f.1 := fun v => by
      obtain ⟨a, b, -, -, -, h⟩ := T.exists_face v
      exact ⟨⟨_, h⟩, by simp⟩
    choose φ hφ using hf
    have hwalk : ∀ (a b : ((Sᶜ : Finset (Fin n)) : Set (Fin n)))
        (p : (T.graph.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n))).Walk a b),
        w (φ a) = w (φ b) := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons a b c h _ ih =>
        refine Eq.trans ?_ ih
        obtain ⟨-, f, hf, h1, h2⟩ : T.Adj a.1 b.1 := h
        exact (hc a a.2 _ ⟨f, hf⟩ (hφ a) h1).trans (hc b b.2 _ _ h2 (hφ b))
    refine ⟨Sum.elim (fun c => c.lift (fun v => w (φ v.1)) fun a b p _ => hwalk a b p)
      (fun f => w f.1), ?_⟩
    have hL : L (S := S) (Sum.elim (fun c => c.lift (fun v => w (φ v.1)) fun a b p _ => hwalk a b p)
        (fun f => w f.1)) = w := by
      funext f
      by_cases h : f.1 ⊆ S
      · rw [L_in _ f h]; rfl
      · obtain ⟨v, h1, h2⟩ := exists_outside h
        rw [L_out _ f h1 h2]
        exact hc v h2 _ _ (hφ v) h1
    funext e
    rw [D_apply, hL, hw', ← hz']

theorem finrank_ker_D (hS : Sᶜ.Nonempty) :
    Module.finrank (ZMod 2) (LinearMap.ker (D (T := T) (S := S))) = 1 := by
  have hone : (fun _ => 1 : (Comp T S ⊕ FS T S) → ZMod 2) ∈ LinearMap.ker (D (T := T) (S := S)) := by
    rw [LinearMap.mem_ker]; funext e
    rw [D_apply]
    obtain ⟨f, g, -, -, -, h⟩ := M₂_edge e.1
    have : L (S := S) (fun _ => 1 : (Comp T S ⊕ FS T S) → ZMod 2) = fun _ => 1 := by
      funext f; simp only [L, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
    rw [h, this]; rfl
  refine finrank_eq_one (⟨_, hone⟩ : LinearMap.ker (D (T := T) (S := S))) ?_ ?_
  · intro h
    obtain ⟨v, hv⟩ := hS
    have h1 := congrFun (congrArg Subtype.val h)
      (.inl (SimpleGraph.connectedComponentMk _ ⟨v, by simpa using hv⟩))
    exact one_ne_zero (α := ZMod 2) h1
  · rintro ⟨y, hy⟩
    rw [LinearMap.mem_ker] at hy
    have h0 : ∀ e, T.M₂.mulVec (L (S := S) y) e = 0 := by
      intro e
      by_cases h : e.1 ⊆ S
      · exact congrFun hy ⟨e, h⟩
      · exact M₂_L_out y e h
    have hc : ∀ f g : T.faces, L (S := S) y f = L y g := by
      intro f g
      have h1 : ∀ v, ∀ f g : T.faces, v ∈ f.1 → v ∈ g.1 → L (S := S) y f = L y g :=
        fun v f g h1 h2 => const_at (fun e _ => h0 e) g f h2 h1
      have hf : ∀ v : Fin n, ∃ f : T.faces, v ∈ f.1 := fun v => by
        obtain ⟨a, b, -, -, -, h⟩ := T.exists_face v
        exact ⟨⟨_, h⟩, by simp⟩
      choose φ hφ using hf
      have h2 := const_of_adj (T := T) (fun v => L (S := S) y (φ v)) fun k hk a ha b hb _ =>
        (h1 a _ ⟨k, hk⟩ (hφ a) ha).trans (h1 b _ _ hb (hφ b))
      have ne : ∀ f : T.faces, ∃ v, v ∈ f.1 := fun f =>
        Finset.card_pos.1 (by rw [T.card_face _ f.2]; norm_num)
      obtain ⟨a, ha⟩ := ne f
      obtain ⟨b, hb⟩ := ne g
      exact (h1 a _ _ ha (hφ a)).trans ((h2 a b).trans (h1 b _ _ (hφ b) hb))
    obtain ⟨v₀, -⟩ := hS
    obtain ⟨a₀, b₀, -, -, -, hf₀⟩ := T.exists_face v₀
    refine ⟨L (S := S) y ⟨_, hf₀⟩, Subtype.ext (funext fun i => ?_)⟩
    have : L (S := S) y ⟨_, hf₀⟩ = y i := by
      rcases i with c | f
      · induction c using SimpleGraph.ConnectedComponent.ind with
        | h v =>
          obtain ⟨a, b, -, -, -, h⟩ := T.exists_face v.1
          rw [← L_out y ⟨_, h⟩ (v := v.1) (by simp) v.2]; exact hc _ _
      · rw [← L_in y f.1 f.2]; exact hc _ _
    show L (S := S) y ⟨_, hf₀⟩ * 1 = y i
    rw [mul_one, this]

theorem finrank_ker_NT :
    Module.finrank (ZMod 2) (LinearMap.ker (N T S).transpose.mulVecLin) = T.comps S := by
  refine finrank_const (T.graph.induce (S : Set (Fin n))) _ fun φ => ?_
  have key : ∀ (e : ES T S) (a b : S), a ≠ b → e.1.1 = {a.1, b.1} →
      (N T S).transpose.mulVec φ e = φ a + φ b := by
    intro e a b hab he
    rw [← Finset.sum_pair (f := φ) hab]
    calc (N T S).transpose.mulVec φ e = ∑ v : S, (if v.1 ∈ e.1.1 then 1 else 0) * φ v := rfl
      _ = ∑ v ∈ Finset.univ.filter (fun v : S => v.1 ∈ e.1.1), φ v := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      _ = _ := Finset.sum_congr (by
        ext v
        rw [Finset.mem_filter, he, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
        exact and_iff_right (Finset.mem_univ v)) fun _ _ => rfl
  rw [LinearMap.mem_ker]
  constructor
  · intro h a b hab
    have hab : T.Adj a.1 b.1 := hab
    have h1 := congrFun h ⟨⟨_, adj_edge hab⟩, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [a.2, b.2]⟩
    rw [Matrix.mulVecLin_apply, key _ a b (fun h => hab.1 (congrArg _ h)) rfl] at h1
    exact z2_add.1 h1
  · intro h; funext e
    obtain ⟨a, b, hab, he⟩ := edge_adj e.1.2
    have ha : a ∈ S := e.2 (by rw [he]; simp)
    have hb : b ∈ S := e.2 (by rw [he]; simp)
    rw [Matrix.mulVecLin_apply, key e ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab.1 (congrArg Subtype.val h)) he]
    exact z2_add.2 (h ⟨a, ha⟩ ⟨b, hb⟩ hab)

theorem card_ES : Fintype.card (ES T S) = T.edgesIn S := by
  rw [Fintype.card_subtype, ← Finset.card_image_of_injective _ Subtype.val_injective]
  unfold edgesIn
  congr 1; ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists,
    exists_and_left, exists_prop, exists_eq_right_right, Finset.mem_powersetCard,
    mem_edges]
  tauto
theorem card_FS : Fintype.card (FS T S) = T.facesMeet S 3 := by
  rw [Fintype.card_subtype, ← Finset.card_image_of_injective _ Subtype.val_injective]
  unfold facesMeet
  congr 1; ext f
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists,
    exists_and_left, exists_prop, exists_eq_right_right]
  have key : f ∈ T.faces → (f ⊆ S ↔ (f ∩ S).card = 3) := by
    intro hf
    constructor
    · intro h; rw [Finset.inter_eq_left.2 h, T.card_face f hf]
    · intro h
      exact Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [h, T.card_face f hf]))
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, (key h2).1 h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨(key h1).2 h2, h1⟩

end SphereTri

open SphereTri in
theorem eulerSides : EulerSides := by
  intro n T S _ hS
  have a1 := (D (T := T) (S := S)).finrank_range_add_finrank_ker
  have a2 := (N T S).mulVecLin.finrank_range_add_finrank_ker
  have a3 := (N T S).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [range_D, finrank_ker_D hS] at a1
  rw [finrank_ker_NT, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose] at a3
  rw [Matrix.finrank_range_mulVecLin] at a2
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, card_ES, card_FS,
    Fintype.card_coe] at a1 a2 a3
  have a4 : Fintype.card (Comp T S) = T.comps Sᶜ := by
    unfold comps; rw [Nat.card_eq_fintype_card]
  omega
end KeplerHand
