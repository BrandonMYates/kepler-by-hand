module

public import KeplerHand.Graph.FourCycles
public import KeplerHand.Graph.Euler
public import KeplerHand.Graph.Rim

/-! Section 2.9, "Disks", as printed: a simple cycle `c` of length `b` in a triangulated sphere has
two sides (`two_disks`); each side is a disk, that is Euler's formula with characteristic one holds
in it (`disk_euler`); it has `3r+b-3` edges apart from the boundary (`disk_edges`); and (A1),
`t = 2r-b+3+f-δ+η`, with `f` the number of chords on that side (`A1`). Curves are not used: a side is
a set `W` of faces whose boundary edges are the edges of the cycle. -/

@[expose] public section

open scoped BigOperators
open Classical
namespace KeplerHand.SphereTri
variable {n : ℕ} {T : SphereTri n} {b : ℕ} [NeZero b] {c : ZMod b → Fin n}
  {W : Finset (Finset (Fin n))}

/-! ### Cycles and their sides -/

variable (T) in
/-- `c` is a simple cycle of length `b` -/
structure DiskCyc (c : ZMod b → Fin n) : Prop where
  three : 3 ≤ b
  inj : Function.Injective c
  adj : ∀ i, T.Adj (c i) (c (i + 1))

/-- the edges of the cycle -/
noncomputable def cycE (c : ZMod b → Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.image fun i => {c i, c (i + 1)}
/-- the vertices of the cycle -/
noncomputable def cycV (c : ZMod b → Fin n) : Finset (Fin n) := Finset.univ.image c

theorem mem_cycV {v : Fin n} : v ∈ cycV c ↔ ∃ i, c i = v := by simp [cycV]
theorem mem_cycE {e : Finset (Fin n)} : e ∈ cycE c ↔ ∃ i, {c i, c (i + 1)} = e := by simp [cycE]

omit [NeZero b] in
theorem DiskCyc.two_ne (h : T.DiskCyc c) : (2 : ZMod b) ≠ 0 := by
  intro h2
  have h3 := h.three
  have : ((2 : ℕ) : ZMod b) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega
omit [NeZero b] in
theorem DiskCyc.one_ne (h : T.DiskCyc c) : (1 : ZMod b) ≠ 0 := by
  intro h1; apply h.two_ne; rw [← one_add_one_eq_two, h1, add_zero]

theorem DiskCyc.edge_inj (h : T.DiskCyc c) :
    Function.Injective fun i => ({c i, c (i + 1)} : Finset (Fin n)) := by
  intro i j hij
  have hij : ({c i, c (i + 1)} : Finset (Fin n)) = {c j, c (j + 1)} := hij
  have h1 : c i ∈ ({c j, c (j + 1)} : Finset (Fin n)) := by rw [← hij]; simp
  have h2 : c (i + 1) ∈ ({c j, c (j + 1)} : Finset (Fin n)) := by rw [← hij]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, h.inj.eq_iff] at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exfalso; apply h.two_ne
      have : j + (1 + 1) = j := by rw [← add_assoc, ← h1, h2]
      rw [← one_add_one_eq_two]; simpa using this
    · exact add_right_cancel h2

theorem DiskCyc.card_E (h : T.DiskCyc c) : (cycE c).card = b := by
  rw [cycE, Finset.card_image_of_injective _ h.edge_inj, Finset.card_univ, ZMod.card]
theorem DiskCyc.card_V (h : T.DiskCyc c) : (cycV c).card = b := by
  rw [cycV, Finset.card_image_of_injective _ h.inj, Finset.card_univ, ZMod.card]
theorem DiskCyc.sub_edges (h : T.DiskCyc c) : cycE c ⊆ T.edges := by
  intro e he; obtain ⟨i, rfl⟩ := mem_cycE.1 he; exact adj_edge (h.adj i)

/-- the two cycle edges at `c j` -/
theorem DiskCyc.at_vertex (h : T.DiskCyc c) (j : ZMod b) {e : Finset (Fin n)} (he : e ∈ cycE c)
    (hj : c j ∈ e) : e = {c (j - 1), c j} ∨ e = {c j, c (j + 1)} := by
  obtain ⟨i, rfl⟩ := mem_cycE.1 he
  simp only [Finset.mem_insert, Finset.mem_singleton, h.inj.eq_iff] at hj
  rcases hj with rfl | rfl
  · exact .inr rfl
  · left; rw [add_sub_cancel_right]
theorem DiskCyc.prev_mem (_ : T.DiskCyc c) (j : ZMod b) : ({c (j - 1), c j} : Finset (Fin n)) ∈ cycE c :=
  mem_cycE.2 ⟨j - 1, by rw [sub_add_cancel]⟩

theorem DiskCyc.even (h : T.DiskCyc c) (v : Fin n) : Even ((cycE c).filter (v ∈ ·)).card := by
  by_cases hv : ∃ j, c j = v
  · obtain ⟨j, rfl⟩ := hv
    have : (cycE c).filter (c j ∈ ·) = {{c (j - 1), c j}, {c j, c (j + 1)}} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact h.at_vertex j h1 h2
      · rintro (rfl | rfl)
        · exact ⟨h.prev_mem j, by simp⟩
        · exact ⟨mem_cycE.2 ⟨j, rfl⟩, by simp⟩
    rw [this, Finset.card_pair]
    · exact even_two
    · intro e
      have := h.edge_inj (a₁ := j - 1) (a₂ := j) (by simpa using e)
      exact h.one_ne (by simpa using this)
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he hve => ?_)]
    · exact Even.zero
    · obtain ⟨i, rfl⟩ := mem_cycE.1 he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with e | e <;> exact hv ⟨_, e.symm⟩

variable (T) in
/-- `W` is one side of the cycle `c`: the edges with just one of their two faces in `W` are the
edges of the cycle -/
structure IsDisk (c : ZMod b → Fin n) (W : Finset (Finset (Fin n))) : Prop where
  sub : W ⊆ T.faces
  bd : ∀ e ∈ T.edges, e ∈ cycE c ↔ (W.filter (e ⊆ ·)).card = 1

theorem count_compl (hW : W ⊆ T.faces) {e : Finset (Fin n)} (he : e ∈ T.edges) :
    (W.filter (e ⊆ ·)).card + ((T.faces \ W).filter (e ⊆ ·)).card = 2 := by
  rw [← edge_faces he, ← Finset.card_union_of_disjoint, ← Finset.filter_union,
    Finset.union_sdiff_of_subset hW]
  exact Finset.disjoint_filter_filter Finset.disjoint_sdiff

theorem IsDisk.compl (h : T.IsDisk c W) : T.IsDisk c (T.faces \ W) :=
  ⟨Finset.sdiff_subset, fun e he => by
    rw [h.bd e he]; have := count_compl h.sub he; omega⟩

/-- A simple cycle has exactly two sides. -/
theorem two_disks (h : T.DiskCyc c) : ∃ W, T.IsDisk c W ∧ T.IsDisk c (T.faces \ W) ∧
    ∀ W', T.IsDisk c W' → W' = W ∨ W' = T.faces \ W := by
  obtain ⟨W, hW, hb⟩ := exists_side h.sub_edges h.even
  have hD : T.IsDisk c W := ⟨hW, hb⟩
  exact ⟨W, hD, hD.compl, fun W' h' => side_unique hW h'.sub fun e he => by
    rw [← hb e he, h'.bd e he]⟩

theorem DiskCyc.ne_empty (h : T.DiskCyc c) (hD : T.IsDisk c W) : W.Nonempty := by
  have := (hD.bd _ (h.sub_edges (mem_cycE.2 ⟨0, rfl⟩))).1 (mem_cycE.2 ⟨0, rfl⟩)
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (by rw [this]; norm_num)
  exact ⟨f, (Finset.mem_filter.1 hf).1⟩
theorem DiskCyc.ne_all (h : T.DiskCyc c) (hD : T.IsDisk c W) : W ≠ T.faces := by
  rintro rfl
  obtain ⟨f, hf⟩ := h.ne_empty hD.compl
  simp at hf

/-! ### Vertices and edges of a side -/

/-- vertices on the faces of `W` -/
def verts (W : Finset (Finset (Fin n))) : Finset (Fin n) := W.biUnion id
variable (T) in
/-- edges on the faces of `W` -/
def dE (W : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  T.edges.filter fun e => ∃ f ∈ W, e ⊆ f

theorem mem_verts {v : Fin n} : v ∈ verts W ↔ ∃ f ∈ W, v ∈ f := by simp [verts]
theorem mem_dE {e : Finset (Fin n)} : e ∈ T.dE W ↔ e ∈ T.edges ∧ ∃ f ∈ W, e ⊆ f := by simp [dE]
theorem dE_count {e : Finset (Fin n)} (he : e ∈ T.edges) :
    e ∈ T.dE W ↔ 1 ≤ (W.filter (e ⊆ ·)).card := by
  rw [mem_dE, Nat.succ_le_iff, Finset.card_pos]
  constructor
  · rintro ⟨-, f, hf, h⟩; exact ⟨f, Finset.mem_filter.2 ⟨hf, h⟩⟩
  · rintro ⟨f, hf⟩; exact ⟨he, f, (Finset.mem_filter.1 hf).1, (Finset.mem_filter.1 hf).2⟩

theorem pair_edge {f : Finset (Fin n)} (hf : f ∈ T.faces) {x y : Fin n} (hx : x ∈ f) (hy : y ∈ f)
    (h : x ≠ y) : ({x, y} : Finset (Fin n)) ∈ T.edges ∧ ({x, y} : Finset (Fin n)) ⊆ f := by
  have : ({x, y} : Finset (Fin n)) ⊆ f := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  exact ⟨mem_edges.2 ⟨Finset.card_pair h, f, hf, this⟩, this⟩

/-- crossing an edge off the cycle does not leave the side -/
theorem IsDisk.cross (h : T.IsDisk c W) {e f g : Finset (Fin n)} (he : e ∈ T.edges)
    (hc : e ∉ cycE c) (hf : f ∈ W) (hef : e ⊆ f) (hg : g ∈ T.faces) (heg : e ⊆ g) : g ∈ W := by
  by_contra hgW
  have h1 : 1 ≤ (W.filter (e ⊆ ·)).card := Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hf, hef⟩⟩
  have h2 : 1 ≤ ((T.faces \ W).filter (e ⊆ ·)).card :=
    Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hg, hgW⟩, heg⟩⟩
  have h3 := count_compl h.sub he
  exact hc ((h.bd e he).2 (by omega))

/-- all faces at a vertex off the cycle are on the same side -/
theorem IsDisk.at_inner (h : T.IsDisk c W) {v : Fin n} (hv : v ∉ cycV c) {f : Finset (Fin n)}
    (hf : f ∈ W) (hvf : v ∈ f) : ∀ g ∈ T.faces, v ∈ g → g ∈ W := by
  refine T.faces_at_mem (fun f hf a ha hav hv' g hg hvg hag => ?_) hf (h.sub hf) hvf
  obtain ⟨h1, h2⟩ := pair_edge (h.sub hf) hv' ha hav.symm
  refine h.cross h1 (fun hc => hv ?_) hf h2 hg (pair_edge hg hvg hag hav.symm).2
  obtain ⟨i, hi⟩ := mem_cycE.1 hc
  have : v ∈ ({c i, c (i + 1)} : Finset (Fin n)) := by rw [hi]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e <;> exact mem_cycV.2 ⟨_, e.symm⟩

theorem DiskCyc.verts_inter (h : T.DiskCyc c) (hD : T.IsDisk c W) :
    verts W ∩ verts (T.faces \ W) = cycV c := by
  ext v; rw [Finset.mem_inter, mem_verts, mem_verts]
  constructor
  · rintro ⟨⟨f, hf, h1⟩, g, hg, h2⟩
    by_contra hv
    rw [Finset.mem_sdiff] at hg
    exact hg.2 (hD.at_inner hv hf h1 g hg.1 h2)
  · intro hv
    obtain ⟨i, rfl⟩ := mem_cycV.1 hv
    have hm : ({c i, c (i + 1)} : Finset (Fin n)) ∈ cycE c := mem_cycE.2 ⟨i, rfl⟩
    have key : ∀ X, T.IsDisk c X → ∃ f ∈ X, c i ∈ f := by
      intro X hX
      obtain ⟨f, hf⟩ := Finset.card_pos.1
        (by rw [(hX.bd _ (h.sub_edges hm)).1 hm]; norm_num :
          0 < (X.filter (({c i, c (i + 1)} : Finset (Fin n)) ⊆ ·)).card)
      rw [Finset.mem_filter] at hf
      exact ⟨f, hf.1, hf.2 (by simp)⟩
    exact ⟨key W hD, key _ hD.compl⟩

theorem exists_face_at (T : SphereTri n) (v : Fin n) : ∃ f ∈ T.faces, v ∈ f := by
  obtain ⟨a, b, -, -, -, h⟩ := T.exists_face v; exact ⟨_, h, by simp⟩

theorem verts_union (hW : W ⊆ T.faces) : verts W ∪ verts (T.faces \ W) = Finset.univ := by
  ext v; simp only [Finset.mem_union, mem_verts, Finset.mem_univ, iff_true]
  obtain ⟨f, hf, hv⟩ := exists_face_at T v
  by_cases h : f ∈ W
  · exact .inl ⟨f, h, hv⟩
  · exact .inr ⟨f, Finset.mem_sdiff.2 ⟨hf, h⟩, hv⟩

theorem IsDisk.edges_inter (h : T.IsDisk c W) (hc : cycE c ⊆ T.edges) :
    T.dE W ∩ T.dE (T.faces \ W) = cycE c := by
  ext e
  by_cases he : e ∈ T.edges
  · rw [Finset.mem_inter, dE_count he, dE_count he, h.bd e he]
    have := count_compl h.sub he; omega
  · constructor
    · intro h'; exact absurd (mem_dE.1 (Finset.mem_inter.1 h').1).1 he
    · intro h'; exact absurd (hc h') he
theorem edges_union (hW : W ⊆ T.faces) : T.dE W ∪ T.dE (T.faces \ W) = T.edges := by
  ext e
  by_cases he : e ∈ T.edges
  · rw [Finset.mem_union, dE_count he, dE_count he]
    have := count_compl hW he
    simp only [he, iff_true]; omega
  · constructor
    · intro h'
      rcases Finset.mem_union.1 h' with h' | h' <;> exact absurd (mem_dE.1 h').1 he
    · intro h'; exact absurd h' he

/-! ### Euler's formula in the disk -/

private theorem rank_count {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    (Q : Matrix V E (ZMod 2)) (P : Matrix E F (ZMod 2)) (h : Q * P = 0)
    (hP : ∀ w, P.mulVec w = 0 → w = 0) (x₀ : V)
    (hQ : ∀ φ, Q.transpose.mulVec φ = 0 → ∀ x, φ x = φ x₀) :
    Fintype.card F + Fintype.card V ≤ Fintype.card E + 1 := by
  have a1 := P.mulVecLin.finrank_range_add_finrank_ker
  have a2 := Q.mulVecLin.finrank_range_add_finrank_ker
  have a3 := Q.transpose.mulVecLin.finrank_range_add_finrank_ker
  have b1 : LinearMap.ker P.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']; exact fun w hw => hP w hw
  rw [b1, finrank_bot] at a1
  have b2 : Module.finrank (ZMod 2) (LinearMap.range P.mulVecLin) ≤
      Module.finrank (ZMod 2) (LinearMap.ker Q.mulVecLin) := by
    apply Submodule.finrank_mono
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec]
  have b3 : Module.finrank (ZMod 2) (LinearMap.ker Q.transpose.mulVecLin) ≤ 1 := by
    by_cases hz : ∃ φ : LinearMap.ker Q.transpose.mulVecLin, φ.1 x₀ ≠ 0
    · obtain ⟨φ, hφ⟩ := hz
      refine finrank_le_one φ fun ψ => ⟨ψ.1 x₀, Subtype.ext (funext fun x => ?_)⟩
      have h1 := hQ φ.1 φ.2 x
      have h2 := hQ ψ.1 ψ.2 x
      have h3 : φ.1 x₀ = 1 := (z2 _).resolve_left hφ
      show ψ.1 x₀ * φ.1 x = ψ.1 x
      rw [h1, h2, h3, mul_one]
    · push Not at hz
      refine finrank_le_one 0 fun ψ => ⟨0, Subtype.ext (funext fun x => ?_)⟩
      rw [zero_smul]; exact ((hQ ψ.1 ψ.2 x).trans (hz ψ)).symm
  rw [Matrix.finrank_range_mulVecLin] at a2 a3
  rw [Matrix.rank_transpose] at a3
  simp only [Module.finrank_fintype_fun_eq_card] at a1 a2 a3
  omega

/-- a function on the vertices of a side that agrees along its edges is constant -/
theorem IsDisk.const (h : T.DiskCyc c) (hD : T.IsDisk c W) {α : Type*} (φ : Fin n → α)
    (hφ : ∀ f ∈ W, ∀ x ∈ f, ∀ y ∈ f, φ x = φ y) : ∀ v ∈ verts W, φ v = φ (c 0) := by
  have hc : ∀ i, ∃ f ∈ W, c i ∈ f ∧ c (i + 1) ∈ f := by
    intro i
    have hm : ({c i, c (i + 1)} : Finset (Fin n)) ∈ cycE c := mem_cycE.2 ⟨i, rfl⟩
    obtain ⟨f, hf⟩ := Finset.card_pos.1
      (by rw [(hD.bd _ (h.sub_edges hm)).1 hm]; norm_num :
        0 < (W.filter (({c i, c (i + 1)} : Finset (Fin n)) ⊆ ·)).card)
    rw [Finset.mem_filter] at hf
    exact ⟨f, hf.1, hf.2 (by simp), hf.2 (by simp)⟩
  have hc0 : ∀ i, φ (c i) = φ (c 0) := by
    intro i
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective i
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨f, hf, h1, h2⟩ := hc (m : ZMod b)
      rw [Nat.cast_succ, hφ f hf _ h2 _ h1, ih]
  let X := W.filter fun f => ∃ x ∈ f, φ x ≠ φ (c 0)
  have hX : X ⊆ W := Finset.filter_subset _ _
  have hall : ∀ f ∈ X, ∀ x ∈ f, φ x ≠ φ (c 0) := by
    intro f hf x hx
    obtain ⟨hf, y, hy, h'⟩ := Finset.mem_filter.1 hf
    rwa [hφ f hf x hx y hy]
  rcases X.eq_empty_or_nonempty with h0 | h0
  · intro v hv
    obtain ⟨f, hf, hvf⟩ := mem_verts.1 hv
    by_contra hne
    have : f ∈ X := Finset.mem_filter.2 ⟨hf, v, hvf, hne⟩
    rw [h0] at this; simp at this
  · exfalso
    have := T.eq_faces_of_closed (hX.trans hD.sub) h0 fun f hf x hx y hy hxy g hg hxg hyg => by
      obtain ⟨h1, h2⟩ := pair_edge (hD.sub (hX hf)) hx hy hxy
      refine Finset.mem_filter.2 ⟨hD.cross h1 (fun hc => ?_) (hX hf) h2 hg
        (pair_edge hg hxg hyg hxy).2, x, hxg, hall f hf x hx⟩
      obtain ⟨i, hi⟩ := mem_cycE.1 hc
      have : c i ∈ ({x, y} : Finset (Fin n)) := by rw [← hi]; simp
      exact hall f hf (c i) (h2 this) (hc0 i)
    exact h.ne_all hD (Finset.Subset.antisymm hD.sub (this ▸ hX))

/-- vertices by edges, and edges by faces, on the side -/
private def mQ (T : SphereTri n) (W : Finset (Finset (Fin n))) :
    Matrix (verts W) (T.dE W) (ZMod 2) := fun v e => if v.1 ∈ e.1 then 1 else 0
private def mP (T : SphereTri n) (W : Finset (Finset (Fin n))) :
    Matrix (T.dE W) W (ZMod 2) := fun e f => if e.1 ⊆ f.1 then 1 else 0

private theorem euler_le (h : T.DiskCyc c) (hD : T.IsDisk c W) :
    W.card + (verts W).card ≤ (T.dE W).card + 1 := by
  have hc0 : c 0 ∈ verts W := by
    have : c 0 ∈ cycV c := mem_cycV.2 ⟨0, rfl⟩
    rw [← h.verts_inter hD] at this; exact (Finset.mem_inter.1 this).1
  have := rank_count (mQ T W) (mP T W) ?_ ?_ ⟨c 0, hc0⟩ ?_
  · simpa only [Fintype.card_coe] using this
  · ext v f
    have h1 := congrFun (congrFun (M₁_mul_M₂ (T := T)) v.1) ⟨f.1, hD.sub f.2⟩
    rw [Matrix.mul_apply, Matrix.zero_apply] at h1 ⊢
    simp only [M₁, M₂, mQ, mP, ← ite_and, mul_ite, mul_one, mul_zero] at h1 ⊢
    rw [Finset.sum_coe_sort T.edges
      (fun e => if e ⊆ f.1 ∧ v.1 ∈ e then (1 : ZMod 2) else 0)] at h1
    rw [Finset.sum_coe_sort (T.dE W) (fun e => if e ⊆ f.1 ∧ v.1 ∈ e then (1 : ZMod 2) else 0)]
    refine Eq.trans ?_ h1
    refine Finset.sum_subset (fun e he => (mem_dE.1 he).1) fun e he hne => ?_
    exact ite_eq_right fun h' => hne (mem_dE.2 ⟨he, f.1, f.2, h'.1⟩)
  · intro w hw
    let w' : T.faces → ZMod 2 := fun f => if hf : f.1 ∈ W then w ⟨f.1, hf⟩ else 0
    have h1 : ∀ e : T.edges, T.M₂.mulVec w' e = 0 := by
      intro e
      have e1 : T.M₂.mulVec w' e = ∑ f ∈ T.faces, if hf : f ∈ W then
          (if e.1 ⊆ f then 1 else 0) * w ⟨f, hf⟩ else 0 := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort T.faces]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [M₂, w']; split_ifs <;> simp
      rw [e1, ← Finset.sum_subset hD.sub (fun f _ hf => dite_eq_right hf)]
      rw [← Finset.sum_coe_sort W]
      by_cases he : e.1 ∈ T.dE W
      · have h2 := congrFun hw ⟨e.1, he⟩
        rw [Matrix.mulVec, dotProduct] at h2
        refine Eq.trans ?_ h2
        exact Finset.sum_congr rfl fun f _ => dite_eq_left f.2
      · refine Finset.sum_eq_zero fun f _ => ?_
        rw [dite_eq_left f.2, ite_eq_right fun hs => he (mem_dE.2 ⟨e.2, f.1, f.2, hs⟩), zero_mul]
    have hsub : supp w' ⊆ W := by
      intro f hf
      obtain ⟨hfT, h2⟩ := mem_supp.1 hf
      by_contra hfW
      simp only [w', dite_eq_right hfW] at h2
      exact absurd h2 (by decide)
    have h2 := eq_empty_or_faces (supp_sub w') fun e he h3 => by
      have := h1 ⟨e, he⟩
      rw [M₂_mulVec, h3] at this
      exact absurd this (by decide)
    rcases h2 with h2 | h2
    · funext f
      rcases z2 (w f) with h3 | h3
      · exact h3
      · have : f.1 ∈ supp w' := mem_supp.2 ⟨hD.sub f.2, by simp only [w', dite_eq_left f.2]; exact h3⟩
        rw [h2] at this; simp at this
    · exact absurd (Finset.Subset.antisymm hD.sub (h2 ▸ hsub)) (h.ne_all hD)
  · intro φ hφ
    let ψ : Fin n → ZMod 2 := fun v => if hv : v ∈ verts W then φ ⟨v, hv⟩ else 0
    have key := hD.const h ψ fun f hf x hx y hy => by
      by_cases hxy : x = y
      · rw [hxy]
      obtain ⟨h1, h2⟩ := pair_edge (hD.sub hf) hx hy hxy
      have h3 := congrFun hφ ⟨_, mem_dE.2 ⟨h1, f, hf, h2⟩⟩
      have hx' : x ∈ verts W := mem_verts.2 ⟨f, hf, hx⟩
      have hy' : y ∈ verts W := mem_verts.2 ⟨f, hf, hy⟩
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h3
      simp only [mQ, Matrix.transpose_apply, ite_mul, one_mul, zero_mul] at h3
      rw [← Finset.sum_filter] at h3
      have h4 : (Finset.univ.filter fun v : verts W => v.1 ∈ ({x, y} : Finset (Fin n))) =
          {⟨x, hx'⟩, ⟨y, hy'⟩} := by
        ext v; simp [Subtype.ext_iff]
      rw [h4, Finset.sum_pair (fun e => hxy (congrArg Subtype.val e))] at h3
      simp only [ψ, dite_eq_left hx', dite_eq_left hy']
      exact z2_add.1 h3
    intro x
    have := key x.1 x.2
    simpa only [ψ, dite_eq_left x.2, dite_eq_left hc0] using this

/-- **Euler's formula in the disk**: a side of a simple cycle has characteristic one. -/
theorem disk_euler (h : T.DiskCyc c) (hD : T.IsDisk c W) :
    W.card + (verts W).card = (T.dE W).card + 1 := by
  have h1 := euler_le h hD
  have h2 := euler_le h hD.compl
  have a1 := Finset.card_union_add_card_inter (verts W) (verts (T.faces \ W))
  have a2 := Finset.card_union_add_card_inter (T.dE W) (T.dE (T.faces \ W))
  rw [verts_union hD.sub, h.verts_inter hD, h.card_V, Finset.card_univ, Fintype.card_fin] at a1
  rw [edges_union hD.sub, hD.edges_inter h.sub_edges, h.card_E] at a2
  have a3 := Finset.card_sdiff_add_card_eq_card hD.sub
  have a4 := T.card_faces
  have a5 := card_edges (T := T)
  omega

/-! ### (A1) -/

/-- the internal vertices of the side, `r` in number -/
noncomputable def inner (c : ZMod b → Fin n) (W : Finset (Finset (Fin n))) : Finset (Fin n) :=
  verts W \ cycV c
variable (T) in
/-- the chords on this side: edges off the cycle with both endpoints on it, `f` in number -/
noncomputable def chords (c : ZMod b → Fin n) (W : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := (T.dE W \ cycE c).filter (· ⊆ cycV c)

theorem IsDisk.cycE_sub (h : T.DiskCyc c) (hD : T.IsDisk c W) : cycE c ⊆ T.dE W := by
  rw [← hD.edges_inter h.sub_edges]; exact Finset.inter_subset_left
theorem IsDisk.cycV_sub (h : T.DiskCyc c) (hD : T.IsDisk c W) : cycV c ⊆ verts W := by
  rw [← h.verts_inter hD]; exact Finset.inter_subset_left

/-- the disk has `3r + b - 3` edges apart from the boundary -/
theorem disk_edges (h : T.DiskCyc c) (hD : T.IsDisk c W) :
    (T.dE W \ cycE c).card + 3 = 3 * (inner c W).card + b := by
  have h1 := disk_euler h hD
  have h2 := Finset.card_sdiff_add_card_eq_card (hD.cycE_sub h)
  have h3 := Finset.card_sdiff_add_card_eq_card (hD.cycV_sub h)
  rw [h.card_E] at h2; rw [h.card_V] at h3
  have h4 : 3 * W.card = 2 * (T.dE W \ cycE c).card + b := by
    have e1 : ∑ e ∈ T.dE W, (W.filter (e ⊆ ·)).card = 3 * W.card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [← Finset.card_filter]
      have : (T.dE W).filter (· ⊆ f) = f.powersetCard 2 := by
        rw [← face_edges (hD.sub hf)]; ext e
        simp only [Finset.mem_filter, mem_dE]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, f, hf, h.2⟩, h.2⟩⟩
      rw [this, Finset.card_powersetCard, T.card_face f (hD.sub hf)]; rfl
    rw [← e1, ← Finset.sum_sdiff (hD.cycE_sub h)]
    congr 1
    · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 he
      have he' := (mem_dE.1 h5).1
      have h7 := (dE_count he').1 h5
      have h8 := count_compl hD.sub he'
      have h9 := (hD.bd e he').not.1 h6
      omega
    · rw [Finset.sum_congr rfl fun e he => (hD.bd e (h.sub_edges he)).1 he, Finset.sum_const,
        smul_eq_mul, mul_one, h.card_E]
  unfold inner
  omega

/-- the degree counts edges -/
theorem deg_edges (v : Fin n) : (T.edges.filter (v ∈ ·)).card = T.deg v := by
  have h1 : ∑ e ∈ T.edges.filter (v ∈ ·), (T.faces.filter (e ⊆ ·)).card =
      2 * (T.edges.filter (v ∈ ·)).card := by
    rw [Finset.sum_congr rfl fun e he => edge_faces (Finset.mem_filter.1 he).1, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have h2 : ∑ e ∈ T.edges.filter (v ∈ ·), (T.faces.filter (e ⊆ ·)).card = 2 * T.deg v := by
    simp only [Finset.card_filter _ T.faces]
    rw [Finset.sum_comm]
    unfold deg
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [← Finset.card_filter, Finset.filter_filter]
    by_cases hv : v ∈ f
    · rw [ite_eq_left hv]
      obtain ⟨x, y, h3, h4, h5, rfl⟩ := Ch2.face_form T hf hv
      have : T.edges.filter (fun e => v ∈ e ∧ e ⊆ {v, x, y}) = {{v, x}, {v, y}} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨he, hve, hs⟩
          obtain ⟨p, q, hpq, rfl⟩ := edge_adj he
          have a1 := hs (show p ∈ ({p, q} : Finset (Fin n)) by simp)
          have a2 := hs (show q ∈ ({p, q} : Finset (Fin n)) by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2 hve
          have := hpq.1
          rcases hve with rfl | rfl
          · rcases a2 with rfl | rfl | rfl
            · exact absurd rfl this
            · exact .inl rfl
            · exact .inr rfl
          · rw [Finset.pair_comm]
            rcases a1 with rfl | rfl | rfl
            · exact absurd rfl this
            · exact .inl rfl
            · exact .inr rfl
        · rintro (rfl | rfl)
          · exact ⟨(pair_edge hf (by simp) (by simp) h3).1, by simp,
              (pair_edge hf (by simp) (by simp) h3).2⟩
          · exact ⟨(pair_edge hf (by simp) (by simp) h4).1, by simp,
              (pair_edge hf (by simp) (by simp) h4).2⟩
      rw [this, Finset.card_pair]
      intro e
      have : x ∈ ({v, y} : Finset (Fin n)) := by rw [← e]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      exacts [h3 h.symm, h5 h]
    · rw [ite_eq_right hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun e _ h => hv (h.2 h.1)
  omega

/-- each vertex of the side is internal or on the cycle, and all edges at an internal vertex
belong to the side -/
theorem IsDisk.edge_inner (hD : T.IsDisk c W) {v : Fin n} (hv : v ∈ inner c W)
    {e : Finset (Fin n)} (he : e ∈ T.edges) (hve : v ∈ e) :
    e ∈ T.dE W ∧ e ∉ cycE c ∧ e ⊆ verts W := by
  obtain ⟨hv, hvc⟩ := Finset.mem_sdiff.1 hv
  obtain ⟨f, hf, hvf⟩ := mem_verts.1 hv
  obtain ⟨-, g, hg, heg⟩ := mem_edges.1 he
  have hgW := hD.at_inner hvc hf hvf g hg (heg hve)
  refine ⟨mem_dE.2 ⟨he, g, hgW, heg⟩, fun hc => ?_, fun x hx => mem_verts.2 ⟨g, hgW, heg hx⟩⟩
  obtain ⟨i, rfl⟩ := mem_cycE.1 hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hve
  rcases hve with e | e <;> exact hvc (mem_cycV.2 ⟨_, e.symm⟩)

/-- the edges off the boundary: `t` join two internal vertices, `f` are chords, and the degrees of
the internal vertices count the first twice and the remaining ones once -/
theorem disk_degrees (hD : T.IsDisk c W) :
    (T.dE W \ cycE c).card + T.edgesIn (inner c W) =
      ∑ v ∈ inner c W, T.deg v + (T.chords c W).card := by
  have h1 : ∑ v ∈ inner c W, T.deg v = ∑ e ∈ T.dE W \ cycE c, (e ∩ inner c W).card := by
    have e1 : ∀ v ∈ inner c W, T.deg v = ((T.dE W \ cycE c).filter (v ∈ ·)).card := by
      intro v hv
      rw [← deg_edges]; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; have := hD.edge_inner hv h1 h2; exact ⟨⟨this.1, this.2.1⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨(mem_dE.1 h1).1, h2⟩
    rw [Finset.sum_congr rfl e1]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  have h2 : T.edgesIn (inner c W) = ((T.dE W \ cycE c).filter (· ⊆ inner c W)).card := by
    unfold edgesIn; congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have he := mem_edges.2 ⟨h2, h3⟩
      obtain ⟨v, hv⟩ : e.Nonempty := Finset.card_pos.1 (by omega)
      have := hD.edge_inner (h1 hv) he hv
      exact ⟨⟨this.1, this.2.1⟩, h1⟩
    · rintro ⟨⟨h1, -⟩, h3⟩
      have := mem_edges.1 (mem_dE.1 h1).1
      exact ⟨⟨h3, this.1⟩, this.2⟩
  rw [h1, h2]; unfold chords
  rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨he, -⟩ := Finset.mem_sdiff.1 he
  obtain ⟨he, f, hf, hef⟩ := mem_dE.1 he
  obtain ⟨p, q, hpq, rfl⟩ := edge_adj he
  have mem : ∀ x ∈ ({p, q} : Finset (Fin n)), x ∈ inner c W ↔ x ∉ cycV c := fun x hx => by
    have : x ∈ verts W := mem_verts.2 ⟨f, hf, hef hx⟩
    simp [inner, this]
  have hp := mem p (by simp)
  have hq := mem q (by simp)
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter, Finset.sum_pair hpq.1]
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hp, hq]
  by_cases h1 : p ∈ cycV c <;> by_cases h2 : q ∈ cycV c <;> simp [h1, h2]

/-- **(A1)** `t = 2r - b + 3 + f - δ + η` on a side of a simple `b`-cycle, written without
subtraction; `δ = lowSum`, `η = highSum`. -/
theorem A1 (h : T.DiskCyc c) (hD : T.IsDisk c W) :
    T.edgesIn (inner c W) + b + T.lowSum (inner c W) =
      2 * (inner c W).card + 3 + (T.chords c W).card + T.highSum (inner c W) := by
  have h1 := disk_edges h hD
  have h2 := disk_degrees hD
  have h3 := deg_low_high T (inner c W)
  omega

/-! ### The internal graph -/

/-- a set of faces of the side with boundary on the cycle is empty or the whole side -/
theorem disk_part (h : T.DiskCyc c) (hD : T.IsDisk c W) {X : Finset (Finset (Fin n))} (hX : X ⊆ W)
    (hb : ∀ e ∈ T.edges, (X.filter (e ⊆ ·)).card = 1 → e ∈ cycE c) : X = ∅ ∨ X = W := by
  have hXT := hX.trans hD.sub
  have hle : ∀ e ∈ T.edges, (X.filter (e ⊆ ·)).card ≤ 2 := fun e he =>
    (edge_faces he) ▸ Finset.card_le_card (Finset.filter_subset_filter _ hXT)
  -- an even number of boundary edges at each vertex
  have hev : ∀ v, Even ((T.edges.filter fun e => (X.filter (e ⊆ ·)).card = 1).filter (v ∈ ·)).card := by
    intro v
    let w : T.faces → ZMod 2 := fun f => if f.1 ∈ X then 1 else 0
    have hs : supp w = X := by
      ext f; rw [mem_supp]
      constructor
      · rintro ⟨hf, h1⟩; by_contra h2; simp only [w, ite_eq_right h2] at h1; exact absurd h1 (by decide)
      · intro hf; exact ⟨hXT hf, by simp only [w, ite_eq_left hf]⟩
    have h1 : T.M₁.mulVec (T.M₂.mulVec w) v = 0 := by
      rw [Matrix.mulVec_mulVec, M₁_mul_M₂, Matrix.zero_mulVec]; rfl
    rw [Matrix.mulVec, dotProduct] at h1
    have h2 : ∀ e : T.edges, T.M₁ v e * T.M₂.mulVec w e =
        if v ∈ e.1 ∧ (X.filter (e.1 ⊆ ·)).card = 1 then 1 else 0 := by
      intro e
      rw [M₂_mulVec, hs]
      have := hle e.1 e.2
      unfold M₁
      generalize (X.filter (e.1 ⊆ ·)).card = m at *
      by_cases hv : v ∈ e.1 <;> interval_cases m <;> simp [hv] <;> decide
    rw [Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_coe_sort T.edges
      (fun e => if v ∈ e ∧ (X.filter (e ⊆ ·)).card = 1 then (1 : ZMod 2) else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at h1
    rw [Finset.filter_filter]
    convert h1 using 3
    exact and_comm
  -- so the boundary goes on from each cycle edge to the next
  have hin : ∀ i, (X.filter (({c i, c (i + 1)} : Finset (Fin n)) ⊆ ·)).card = 1 ↔
      (X.filter (({c (i - 1), c i} : Finset (Fin n)) ⊆ ·)).card = 1 := by
    intro i
    have hne : ({c (i - 1), c i} : Finset (Fin n)) ≠ {c i, c (i + 1)} := fun e => by
      have := h.edge_inj (a₁ := i - 1) (a₂ := i) (by simpa using e)
      exact h.one_ne (by simpa using this)
    have h1 := hev (c i)
    have h2 : (T.edges.filter fun e => (X.filter (e ⊆ ·)).card = 1).filter (c i ∈ ·) =
        ({{c (i - 1), c i}, {c i, c (i + 1)}} : Finset (Finset (Fin n))).filter
          fun e => (X.filter (e ⊆ ·)).card = 1 := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h.at_vertex i (hb e h1 h2) h3, h2⟩
      · rintro ⟨h1 | h1, h2⟩ <;> subst h1
        · exact ⟨⟨h.sub_edges (h.prev_mem i), h2⟩, by simp⟩
        · exact ⟨⟨h.sub_edges (mem_cycE.2 ⟨i, rfl⟩), h2⟩, by simp⟩
    rw [h2, Finset.card_filter, Finset.sum_pair hne] at h1
    by_cases a1 : (X.filter (({c (i - 1), c i} : Finset (Fin n)) ⊆ ·)).card = 1 <;>
      by_cases a2 : (X.filter (({c i, c (i + 1)} : Finset (Fin n)) ⊆ ·)).card = 1 <;>
      simp [a1, a2] at h1 ⊢
  have hall : ∀ i, (X.filter (({c i, c (i + 1)} : Finset (Fin n)) ⊆ ·)).card = 1 ↔
      (X.filter (({c 0, c (0 + 1)} : Finset (Fin n)) ⊆ ·)).card = 1 := by
    intro i
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective i
    induction m with
    | zero => simp
    | succ m ih => rw [← ih, hin, Nat.cast_succ, add_sub_cancel_right]
  by_cases h0 : (X.filter (({c 0, c (0 + 1)} : Finset (Fin n)) ⊆ ·)).card = 1
  · right
    have hXD : T.IsDisk c X := ⟨hXT, fun e he => ⟨fun hc => by
      obtain ⟨i, rfl⟩ := mem_cycE.1 hc; exact (hall i).2 h0, hb e he⟩⟩
    rcases side_unique hD.sub hXT fun e he => by rw [← hD.bd e he, hXD.bd e he] with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨f, hf⟩ := h.ne_empty hXD
      exact (Finset.mem_sdiff.1 (h1 ▸ hf)).2 (hX hf)
  · rcases eq_empty_or_faces hXT fun e he h1 => by
      obtain ⟨i, rfl⟩ := mem_cycE.1 (hb e he h1); exact h0 ((hall i).1 h1) with h1 | h1
    · exact .inl h1
    · exact absurd (Finset.Subset.antisymm hD.sub (h1 ▸ hX)) (h.ne_all hD)

/-- **If `r > 0` and `f = 0` the graph induced by the internal vertices is connected.** -/
theorem inner_conn (h : T.DiskCyc c) (hD : T.IsDisk c W) (hr : (inner c W).Nonempty)
    (hf : (T.chords c W) = ∅) : T.Conn (inner c W) := by
  refine ⟨hr, fun D hDs hD0 hcl => Finset.Subset.antisymm hDs fun v hv => ?_⟩
  let X := W.filter fun f => ∃ d ∈ D, d ∈ f
  have hXW : X ⊆ W := Finset.filter_subset _ _
  have hin : ∀ f ∈ X, ∀ x ∈ f, x ∈ inner c W → x ∈ D := by
    intro f hf x hx hxi
    obtain ⟨hf, d, hd, hdf⟩ := Finset.mem_filter.1 hf
    by_cases e : d = x
    · exact e ▸ hd
    · exact hcl d hd x hxi ⟨e, f, hD.sub hf, hdf, hx⟩
  have hbd : ∀ e ∈ T.edges, (X.filter (e ⊆ ·)).card = 1 → e ∈ cycE c := by
    intro e he h1
    by_contra hc
    obtain ⟨f, hfX⟩ := Finset.card_pos.1 (by rw [h1]; norm_num : 0 < (X.filter (e ⊆ ·)).card)
    obtain ⟨hfX, hef⟩ := Finset.mem_filter.1 hfX
    have heD : e ∈ T.dE W := mem_dE.2 ⟨he, f, hXW hfX, hef⟩
    -- the edge is no chord, so it has an internal vertex
    obtain ⟨x, hx, hxc⟩ : ∃ x ∈ e, x ∉ cycV c := by
      by_contra hcon
      push Not at hcon
      have : e ∈ T.chords c W :=
        Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨heD, hc⟩, hcon⟩
      rw [hf] at this; simp at this
    have hxi : x ∈ inner c W := Finset.mem_sdiff.2 ⟨mem_verts.2 ⟨f, hXW hfX, hef hx⟩, hxc⟩
    have hxD := hin f hfX x (hef hx) hxi
    have : X.filter (e ⊆ ·) = T.faces.filter (e ⊆ ·) := by
      apply Finset.Subset.antisymm (Finset.filter_subset_filter _ (hXW.trans hD.sub))
      intro g hg
      obtain ⟨hg, heg⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨hD.cross he hc (hXW hfX) hef hg heg, x, hxD, heg hx⟩, heg⟩
    rw [this, edge_faces he] at h1; omega
  have hX : X = W := by
    refine (disk_part h hD hXW hbd).resolve_left fun h0 => ?_
    obtain ⟨d, hd⟩ := hD0
    obtain ⟨f, hf, hdf⟩ := mem_verts.1 (Finset.mem_sdiff.1 (hDs hd)).1
    have : f ∈ X := Finset.mem_filter.2 ⟨hf, d, hd, hdf⟩
    rw [h0] at this; simp at this
  obtain ⟨f, hf, hvf⟩ := mem_verts.1 (Finset.mem_sdiff.1 hv).1
  exact hin f (hX ▸ hf) v hvf hv

/-- When the internal graph is connected, a chord cuts off a part without internal vertices:
of two parts `X` and `W \ X` of the side that meet along the chord `e`, one has none. -/
theorem chord_cuts (hD : T.IsDisk c W) (hI : T.Conn (inner c W)) {e : Finset (Fin n)}
    (he : e ∈ T.chords c W) {X : Finset (Finset (Fin n))} (hX : X ⊆ W)
    (hb : ∀ e' ∈ T.edges, (X.filter (e' ⊆ ·)).card = 1 → e' ∈ cycE c ∨ e' = e) :
    (∀ v ∈ inner c W, v ∉ verts X) ∨ ∀ v ∈ inner c W, v ∉ verts (W \ X) := by
  have hec : e ⊆ cycV c := (Finset.mem_filter.1 he).2
  -- all faces at an internal vertex are in the same part
  have hall : ∀ v ∈ inner c W, v ∈ verts X → ∀ g ∈ T.faces, v ∈ g → g ∈ X := by
    intro v hv hvX
    obtain ⟨f, hf, hvf⟩ := mem_verts.1 hvX
    refine T.faces_at_mem (fun f hf a ha hav hv' g hg hvg hag => ?_) hf (hD.sub (hX hf)) hvf
    obtain ⟨h1, h2⟩ := pair_edge (hD.sub (hX hf)) hv' ha hav.symm
    have h3 := (pair_edge hg hvg hag hav.symm).2
    by_contra hgX
    have h4 : 1 ≤ (X.filter (({v, a} : Finset (Fin n)) ⊆ ·)).card :=
      Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hf, h2⟩⟩
    have h5 : 1 ≤ ((T.faces \ X).filter (({v, a} : Finset (Fin n)) ⊆ ·)).card :=
      Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hg, hgX⟩, h3⟩⟩
    have h6 := count_compl (hX.trans hD.sub) h1
    rcases hb _ h1 (by omega) with h7 | h7
    · exact (hD.edge_inner hv h1 (by simp)).2.1 h7
    · exact (Finset.mem_sdiff.1 hv).2 (hec (h7 ▸ by simp))
  by_cases h0 : ∃ v ∈ inner c W, v ∈ verts X
  · right
    have hDD := hI.2 ((inner c W).filter (· ∈ verts X)) (Finset.filter_subset _ _)
      (by obtain ⟨v, h1, h2⟩ := h0; exact ⟨v, Finset.mem_filter.2 ⟨h1, h2⟩⟩) (by
      rintro a ha u hu ⟨-, g, hg, hag, hug⟩
      obtain ⟨ha, haX⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨hu, mem_verts.2 ⟨g, hall a ha haX g hg hag, hug⟩⟩)
    intro v hv hv'
    rw [← hDD] at hv
    obtain ⟨hv, hvX⟩ := Finset.mem_filter.1 hv
    obtain ⟨g, hg, hvg⟩ := mem_verts.1 hv'
    obtain ⟨hg, hgX⟩ := Finset.mem_sdiff.1 hg
    exact hgX (hall v hv hvX g (hD.sub hg) hvg)
  · left; push Not at h0; exact h0

/-- The side in the sense of `Side`: without chords, the internal vertices and the rest are both
connected, and the number of faces with one internal corner is `b`. -/
theorem inner_side (h : T.DiskCyc c) (hD : T.IsDisk c W) (hr : (inner c W).Nonempty)
    (hf : (T.chords c W) = ∅) : T.Side (inner c W) ∧ T.facesMeet (inner c W) 1 = b := by
  have hS : T.Side (inner c W) := by
    refine ⟨inner_conn h hD hr hf, ?_⟩
    have hc : (inner c W)ᶜ = verts (T.faces \ W) := by
      have h1 := h.verts_inter hD
      have h2 := verts_union hD.sub
      ext v
      have a1 : v ∈ verts W ∩ verts (T.faces \ W) ↔ v ∈ cycV c := by rw [h1]
      have a2 : v ∈ verts W ∪ verts (T.faces \ W) ↔ v ∈ Finset.univ := by rw [h2]
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_univ, iff_true] at a1 a2
      simp only [inner, Finset.mem_compl, Finset.mem_sdiff]
      tauto
    rw [hc]
    have h0 : c 0 ∈ verts (T.faces \ W) := hD.compl.cycV_sub h (mem_cycV.2 ⟨0, rfl⟩)
    refine ⟨⟨c 0, h0⟩, fun D hDs ⟨d, hd⟩ hcl => Finset.Subset.antisymm hDs fun v hv => ?_⟩
    have key := hD.compl.const h (fun v => v ∈ D) fun f hf x hx y hy => by
      have aux : ∀ x ∈ f, ∀ y ∈ f, x ∈ D → y ∈ D := fun x hx y hy hxD => by
        by_cases e : x = y
        · exact e ▸ hxD
        · exact hcl x hxD y (mem_verts.2 ⟨f, hf, hy⟩) ⟨e, f, hD.compl.sub hf, hx, hy⟩
      exact propext ⟨aux x hx y hy, aux y hy x hx⟩
    have a := key d (hDs hd)
    have b := key v hv
    rw [b, ← a]; exact hd
  refine ⟨hS, ?_⟩
  have h1 := A1 h hD
  have h2 := hS.count eulerSides
  have h3 := hS.edges eulerSides
  have h4 : 2 * T.edgesIn (inner c W) = ∑ v ∈ inner c W, T.k (inner c W) v := by
    rw [two_edges, sum_k]
  have h5 := deg_low_high T (inner c W)
  rw [hf, Finset.card_empty] at h1
  omega

end KeplerHand.SphereTri
