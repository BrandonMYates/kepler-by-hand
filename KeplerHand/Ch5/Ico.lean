module

public import KeplerHand.Ch5.AdjFour

/-! Chapter 5, the end of the degree-three case: a triangulation on twelve vertices of constant
degree five is the icosahedron. The links are read one after another, starting at one face, as in
Chapter 9, section 1. -/

@[expose] public section

namespace KeplerHand
open SphereTri

/-- The icosahedron: `P₁P₂P₃ = 0,1,2`, `F₁F₂F₃ = 3,4,5`, `A₁A₂A₃ = 6,7,8`, `B₁B₂B₃ = 9,10,11`. -/
def icoFaces : Finset (Finset (Fin 12)) :=
  {{0, 1, 2}, {0, 1, 5}, {0, 2, 4}, {0, 4, 6}, {0, 5, 6}, {1, 2, 3}, {1, 3, 7}, {1, 5, 7}, {2, 3, 8}, {2, 4, 8},
   {3, 7, 9}, {3, 8, 9}, {4, 6, 10}, {4, 8, 10}, {5, 6, 11}, {5, 7, 11}, {6, 10, 11}, {7, 9, 11}, {8, 9, 10}, {9, 10, 11}}

/-- any order of a face in the context -/
macro "fcs" : tactic => `(tactic| first
  | assumption
  | (apply F.swap; assumption)
  | (apply F.rot; assumption)
  | (apply F.rot; apply F.rot; assumption)
  | (apply F.flip; assumption)
  | (apply F.swap; apply F.rot; apply F.rot; assumption)
  | (apply F.rot; apply F.swap; assumption))

set_option maxHeartbeats 4000000 in
theorem ico {T : SphereTri 12} (h5 : ∀ v, T.deg v = 5) {p1 p2 p3 : Fin 12} (H : T.F p1 p2 p3) :
    ∃ σ : Equiv.Perm (Fin 12), T.faces = icoFaces.image (·.image σ) ∧
      σ 0 = p1 ∧ σ 1 = p2 ∧ σ 2 = p3 := by
  have := H.1; have := H.2; have := H.3
  -- the link of `p1`
  obtain ⟨f2, a1, f3, H0b, H0c, H0d, H0e, N0, S0⟩ := link5 (h5 _) (show T.F p1 p2 p3 by fcs)
  nd N0
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N0
  -- the link of `p2`
  obtain ⟨f1, a2, n4, H1b, H1c, H1d, H1e, N1, S1⟩ := link5 (h5 _) (show T.F p2 p1 p3 by fcs)
  nd N1
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N1
  obtain rfl : f3 = n4 := (show T.F p2 p1 p3 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `p3`
  obtain ⟨n2, a3, n4, H2b, H2c, H2d, H2e, N2, S2⟩ := link5 (h5 _) (show T.F p3 p1 p2 by fcs)
  nd N2
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N2
  obtain rfl : f1 = n2 := (show T.F p3 p2 p1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : f2 = n4 := (show T.F p3 p1 p2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `f1`
  obtain ⟨n2, b1, n4, H3b, H3c, H3d, H3e, N3, S3⟩ := link5 (h5 _) (show T.F f1 p2 p3 by fcs)
  nd N3
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N3
  obtain rfl : a3 = n2 := (show T.F f1 p3 p2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : a2 = n4 := (show T.F f1 p2 p3 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `f2`
  obtain ⟨n2, b2, n4, H4b, H4c, H4d, H4e, N4, S4⟩ := link5 (h5 _) (show T.F f2 p1 p3 by fcs)
  nd N4
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N4
  obtain rfl : a3 = n2 := (show T.F f2 p3 p1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : a1 = n4 := (show T.F f2 p1 p3 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `f3`
  obtain ⟨n2, b3, n4, H5b, H5c, H5d, H5e, N5, S5⟩ := link5 (h5 _) (show T.F f3 p1 p2 by fcs)
  nd N5
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N5
  obtain rfl : a2 = n2 := (show T.F f3 p2 p1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : a1 = n4 := (show T.F f3 p1 p2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `a1`
  obtain ⟨n2, n3, n4, H6b, H6c, H6d, H6e, N6, S6⟩ := link5 (h5 _) (show T.F a1 p1 f2 by fcs)
  nd N6
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N6
  obtain rfl : b2 = n2 := (show T.F a1 f2 p1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : f3 = n4 := (show T.F a1 p1 f2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : b3 = n3 := (show T.F a1 f3 p1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `a2`
  obtain ⟨n2, n3, n4, H7b, H7c, H7d, H7e, N7, S7⟩ := link5 (h5 _) (show T.F a2 p2 f1 by fcs)
  nd N7
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N7
  obtain rfl : b1 = n2 := (show T.F a2 f1 p2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : f3 = n4 := (show T.F a2 p2 f1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : b3 = n3 := (show T.F a2 f3 p2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `a3`
  obtain ⟨n2, n3, n4, H8b, H8c, H8d, H8e, N8, S8⟩ := link5 (h5 _) (show T.F a3 p3 f1 by fcs)
  nd N8
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N8
  obtain rfl : b1 = n2 := (show T.F a3 f1 p3 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : f2 = n4 := (show T.F a3 p3 f1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : b2 = n3 := (show T.F a3 f2 p3 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `b1`
  obtain ⟨n2, n3, n4, H9b, H9c, H9d, H9e, N9, S9⟩ := link5 (h5 _) (show T.F b1 f1 a2 by fcs)
  nd N9
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N9
  obtain rfl : b3 = n2 := (show T.F b1 a2 f1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : a3 = n4 := (show T.F b1 f1 a2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : b2 = n3 := (show T.F b1 a3 f1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `b2`
  obtain ⟨n2, n3, n4, H10b, H10c, H10d, H10e, N10, S10⟩ := link5 (h5 _) (show T.F b2 f2 a1 by fcs)
  nd N10
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N10
  obtain rfl : b3 = n2 := (show T.F b2 a1 f2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : a3 = n4 := (show T.F b2 f2 a1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : b1 = n3 := (show T.F b2 a3 f2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  -- the link of `b3`
  obtain ⟨n2, n3, n4, H11b, H11c, H11d, H11e, N11, S11⟩ := link5 (h5 _) (show T.F b3 f3 a1 by fcs)
  nd N11
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := N11
  obtain rfl : b2 = n2 := (show T.F b3 a1 f3 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : b1 = n3 := (show T.F b3 b2 a1 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  obtain rfl : a2 = n4 := (show T.F b3 b1 b2 by fcs).uniq (by fcs) (by fcs) (by nq) (by nq)
  let g : Fin 12 → Fin 12 := ![p1, p2, p3, f1, f2, f3, a1, a2, a3, b1, b2, b3]
  have e3 : ∀ i j k, ({i, j, k} : Finset (Fin 12)).image g = {g i, g j, g k} := fun i j k => by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have mk : ∀ i j k, ({i, j, k} : Finset (Fin 12)) ∈ icoFaces →
      ({g i, g j, g k} : Finset (Fin 12)) ∈ icoFaces.image (·.image g) := fun i j k h =>
    Finset.mem_image.2 ⟨_, h, e3 i j k⟩
  have hsub : icoFaces.image (·.image g) ⊆ T.faces := by
    intro f hf
    obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hf
    have mk' : ∀ i j k, T.F (g i) (g j) (g k) → ({i, j, k} : Finset (Fin 12)).image g ∈ T.faces :=
      fun i j k h => by rw [e3]; exact h.4
    simp only [icoFaces, Finset.mem_insert, Finset.mem_singleton] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mk' 0 1 2 (show T.F p1 p2 p3 by fcs)
    · exact mk' 0 1 5 (show T.F p1 p2 f3 by fcs)
    · exact mk' 0 2 4 (show T.F p1 p3 f2 by fcs)
    · exact mk' 0 4 6 (show T.F p1 f2 a1 by fcs)
    · exact mk' 0 5 6 (show T.F p1 f3 a1 by fcs)
    · exact mk' 1 2 3 (show T.F p2 p3 f1 by fcs)
    · exact mk' 1 3 7 (show T.F p2 f1 a2 by fcs)
    · exact mk' 1 5 7 (show T.F p2 f3 a2 by fcs)
    · exact mk' 2 3 8 (show T.F p3 f1 a3 by fcs)
    · exact mk' 2 4 8 (show T.F p3 f2 a3 by fcs)
    · exact mk' 3 7 9 (show T.F f1 a2 b1 by fcs)
    · exact mk' 3 8 9 (show T.F f1 a3 b1 by fcs)
    · exact mk' 4 6 10 (show T.F f2 a1 b2 by fcs)
    · exact mk' 4 8 10 (show T.F f2 a3 b2 by fcs)
    · exact mk' 5 6 11 (show T.F f3 a1 b3 by fcs)
    · exact mk' 5 7 11 (show T.F f3 a2 b3 by fcs)
    · exact mk' 6 10 11 (show T.F a1 b2 b3 by fcs)
    · exact mk' 7 9 11 (show T.F a2 b1 b3 by fcs)
    · exact mk' 8 9 10 (show T.F a3 b1 b2 by fcs)
    · exact mk' 9 10 11 (show T.F b1 b2 b3 by fcs)
  have hat : ∀ l, ∀ f ∈ T.faces, g l ∈ f → f ∈ icoFaces.image (·.image g) := fun l => match l with
    | 0 => fun f hf h => by
      rcases S0 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 0 1 2 (by decide)
      · exact mk 0 2 4 (by decide)
      · exact mk 0 4 6 (by decide)
      · exact mk 0 6 5 (by decide)
      · exact mk 0 5 1 (by decide)
    | 1 => fun f hf h => by
      rcases S1 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 1 0 2 (by decide)
      · exact mk 1 2 3 (by decide)
      · exact mk 1 3 7 (by decide)
      · exact mk 1 7 5 (by decide)
      · exact mk 1 5 0 (by decide)
    | 2 => fun f hf h => by
      rcases S2 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 2 0 1 (by decide)
      · exact mk 2 1 3 (by decide)
      · exact mk 2 3 8 (by decide)
      · exact mk 2 8 4 (by decide)
      · exact mk 2 4 0 (by decide)
    | 3 => fun f hf h => by
      rcases S3 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 3 1 2 (by decide)
      · exact mk 3 2 8 (by decide)
      · exact mk 3 8 9 (by decide)
      · exact mk 3 9 7 (by decide)
      · exact mk 3 7 1 (by decide)
    | 4 => fun f hf h => by
      rcases S4 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 4 0 2 (by decide)
      · exact mk 4 2 8 (by decide)
      · exact mk 4 8 10 (by decide)
      · exact mk 4 10 6 (by decide)
      · exact mk 4 6 0 (by decide)
    | 5 => fun f hf h => by
      rcases S5 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 5 0 1 (by decide)
      · exact mk 5 1 7 (by decide)
      · exact mk 5 7 11 (by decide)
      · exact mk 5 11 6 (by decide)
      · exact mk 5 6 0 (by decide)
    | 6 => fun f hf h => by
      rcases S6 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 6 0 4 (by decide)
      · exact mk 6 4 10 (by decide)
      · exact mk 6 10 11 (by decide)
      · exact mk 6 11 5 (by decide)
      · exact mk 6 5 0 (by decide)
    | 7 => fun f hf h => by
      rcases S7 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 7 1 3 (by decide)
      · exact mk 7 3 9 (by decide)
      · exact mk 7 9 11 (by decide)
      · exact mk 7 11 5 (by decide)
      · exact mk 7 5 1 (by decide)
    | 8 => fun f hf h => by
      rcases S8 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 8 2 3 (by decide)
      · exact mk 8 3 9 (by decide)
      · exact mk 8 9 10 (by decide)
      · exact mk 8 10 4 (by decide)
      · exact mk 8 4 2 (by decide)
    | 9 => fun f hf h => by
      rcases S9 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 9 3 7 (by decide)
      · exact mk 9 7 11 (by decide)
      · exact mk 9 11 10 (by decide)
      · exact mk 9 10 8 (by decide)
      · exact mk 9 8 3 (by decide)
    | 10 => fun f hf h => by
      rcases S10 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 10 4 6 (by decide)
      · exact mk 10 6 11 (by decide)
      · exact mk 10 11 9 (by decide)
      · exact mk 10 9 8 (by decide)
      · exact mk 10 8 4 (by decide)
    | 11 => fun f hf h => by
      rcases S11 f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 11 5 6 (by decide)
      · exact mk 11 6 10 (by decide)
      · exact mk 11 10 9 (by decide)
      · exact mk 11 9 7 (by decide)
      · exact mk 11 7 5 (by decide)
  have hall : icoFaces.image (·.image g) = T.faces := by
    refine T.eq_faces_of_closed hsub ⟨_, mk 0 1 2 (by decide)⟩ ?_
    intro f hf a ha b _ _ k hk hak _
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
    exact hat l k hk hak
  have gsurj : Function.Surjective g := by
    intro v
    obtain ⟨a, b, -, -, -, hf⟩ := T.exists_face v
    rw [← hall] at hf
    obtain ⟨f, -, e⟩ := Finset.mem_image.1 hf
    have hv : v ∈ f.image g := by rw [e]; simp
    obtain ⟨l, -, h⟩ := Finset.mem_image.1 hv
    exact ⟨l, h⟩
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 gsurj)),
    hall.symm, rfl, rfl, rfl⟩

end KeplerHand
