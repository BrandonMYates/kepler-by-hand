module

public import KeplerHand.Contracts.Ch5
public import KeplerHand.Contracts.Insertion

/-! Moving facts along `SphereTri.IsoTo`, and the consequences for the graphs of Chapter 5.
Everything about a face list is decidable, so it is proved by `decide +kernel`. -/

@[expose] public section

namespace KeplerHand
variable {n : ℕ}

/-- the degree of a label in a face list -/
def degF (L : Finset (Finset (Fin n))) (v : Fin n) : ℕ := (L.filter (v ∈ ·)).card
/-- adjacency of labels in a face list -/
def adjF (L : Finset (Finset (Fin n))) (a b : Fin n) : Prop := a ≠ b ∧ ∃ f ∈ L, a ∈ f ∧ b ∈ f
instance (L : Finset (Finset (Fin n))) (a b : Fin n) : Decidable (adjF L a b) := by
  unfold adjF; infer_instance

theorem mem_image_perm (σ : Equiv.Perm (Fin n)) (f : Finset (Fin n)) (v : Fin n) :
    σ v ∈ f.image σ ↔ v ∈ f := by simp

namespace SphereTri
variable {T : SphereTri n} {L : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}

theorem face_iff (h : T.faces = L.image (·.image σ)) (f : Finset (Fin n)) :
    f.image σ ∈ T.faces ↔ f ∈ L := by
  rw [h, Finset.mem_image]
  constructor
  · rintro ⟨g, hg, e⟩
    rwa [← Finset.image_injective σ.injective e]
  · exact fun hf => ⟨f, hf, rfl⟩

theorem deg_iso (h : T.faces = L.image (·.image σ)) (v : Fin n) : T.deg (σ v) = degF L v := by
  unfold deg degF
  rw [h, Finset.filter_image, Finset.card_image_of_injective _
    (Finset.image_injective σ.injective)]
  simp

theorem adj_iso (h : T.faces = L.image (·.image σ)) (a b : Fin n) :
    T.Adj (σ a) (σ b) ↔ adjF L a b := by
  unfold Adj adjF
  rw [h]
  simp

theorem excess_iso (h : T.faces = L.image (·.image σ)) : T.excess = ∑ v, (degF L v - 5) := by
  unfold excess
  rw [← Equiv.sum_comp σ]
  simp only [deg_iso h]

/-- An independent set of labels of total excess three contradicts `NoIndepThree`. -/
theorem not_indep_iso (h : T.faces = L.image (·.image σ)) (S : Finset (Fin n))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ adjF L a b) (h3 : 3 ≤ ∑ v ∈ S, (degF L v - 5)) :
    ¬ T.NoIndepThree := by
  intro hT
  have := hT (S.image σ) (by
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    rw [adj_iso h]; exact hS a' ha' b' hb')
  rw [Finset.sum_image (fun _ _ _ _ e => σ.injective e)] at this
  simp only [deg_iso h] at this
  omega

/-- Change of labels by an explicit permutation. -/
theorem IsoTo.trans {L' : Finset (Finset (Fin n))} (h : T.IsoTo L) (τ : Equiv.Perm (Fin n))
    (e : L.image (·.image τ) = L') : T.IsoTo L' := by
  obtain ⟨σ, h⟩ := h
  refine ⟨τ.symm.trans σ, ?_⟩
  rw [h, ← e, Finset.image_image]
  refine Finset.image_congr fun f _ => ?_
  ext x; simp

end SphereTri

/-! ### Chapter 5 -/

theorem isInsertion_of_iso {T : SphereTri 13} (h : T.IsoTo insertionFaces) : IsInsertion T := by
  obtain ⟨σ, h⟩ := h
  have key : degF insertionFaces 0 = 3 ∧ ∀ w, w ≠ 0 →
      (adjF insertionFaces 0 w → degF insertionFaces w = 6) ∧
      (¬ adjF insertionFaces 0 w → degF insertionFaces w = 5) := by decide +kernel
  refine ⟨σ 0, by rw [SphereTri.deg_iso h]; exact key.1, fun w hw => ?_⟩
  obtain ⟨w, rfl⟩ := σ.surjective w
  rw [SphereTri.adj_iso h, SphereTri.deg_iso h]
  exact key.2 w fun e => hw (by rw [e])

end KeplerHand
