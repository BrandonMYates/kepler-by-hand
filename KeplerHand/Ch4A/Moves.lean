module

public import KeplerHand.Ch4A.FlipFacts
public import KeplerHand.Ch4A.Tables.Defs
public import KeplerHand.Contracts.Ch4A
public import KeplerHand.Statements

/-! Small tools for the flips of Chapter 4. -/

@[expose] public section

namespace KeplerHand
open SphereTri Ch4A Ch4B

/-- close a goal `T.Tri _ _ _` with the same face in another order -/
macro "tri " h:term : tactic => `(tactic| first
  | exact $h
  | exact SphereTri.Tri.rot $h
  | exact SphereTri.Tri.rot (SphereTri.Tri.rot $h)
  | exact SphereTri.Tri.swap $h
  | exact SphereTri.Tri.swap (SphereTri.Tri.rot $h)
  | exact SphereTri.Tri.swap (SphereTri.Tri.rot (SphereTri.Tri.rot $h)))

theorem nm {a b c d : Fin 13} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) :
    a ∉ ({b, c, d} : Finset (Fin 13)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
/-- an inequality in the context, either way round -/
macro "ne!" : tactic => `(tactic| first | assumption | exact Ne.symm (by assumption))
macro "nm!" : tactic => `(tactic| exact nm (by ne!) (by ne!) (by ne!))

theorem tri_iso {T : SphereTri 13} {L : Finset (Finset (Fin 13))} {σ : Equiv.Perm (Fin 13)}
    (h : T.faces = L.image (·.image σ)) {a b c : Fin 13} :
    T.Tri (σ a) (σ b) (σ c) ↔ {a, b, c} ∈ L := by
  rw [← face_iff h]; simp [Tri, Finset.image_insert]

theorem not_viol' {T : SphereTri 13} (hI : T.NoIndepThree)
    (h7 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) {L : Finset (Finset (Fin 13))}
    {σ : Equiv.Perm (Fin 13)} (h : T.faces = L.image (·.image σ)) : ¬ Viol' L := by
  rintro (⟨a, ha, b, hab, hb⟩ | ⟨a, ha, b, hb, hab, c, hc, hac, hbc, hs⟩)
  · exact hab (σ.injective (h7 _ _ (by rw [deg_iso h, ha]) (by rw [deg_iso h, hb])))
  · refine not_indep_iso h {a, b, c} ?_ hs hI
    have sy : ∀ x y, adjF L x y → adjF L y x := fun x y ⟨h1, f, h2, h3, h4⟩ =>
      ⟨h1.symm, f, h2, h4, h3⟩
    have ir : ∀ x, ¬ adjF L x x := fun x h => h.1 rfl
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact ir _ | assumption | exact fun hh => absurd (sy _ _ hh) (by assumption)

theorem closed4 {T : SphereTri 13} {v a b c d : Fin 13} (h1 : T.Tri v a b) (h2 : T.Tri v b c)
    (h3 : T.Tri v c d) (h4 : T.Tri v d a) (hac : a ≠ c) (hbd : b ≠ d) : T.deg v ≤ 4 := by
  have k1 : ∀ e, T.Tri v a e → e = b ∨ e = d := fun e he => h1.two h4.swap hbd he
  have k2 : ∀ e, T.Tri v b e → e = a ∨ e = c := fun e he => h1.swap.two h2 hac he
  have k3 : ∀ e, T.Tri v c e → e = b ∨ e = d := fun e he => h2.swap.two h3 hbd he
  have k4 : ∀ e, T.Tri v d e → e = a ∨ e = c := fun e he => h4.two h3.swap hac he
  refine deg_le_of [(a, b), (b, c), (c, d), (d, a)] ?_
  have cl := link_closed4A ({a, b, c, d} : Finset (Fin 13)) (p := a) (by simp) h1 (by
    intro s t hst hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · have := k1 _ hst; tauto
    · have := k2 _ hst; tauto
    · have := k3 _ hst; tauto
    · have := k4 _ hst; tauto)
  intro s t hst
  have hs := cl s t hst
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · rcases k1 _ hst with rfl | rfl <;> simp
  · rcases k2 _ hst with rfl | rfl <;> simp
  · rcases k3 _ hst with rfl | rfl <;> simp
  · rcases k4 _ hst with rfl | rfl <;> simp

/-- A low vertex cannot see `Q,v,R` in a row and also the edge `P w`. -/
theorem dist4 {T : SphereTri 13} {z P Q v R w : Fin 13} (h1 : T.Tri z Q v) (h2 : T.Tri z v R)
    (h3 : T.Tri z P w) (hQR : Q ≠ R) (hPQ : P ≠ Q) (hPv : P ≠ v) (hPR : P ≠ R)
    (hf : ¬ T.Tri z P Q) (dz : T.deg z ≤ 4) : False := by
  obtain ⟨a, hav, ha, -⟩ := h1.other
  obtain ⟨b, hbw, hb, -⟩ := h3.other
  have hPa : P ≠ a := by rintro rfl; exact hf ha.swap
  have key : ({{z, P, b}, {z, P, w}, {z, Q, a}, {z, Q, v}, {z, v, R}} :
      Finset (Finset (Fin 13))).card ≤ T.deg z := by
    rw [deg_eq_card]
    refine Finset.card_le_card ?_
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rw [Finset.mem_filter]
    rcases hf with rfl | rfl | rfl | rfl | rfl
    exacts [⟨hb, by simp⟩, ⟨h3, by simp⟩, ⟨ha, by simp⟩, ⟨h1, by simp⟩, ⟨h2, by simp⟩]
  have zP := h3.ne.1.symm
  have zQ := h1.ne.1.symm
  have h5 : ({{z, P, b}, {z, P, w}, {z, Q, a}, {z, Q, v}, {z, v, R}} :
      Finset (Finset (Fin 13))).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact ne3 zQ h1.ne.2.1 hQR
    · exact ⟨ne3' ha.ne.2.2.symm ha.ne.2.1.symm hav, ne3 zQ h1.ne.2.1 hQR⟩
    · exact ⟨ne3 zP hPQ hPa, ne3 zP hPQ hPv, ne3 zP hPv hPR⟩
    · exact ⟨ne3' hb.ne.2.2.symm hb.ne.2.1.symm hbw, ne3 zP hPQ hPa, ne3 zP hPQ hPv,
        ne3 zP hPv hPR⟩
  omega

end KeplerHand
