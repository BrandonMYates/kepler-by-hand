module

public import KeplerHand.Ch4A.Marking
public import KeplerHand.Ch4B.Table

/-! Chapter 4, "What a flip can produce": flips with two low opposites. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n}

theorem Tri.perm {a b c d e f : Fin n} (h : T.Tri a b c)
    (p : ({a, b, c} : Finset (Fin n)) = {d, e, f}) : T.Tri d e f := by
  unfold Tri at *; rwa [← p]

/-- Two low vertices opposite the same edge are not adjacent, unless an end of the edge has
degree three. -/
theorem low_opp4A {P Q X Y : Fin n} (hx : T.Tri P Q X) (hy : T.Tri P Q Y) (hXY : X ≠ Y)
    (hP : 4 ≤ T.deg P) (hQ : 4 ≤ T.deg Q) (dX : T.deg X ≤ 4) : ¬ T.Adj X Y := by
  -- a face `X P Y` closes the link of `P`
  have close : ∀ P Q : Fin n, T.Tri P Q X → T.Tri P Q Y → 4 ≤ T.deg P → ¬ T.Tri X P Y := by
    intro P Q hx hy hP hf
    have hf' := hf.rot
    have h1 : ∀ e, T.Tri P X e → e = Q ∨ e = Y := fun e he =>
      hx.swap.two hf'.swap hy.ne.2.1 he
    have h2 : ∀ e, T.Tri P Y e → e = Q ∨ e = X := fun e he =>
      hy.swap.two hf' hx.ne.2.1 he
    have h3 : ∀ e, T.Tri P Q e → e = X ∨ e = Y := fun e he => hx.two hy hXY he
    have := deg_le_of [(Q, X), (Q, Y), (X, Y)] (v := P) (T := T) (by
      have cl := link_closed4A ({Q, X, Y} : Finset (Fin n)) (p := Q) (by simp) hx (by
        intro a b hab ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl
        · have := h3 _ hab; tauto
        · have := h1 _ hab; tauto
        · have := h2 _ hab; tauto)
      intro a b hab
      have ha := cl a b hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · rcases h3 _ hab with rfl | rfl <;> simp
      · rcases h1 _ hab with rfl | rfl <;> simp
      · rcases h2 _ hab with rfl | rfl <;> simp)
    simp at this; omega
  intro hadj
  have c1 := close P Q hx hy hP
  have c2 := close Q P (hx.rot.rot.swap.rot.rot.perm (by ext; simp; tauto))
    (hy.perm (by ext; simp; tauto)) hQ
  obtain ⟨c, hc⟩ := hadj.tri
  obtain ⟨d, hdc, hd, -⟩ := hc.other
  have hPQ : T.Tri X P Q := hx.rot.rot
  obtain ⟨a, haQ, ha, -⟩ := hPQ.other
  obtain ⟨b, hbP, hb, -⟩ := hPQ.swap.other
  have nX := hx.ne
  have nY := hy.ne
  have hcP : c ≠ P := by rintro rfl; exact c1 hc.swap
  have hcQ : c ≠ Q := by rintro rfl; exact c2 hc.swap
  have hdP : d ≠ P := by rintro rfl; exact c1 hd.swap
  have hdQ : d ≠ Q := by rintro rfl; exact c2 hd.swap
  have haY : a ≠ Y := by rintro rfl; exact c1 ha
  have hbY : b ≠ Y := by rintro rfl; exact c2 hb
  have key : ({{X, P, Q}, {X, P, a}, {X, Q, b}, {X, Y, c}, {X, Y, d}} :
      Finset (Finset (Fin n))).card ≤ T.deg X := by
    rw [deg_eq_card]
    refine Finset.card_le_card ?_
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rw [Finset.mem_filter]
    rcases hf with rfl | rfl | rfl | rfl | rfl
    exacts [⟨hPQ, by simp⟩, ⟨ha, by simp⟩, ⟨hb, by simp⟩, ⟨hc, by simp⟩, ⟨hd, by simp⟩]
  have hPX := nX.2.2
  have hQX := nX.2.1
  have hPY := nY.2.2
  have hQY := nY.2.1
  have h5 : ({{X, P, Q}, {X, P, a}, {X, Q, b}, {X, Y, c}, {X, Y, d}} :
      Finset (Finset (Fin n))).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact ne3' hc.ne.2.2.symm hc.ne.2.1.symm hdc.symm
    · exact ⟨ne3 hQX hQY hcQ.symm, ne3 hQX hQY hdQ.symm⟩
    · exact ⟨ne3 hPX nX.1 hbP.symm, ne3 hPX hPY hcP.symm, ne3 hPX hPY hdP.symm⟩
    · exact ⟨ne3' hQX nX.1.symm haQ.symm, ne3 hPX nX.1 hbP.symm, ne3 hPX hPY hcP.symm,
        ne3 hPX hPY hdP.symm⟩
  omega

theorem canFlip_of_low {P Q X Y : Fin n} (hx : T.Tri P Q X) (hy : T.Tri P Q Y) (hXY : X ≠ Y)
    (hP : 4 ≤ T.deg P) (hQ : 4 ≤ T.deg Q) (dX : T.deg X ≤ 4) : T.CanFlip P Q X Y :=
  ⟨hx.ne.1, hXY, hx, hy, low_opp4A hx hy hXY hP hQ dX⟩

namespace CanFlip
variable {P Q X Y : Fin n} (h : T.CanFlip P Q X Y)
include h

theorem excess_low (hX : T.deg X ≤ 4) (hY : T.deg Y ≤ 4) :
    h.flip.excess + ((if 6 ≤ T.deg P then 1 else 0) + if 6 ≤ T.deg Q then 1 else 0) = T.excess := by
  have e : ∀ v, (h.flip.deg v - 5) + ((if v = P then (if 6 ≤ T.deg P then 1 else 0) else 0) +
      if v = Q then (if 6 ≤ T.deg Q then 1 else 0) else 0) = T.deg v - 5 := by
    intro v
    have := h.pq; have := h.xy; have := h.px; have := h.py; have := h.qx; have := h.qy
    by_cases vP : v = P
    · subst vP; have := h.deg_P; simp only [ite_true, ite_eq_right h.pq]; split_ifs <;> omega
    by_cases vQ : v = Q
    · subst vQ; have := h.deg_Q; simp only [ite_true, ite_eq_right vP]; split_ifs <;> omega
    simp only [ite_eq_right vP, ite_eq_right vQ]
    by_cases vX : v = X
    · subst vX; have := h.deg_X; omega
    by_cases vY : v = Y
    · subst vY; have := h.deg_Y; omega
    rw [h.deg_other vP vQ vX vY]; omega
  unfold excess
  rw [← Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

theorem tri_old {a b c : Fin n} (ht : T.Tri a b c)
    (hn : P ∉ ({a, b, c} : Finset (Fin n)) ∨ Q ∉ ({a, b, c} : Finset (Fin n))) :
    h.flip.Tri a b c := h.old_mem ht hn

/-- The independent-set restriction survives a flip with low opposites, if at most one end
of the edge stays high. -/
theorem noIndep (hT : T.NoIndepThree) (hX : T.deg X ≤ 4) (hY : T.deg Y ≤ 4)
    (hPQ : T.deg P ≤ 6 ∨ T.deg Q ≤ 6) : h.flip.NoIndepThree := by
  have hdeg : ∀ u, 6 ≤ h.flip.deg u → h.flip.deg u ≤ T.deg u := by
    intro u hu
    by_cases vP : u = P
    · subst vP; have := h.deg_P; omega
    by_cases vQ : u = Q
    · subst vQ; have := h.deg_Q; omega
    by_cases vX : u = X
    · subst vX; have := h.deg_X; omega
    by_cases vY : u = Y
    · subst vY; have := h.deg_Y; omega
    rw [h.deg_other vP vQ vX vY]
  intro S hS
  have h1 : ∑ v ∈ S, (h.flip.deg v - 5) = ∑ v ∈ S.filter (6 ≤ h.flip.deg ·), (h.flip.deg v - 5) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> omega
  rw [h1]
  refine le_trans (Finset.sum_le_sum (g := fun v => T.deg v - 5) fun v hv => ?_)
    (hT (S.filter (6 ≤ h.flip.deg ·)) ?_)
  · have := hdeg v (Finset.mem_filter.1 hv).2; omega
  · intro a ha b hb hab
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
    refine hS a ha b hb (h.adj_flip.2 (.inl ⟨hab, ?_⟩))
    have := h.deg_P
    have := h.deg_Q
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

end CanFlip
end SphereTri

/-- Undoing a flip in a face list. -/
theorem faces_back {T : SphereTri 13} {L : Finset (Finset (Fin 13))} {σ : Equiv.Perm (Fin 13)}
    {x y p q : Fin 13} (h : T.CanFlip (σ p) (σ q) (σ x) (σ y))
    (hσ : h.flip.faces = L.image (·.image σ)) :
    T.faces = (Ch4B.flipL L x y p q).image (·.image σ) := by
  rw [← h.flip_back, SphereTri.flipFaces, hσ, Ch4B.flipL, Finset.image_union,
    Finset.image_sdiff _ _ (Finset.image_injective σ.injective)]
  simp only [Finset.image_insert, Finset.image_singleton]

end KeplerHand
