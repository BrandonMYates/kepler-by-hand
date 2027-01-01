module

public import KeplerHand.Ch5.AdjFour
public import KeplerHand.Graph.Count

/-! Chapter 5, a degree-three vertex: "If there is just one exception use (A2) at a high vertex.
It gives `2d - 1 ≤ 11`, with equality excluded by the ear argument there."

At equality `d = 6`, the exception `X` is on the link `R` of `A`, no member of `R` is high, and
five vertices `O` remain, with 14 = 2·7 for the sum of their inner degrees (a pentagon with two
diagonals). Only the merger `w`, the neighbor of `X` in `O`, can meet three members of `R`, so
only it can have inner degree two. In a pentagon there would be two nonadjacent ears; here this is
read off the link of `w`. -/

@[expose] public section

namespace KeplerHand
open SphereTri

theorem no_one_four (hN : NoSepTriangle) (hC : FourCycleTwo 12) (hR : RingCount 12)
    {T : SphereTri 12} {X : Fin 12} (hX : T.deg X = 4) (h5 : ∀ v, v ≠ X → 5 ≤ T.deg v) :
    False := by
  classical
  have only : ∀ v, T.deg v = 4 → v = X := fun v h => by
    by_contra hv; have := h5 v hv; omega
  have low : T.FewLow := by
    refine ⟨fun v => ?_, ?_⟩
    · by_cases h : v = X
      · rw [h, hX]
      · have := h5 v h; omega
    · refine le_trans (Finset.card_le_card (t := {X}) fun v hv => ?_) (by simp)
      simpa using only v (Finset.mem_filter.1 hv).2
  have hF : T.Flag := noSep_flag hN (by omega) low
  have h60 : ∑ v, T.deg v = 60 := by have := T.sum_deg; omega
  obtain ⟨A, hA⟩ : ∃ A, 6 ≤ T.deg A := by
    by_contra h
    push Not at h
    have h1 := Finset.add_sum_erase Finset.univ T.deg (Finset.mem_univ X)
    have h2 : ∑ v ∈ Finset.univ.erase X, T.deg v ≤ (Finset.univ.erase X : Finset (Fin 12)).card * 5 :=
      Finset.sum_le_card_nsmul _ _ _ fun v _ => by have := h v; omega
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hAX : A ≠ X := by rintro rfl; omega
  have cnt := hR T low A hA
  set R := Finset.univ.filter (T.Adj A) with hRdef
  have memR : ∀ {v}, v ∈ R ↔ T.Adj A v := by simp [hRdef]
  have hx1 : (Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := {X}) fun v hv => ?_) (by simp)
    simpa using only v (Finset.mem_filter.1 hv).2.2
  have dA : T.deg A = 6 := by omega
  have k0 : ∑ v ∈ R, (T.deg v - 5) = 0 := by omega
  have hAadj : T.Adj A X := by
    by_contra h
    have : (Finset.univ.filter fun v => T.Adj A v ∧ T.deg v = 4) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun v _ hv => h (only v hv.2 ▸ hv.1)
    rw [this, Finset.card_empty] at cnt
    omega
  have cR : R.card = 6 := by
    have := T.k_eq_card Finset.univ A
    rw [T.k_univ, dA] at this
    exact this.symm
  have dR : ∀ v ∈ R, v ≠ X → T.deg v = 5 := fun v hv hvX => by
    have := h5 v hvX
    have := Finset.sum_eq_zero_iff.1 k0 v hv
    omega
  have AR : A ∉ R := fun h => (memR.1 h).1 rfl
  -- the vertices outside
  set O := (insert A R)ᶜ with hO
  have cO : O.card = 5 := by
    rw [hO, Finset.card_compl, Finset.card_insert_of_notMem AR, cR, Fintype.card_fin]
  have memO : ∀ {v}, v ∈ O ↔ v ≠ A ∧ ¬ T.Adj A v := by intro v; simp [hO, memR]
  have deg_split : ∀ v, T.deg v = (if T.Adj v A then 1 else 0) + T.k R v + T.k O v := by
    intro v
    rw [← T.k_compl (insert A R) v, ← hO, Finset.insert_eq, T.k_union _ _ _ (by simpa using AR)]
    congr 2
    rw [T.k_eq_card, Finset.filter_singleton]
    split_ifs <;> simp
  -- inside the link
  have two : ∀ v ∈ R, ∃ p q, p ≠ q ∧ T.F A v p ∧ T.F A v q ∧ ∀ x ∈ R, T.Adj v x → x = p ∨ x = q := by
    intro v hv
    obtain ⟨p, hp⟩ := (memR.1 hv).face
    obtain ⟨q, hqp, hq⟩ := hp.other
    refine ⟨p, q, hqp.symm, hp, hq, fun x hx h => hp.two hq hqp (hF.F (memR.1 hv) h (memR.1 hx))⟩
  have kR : ∀ v ∈ R, T.k R v = 2 := by
    intro v hv
    obtain ⟨p, q, hpq, hp, hq, hall⟩ := two v hv
    rw [T.k_eq_card, Finset.card_eq_two]
    refine ⟨p, q, hpq, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => hall x h.1 h.2
    · rintro (rfl | rfl)
      exacts [⟨memR.2 hp.swap.adj, hp.adj'⟩, ⟨memR.2 hq.swap.adj, hq.adj'⟩]
  have kO : ∀ v ∈ R, T.k O v + 3 = T.deg v := by
    intro v hv
    have := deg_split v
    rw [kR v hv, ite_eq_left (memR.1 hv).symm] at this
    omega
  have sR : ∑ v ∈ R, T.deg v = 29 := by
    rw [← Finset.add_sum_erase R _ (memR.2 hAadj), hX, Finset.sum_congr rfl (g := fun _ => 5)
      fun v hv => dR v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv), Finset.sum_const,
      Finset.card_erase_of_mem (memR.2 hAadj), cR]
    rfl
  have sRO : ∑ v ∈ R, T.k O v = 11 := by
    have h1 := Finset.sum_congr rfl kO
    rw [Finset.sum_add_distrib, sR, Finset.sum_const, cR] at h1
    simp at h1; omega
  have sO : ∑ v ∈ O, T.deg v = 25 := by
    have h1 := Finset.sum_add_sum_compl (insert A R) T.deg
    rw [← hO, h60, Finset.sum_insert AR, dA, sR] at h1
    omega
  have sOO : ∑ w ∈ O, T.k O w = 14 := by
    have h1 : ∑ w ∈ O, T.deg w = ∑ w ∈ O, (T.k R w + T.k O w) :=
      Finset.sum_congr rfl fun w hw => by
        rw [deg_split w, ite_eq_right fun h => (memO.1 hw).2 h.symm, zero_add]
    rw [Finset.sum_add_distrib, sO, ← T.sum_k_comm, sRO] at h1
    omega
  -- the link of `X`
  obtain ⟨r, X1⟩ := hAadj.symm.face
  obtain ⟨w, s, X2, X3, X4, nX, aX⟩ := link4 hX X1
  nd nX
  obtain ⟨⟨x1, x2, x3⟩, ⟨x4, x5⟩, x6⟩ := nX
  have nbX : ∀ {x}, T.Adj X x → x = A ∨ x = r ∨ x = w ∨ x = s := by
    rintro x ⟨hne, f, hf, hv, hxf⟩
    rcases aX f hf hv with rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxf <;>
      rcases hxf with h | h | h <;> simp [h] at hne ⊢
  have hrs : ¬ T.Adj r s := fun h => by
    rcases X1.swap.two X2 (Ne.symm x2) (hF.F X2.adj h X4.adj) with e | e
    exacts [x3 e.symm, x6 e.symm]
  have hAw : ¬ T.Adj A w := fun h => by
    rcases X1.two X4.swap (Ne.symm x5) (hF.F X1.adj h X3.adj) with e | e
    exacts [x4 e.symm, x6 e]
  have wO : w ∈ O := memO.2 ⟨Ne.symm x2, hAw⟩
  -- three neighbors on `R` only at `w`
  have pair : ∀ v ∈ O, ∀ a ∈ R, ∀ b ∈ R, a ≠ b → T.Adj v a → T.Adj v b → ¬ T.Adj a b →
      v = w ∧ T.Adj X a ∧ T.Adj X b := by
    intro v hv a ha b hb hab h1 h2 h3
    obtain ⟨y, dy, y1, y2, y3, y4⟩ := hC T low A a v b (memO.1 hv).1.symm hab (memR.1 ha) h1.symm h2
      (memR.1 hb).symm (memO.1 hv).2 h3
    obtain rfl := only y dy
    refine ⟨?_, y2, y4⟩
    rcases nbX y3 with h | h | h | h
    · exact absurd h (memO.1 hv).1
    · exact absurd (h ▸ X1.adj') (memO.1 hv).2
    · exact h
    · exact absurd (h ▸ X4.swap.adj') (memO.1 hv).2
  have hk2 : ∀ v ∈ O, v ≠ w → T.k R v ≤ 2 := by
    intro v hv hvw
    by_contra h
    rw [T.k_eq_card] at h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
    obtain ⟨ha, va⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, vb⟩ := Finset.mem_filter.1 hb
    obtain ⟨hc, vc⟩ := Finset.mem_filter.1 hc
    have ab : T.Adj a b := by
      by_contra h; exact hvw (pair v hv a ha b hb hab va vb h).1
    have ac : T.Adj a c := by
      by_contra h; exact hvw (pair v hv a ha c hc hac va vc h).1
    have bc : T.Adj b c := by
      by_contra h; exact hvw (pair v hv b hb c hc hbc vb vc h).1
    -- the edges `a b`, `a c`, `b c` lie on faces with `A` and with `v`
    have a1 := hF.F ab (memR.1 hb).symm (memR.1 ha).symm
    have a2 := hF.F ab vb.symm va.symm
    have a3 := hF.F ab bc ac
    rcases a1.two a2 (memO.1 hv).1 a3 with e | e
    · exact AR (e ▸ hc)
    · exact vc.1 e.symm
  have XR : X ∈ R := memR.2 hAadj
  have hO5 : ∀ v ∈ O, T.k R v + T.k O v = T.deg v ∧ 5 ≤ T.deg v := by
    intro v hv
    refine ⟨?_, h5 v fun h => (memO.1 hv).2 (h ▸ hAadj)⟩
    have := deg_split v
    rw [ite_eq_right fun h => (memO.1 hv).2 h.symm] at this
    omega
  have hge : ∀ v ∈ O.erase w, 3 ≤ T.k O v := fun v hv => by
    have h1 := hO5 v (Finset.mem_of_mem_erase hv)
    have h2 := hk2 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
    omega
  have cOw : (O.erase w).card = 4 := by rw [Finset.card_erase_of_mem wO, cO]
  have hsplit : T.k O w + ∑ v ∈ O.erase w, T.k O v = 14 :=
    (Finset.add_sum_erase O (fun v => T.k O v) wO).trans sOO
  have hge' : 4 * 3 ≤ ∑ v ∈ O.erase w, T.k O v := by
    rw [← cOw, ← smul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hge
  have hwX : T.Adj w X := X3.adj.symm
  have hRw : T.k R w ≤ 3 := by
    rw [T.k_eq_card]
    refine le_trans (Finset.card_le_card (t := {X, r, s}) fun a ha => ?_) Finset.card_le_three
    obtain ⟨ha, wa⟩ := Finset.mem_filter.1 ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases e : a = X
    · exact .inl e
    have hXa : T.Adj X a := by
      by_contra h
      exact h (pair w wO X XR a ha (Ne.symm e) hwX wa h).2.2
    rcases nbX hXa with h | h | h | h
    · exact absurd h (memR.1 ha).1.symm
    · exact .inr (.inl h)
    · exact absurd h wa.1.symm
    · exact .inr (.inr h)
  obtain ⟨w1, w2⟩ := hO5 w wO
  have dw : T.deg w = 5 := by omega
  have kw : T.k O w = 2 := by omega
  have h3 : ∀ v ∈ O.erase w, T.k O v = 3 := by
    intro v hv
    have e1 : T.k O v + ∑ u ∈ (O.erase w).erase v, T.k O u = ∑ u ∈ O.erase w, T.k O u :=
      Finset.add_sum_erase (O.erase w) (fun v => T.k O v) hv
    have e2 : 3 * 3 ≤ ∑ u ∈ (O.erase w).erase v, T.k O u := by
      have c3 : ((O.erase w).erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, cOw]
      calc 3 * 3 = ((O.erase w).erase v).card • 3 := by rw [c3]; rfl
        _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ fun x hx => hge x (Finset.mem_of_mem_erase hx)
    have := hge v hv
    omega
  -- the link of the merger: `r, X, s, p, q`
  obtain ⟨s', p, q, W2, W3, W4, W5, nW, -⟩ := link5 dw (show T.F w r X by fx X2)
  nd nW
  obtain ⟨⟨y1, y2, y3, y4⟩, ⟨y5, y6, y7⟩, ⟨y8, y9⟩, y10⟩ := nW
  obtain rfl : s = s' := (show T.F w X r by fx X2).uniq (by fx X3) W2 (Ne.symm x5) (Ne.symm y2)
  have inO : ∀ {v}, T.Adj w v → v ≠ X → v ≠ r → v ≠ s → v ∈ O := by
    intro v h h1 h2 h3
    refine memO.2 ⟨fun e => hAw (e ▸ h.symm), fun hA => ?_⟩
    have hXa : T.Adj X v := by
      by_contra h'
      exact h' (pair w wO X XR v (memR.2 hA) (Ne.symm h1) hwX h h').2.2
    rcases nbX hXa with h' | h' | h' | h'
    exacts [hA.1 h'.symm, h2 h', h.1 h'.symm, h3 h']
  have pO : p ∈ O := inO W4.adj (Ne.symm y6) (Ne.symm y3) (Ne.symm y8)
  have qO : q ∈ O := inO W5.adj (Ne.symm y7) (Ne.symm y4) (Ne.symm y9)
  have pq := W4.adj'
  have wpq : O.filter (T.Adj w) = {p, q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨pO, W4.adj⟩, Finset.mem_filter.2 ⟨qO, W5.adj⟩]
    · rw [← T.k_eq_card, kw, Finset.card_pair y10]
  -- the two vertices off the merger are joined to `p`, which is then no ear and too full
  have full : O.erase p ⊆ O.filter (T.Adj p) := by
    intro y hy
    obtain ⟨hyp, hyO⟩ := Finset.mem_erase.1 hy
    refine Finset.mem_filter.2 ⟨hyO, ?_⟩
    by_cases h1 : y = w
    · rw [h1]; exact W4.adj.symm
    by_cases h2 : y = q
    · rw [h2]; exact pq
    have hwy : ¬ T.Adj w y := fun h => by
      have : y ∈ O.filter (T.Adj w) := Finset.mem_filter.2 ⟨hyO, h⟩
      rw [wpq] at this; simp [hyp, h2] at this
    have ky := h3 y (Finset.mem_erase.2 ⟨h1, hyO⟩)
    rw [T.k_eq_card] at ky
    have sub : O.filter (T.Adj y) ⊆ (O.erase w).erase y := by
      intro x hx
      obtain ⟨hx, hyx⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_erase.2 ⟨hyx.1.symm, Finset.mem_erase.2 ⟨fun e => hwy (e ▸ hyx).symm, hx⟩⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [ky, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h1, hyO⟩), cOw])
    have : p ∈ O.filter (T.Adj y) := by
      rw [eq]
      exact Finset.mem_erase.2 ⟨Ne.symm hyp, Finset.mem_erase.2 ⟨W4.1, pO⟩⟩
    exact (Finset.mem_filter.1 this).2.symm
  have := Finset.card_le_card full
  rw [Finset.card_erase_of_mem pO, cO, ← T.k_eq_card, h3 p (Finset.mem_erase.2 ⟨W4.1, pO⟩)] at this
  omega

end KeplerHand
