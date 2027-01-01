module

public import KeplerHand.Ch4B.OneRing

/-! Excess one or two on twelve vertices, with no separating triangle and no degree three
(Chapter 4, "One degree-three vertex `T` and one degree-four `X`", `r ≤ 1`): the excess is two, both
high vertices have degree six, and what each of them sees on its ring. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
open Finset Ring
variable {T : SphereTri 12}
namespace Twelve
variable (h : Twelve T)
include h

section
variable {U : Fin 12} {r w : ZMod 6 → Fin 12} (hR : T.Ring U r w)
include hR

/-- every third is a third at a vertex of the ring that is not low -/
theorem img (i : ZMod 6) : w i ∈ (univ.filter fun i => ¬ T.deg (r i) = 4).image w := by
  by_cases hi : T.deg (r i) = 4
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    rw [hR.deg_merge (by norm_num) j hi]
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, fun hj => h.hlow hR.cyc j hj hi⟩)
  · exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hi⟩)

theorem image_card : (univ.image w).card + (univ.filter fun i => T.deg (r i) = 4).card ≤ 6 := by
  have h1 : (univ.image w).card ≤ (univ.filter fun i => ¬ T.deg (r i) = 4).card := by
    refine le_trans (card_le_card ?_) (card_image_le (s := univ.filter fun i => ¬ T.deg (r i) = 4) (f := w))
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact h.img hR i
  have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod 6))) (fun i => T.deg (r i) = 4)
  rw [card_univ, ZMod.card] at this
  omega

/-- The vertices not known from the ring, when no vertex of the ring is high, meet only thirds. -/
theorem nbr_third (hr : ∀ i, T.deg (r i) ≤ 5) {m x : Fin 12} (hm : m ∉ known T U r w) (hx : T.Adj m x)
    (hxk : x ∈ known T U r w) : x ∈ univ.image w := by
  have mU : m ≠ U := fun e => hm (by rw [e]; simp [known])
  have mr : ∀ i, m ≠ r i := fun i e => hm (by rw [e]; simp [known])
  have mw : ∀ i, m ≠ w i := fun i e => hm (by
    rw [e, known, mem_insert, mem_union]; exact .inr (.inl (h.img hR i)))
  rcases mem_known hxk with e | ⟨i, rfl⟩ | ⟨i, -, rfl⟩
  · subst e
    obtain ⟨i, e⟩ := hR.cyc.of_adj hx.symm
    exact absurd e (mr i)
  · exfalso
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    have h5 := hr (j + 1)
    have h4 := h.four (r (j + 1))
    have d : T.deg (r (j + 1)) = 4 ∨ T.deg (r (j + 1)) = 5 := by omega
    rcases d with d | d
    · rcases hR.nb4 (by norm_num) j d hx.symm with e | e | e | e
      exacts [mU e, mr _ e, mr _ e, mw _ e]
    · rcases hR.nb5 (by norm_num) j d hx.symm with e | e | e | e | e
      exacts [mU e, mr _ e, mr _ e, mw _ e, mw _ e]
  · exact mem_image_of_mem _ (mem_univ _)

theorem known_mem_w (i : ZMod 6) : w i ∈ known T U r w := by
  rw [known, mem_insert, mem_union]; exact .inr (.inl (h.img hR i))

omit h hR in
theorem known_mem_r (i : ZMod 6) : r i ∈ known T U r w := by simp [known]

omit h hR in
theorem known_mem_U : U ∈ known T U r w := by simp [known]

/-- With a high vertex on the ring some vertex is not known. -/
theorem outer' (hU : 6 ≤ T.deg U) (i : ZMod 6) (hi : 6 ≤ T.deg (r i)) :
    ∃ y, T.Tri (r i) (w i) y ∧ T.Tri (r i) y (w (5 + i)) ∧ y ≠ U ∧ (∀ i, y ≠ r i) ∧ ∀ i, y ≠ w i := by
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := h.outer (hR.rot i) hU (by simpa using hi)
  refine ⟨y, by simpa using h1, by simpa using h2, h3, fun j => ?_, fun j => ?_⟩
  · simpa using h4 (j - i)
  · simpa using h5 (j - i)

omit hR in
theorem not_known {y : Fin 12} (h1 : y ≠ U) (h2 : ∀ i, y ≠ r i) (h3 : ∀ i, y ≠ w i) : y ∉ known T U r w :=
  fun hy => by
    rcases mem_known hy with e | ⟨i, e⟩ | ⟨i, -, e⟩
    exacts [h1 e, h2 i e, h3 i e]

/-- One low vertex on the ring, `r i₀`. "Indeed one ear in its pentagon is the merger, the other the
exterior low. The other high has four polygon neighbors, so sees this exterior low." -/
theorem case_one (hU : T.deg U = 6) (hc : (univ.filter fun i => T.deg (r i) = 4).card = 1) :
    T.excess = 2 ∧ ∃ i₀, One T U (fun i => r (i + i₀)) (fun i => w (i + i₀)) ∧ T.deg (r i₀) = 4 ∧
      ∃ k : ZMod 6, (k = 2 ∨ k = 3) ∧ T.deg (w (k + i₀)) = 4 ∧
        ∃ V, 6 ≤ T.deg V ∧ V ≠ U ∧ ¬ T.Adj U V ∧ T.Adj V (w (k + i₀)) := by
  have hk := hR.known_card h.flag le_rfl (h.hw6 hR hU.ge)
  rw [hc] at hk
  have hall : known T U r w = univ := by
    rw [← card_eq_iff_eq_univ, Fintype.card_fin]; omega
  have hr5 : ∀ i, T.deg (r i) ≤ 5 := fun i => by
    by_contra hi
    obtain ⟨y, -, -, h1, h2, h3⟩ := h.outer' hR hU.ge i (by omega)
    exact h.not_known h1 h2 h3 (hall ▸ mem_univ y)
  obtain ⟨i₀, hi₀⟩ := card_eq_one.1 hc
  have l0 : T.deg (r i₀) = 4 := by
    have : i₀ ∈ univ.filter fun i => T.deg (r i) = 4 := by rw [hi₀]; simp
    exact (mem_filter.1 this).2
  have o : One T U (fun i => r (i + i₀)) fun i => w (i + i₀) := by
    refine ⟨hR.rot i₀, by simpa using l0, fun i hi => ?_, fun x => ?_⟩
    · have h1 := hr5 (i + i₀)
      have h2 := h.four (r (i + i₀))
      have h3 : T.deg (r (i + i₀)) ≠ 4 := fun e => by
        have : i + i₀ ∈ univ.filter fun i => T.deg (r i) = 4 := mem_filter.2 ⟨mem_univ _, e⟩
        rw [hi₀, mem_singleton] at this
        exact hi (by linear_combination this)
      omega
    · rcases mem_known (show x ∈ known T U r w by rw [hall]; exact mem_univ x) with e | ⟨i, e⟩ | ⟨i, -, e⟩
      · exact .inl e
      · exact .inr (.inl ⟨i - i₀, by simpa using e⟩)
      · exact .inr (.inr ⟨i - i₀, by simpa using e⟩)
  have l00 := l0
  refine (fun hh : T.excess = 2 ∧ ∃ k : ZMod 6, (k = 2 ∨ k = 3) ∧ T.deg (w (k + i₀)) = 4 ∧
        ∃ V, 6 ≤ T.deg V ∧ V ≠ U ∧ ¬ T.Adj U V ∧ T.Adj V (w (k + i₀)) =>
      ⟨hh.1, i₀, o, l00, hh.2⟩) ?_
  clear hc hk hall hr5 hi₀
  revert o
  generalize hr' : (fun i => r (i + i₀)) = r'
  generalize hw' : (fun i => w (i + i₀)) = w'
  have ew : ∀ k, w (k + i₀) = w' k := fun k => by rw [← hw']
  simp only [ew]
  intro o
  clear l0 l00 hR hr' hw' ew
  have wU := o.ring.wU
  have wr := h.wr o.ring
  have low1 := sum1 (f := fun v => 5 - T.deg v) (r' 0)
  rw [T.deficit12] at low1
  have := h.exc
  have l0 := o.l0
  have he : T.excess = 1 ∨ T.excess = 2 := by simp only [l0] at low1; omega
  rcases he with he | he
  · exfalso
    refine One.absurd1 h o hU.ge fun i => ?_
    have s1 := sum2 (f := fun v => 5 - T.deg v) (wr i 0)
    have s2 := sum2 (f := fun v => T.deg v - 5) (wU i)
    rw [T.deficit12] at s1
    unfold excess at he
    rw [he] at s2
    simp only [excess, he, l0, hU] at s1 s2
    omega
  refine ⟨he, ?_⟩
  have h6 : ∀ v, T.deg v ≤ 6 := fun v => by
    by_contra hv
    have hne : v ≠ U := by rintro rfl; omega
    have := h.high_seven hne (by omega); omega
  have hh : ∀ (w : ZMod 6 → Fin 12), (∀ i, w i ≠ U) → (∀ i j, i ≠ 5 → j ≠ 5 → i ≠ j → w i ≠ w j) →
      ∀ i j, i ≠ 5 → j ≠ 5 → i ≠ j → 6 ≤ T.deg (w i) → T.deg (w j) ≤ 5 := fun w wU wn i j hi hj hij hd =>
    h.highs (wU i).symm (wU j).symm (wn i j hi hj hij) hU.ge hd
  have fw := hh _ wU (One.facts h o hU.ge).2.1
  have fw' := hh _ (One.refl h o).ring.wU (One.facts h (One.refl h o) hU.ge).2.1
  -- the other low vertex
  obtain ⟨v, hv0, hv⟩ : ∃ v, v ≠ r' 0 ∧ T.deg v = 4 := by
    by_contra hcon
    push Not at hcon
    have : ∑ v, (5 - T.deg v) = 5 - T.deg (r' 0) := by
      refine sum_eq_single _ (fun v _ hv => ?_) (fun h => absurd (mem_univ _) h)
      have := hcon v hv; have := h.four v; omega
    rw [T.deficit12, l0] at this
    omega
  rcases o.cover v with e | ⟨i, e⟩ | ⟨i, e⟩
  · subst e; omega
  · subst e
    have := o.five i (fun e => hv0 (by rw [e]))
    omega
  · subst e
    have e5 : w' 5 = w' 0 := (One.facts h o hU.ge).1
    have n0 : T.deg (w' 0) ≠ 4 := h.nlow (a := r' 0) (o.ring.rim 0).swap.adj l0
    fin_cases i
    · exact absurd hv n0
    · exact (One.not_w1 h o hU.ge hv fw h6).elim
    · obtain ⟨g1, g2⟩ := One.w2 h o hU.ge hv fw h6
      exact ⟨2, .inl rfl, hv, _, g1, wU _, fun ad => by
        obtain ⟨j, e⟩ := o.ring.cyc.of_adj ad; exact wr _ _ e, g2⟩
    · obtain ⟨g1, g2⟩ := One.w2 h (One.refl h o) hU.ge hv fw' h6
      exact ⟨3, .inr rfl, hv, _, g1, wU _, fun ad => by
        obtain ⟨j, e⟩ := o.ring.cyc.of_adj ad; exact wr _ _ e, g2⟩
    · exact (One.not_w1 h (One.refl h o) hU.ge hv fw' h6).elim
    · exact absurd (e5 ▸ hv) n0

open Classical in
/-- With two low vertices on the ring the other high vertex is on the ring too. -/
theorem case_two (hU : T.deg U = 6) (hc : (univ.filter fun i => T.deg (r i) = 4).card = 2) :
    ∃ i, 6 ≤ T.deg (r i) := by
  have hk := hR.known_card h.flag le_rfl (h.hw6 hR hU.ge)
  rw [hc] at hk
  have hk' : (known T U r w).card = 11 := by omega
  obtain ⟨i₁, i₂, h12, hi⟩ := card_eq_two.1 hc
  have l1 : T.deg (r i₁) = 4 := by
    have : i₁ ∈ univ.filter fun i => T.deg (r i) = 4 := by rw [hi]; simp
    exact (mem_filter.1 this).2
  have l2 : T.deg (r i₂) = 4 := by
    have : i₂ ∈ univ.filter fun i => T.deg (r i) = 4 := by rw [hi]; simp
    exact (mem_filter.1 this).2
  have r12 : r i₁ ≠ r i₂ := fun e => h12 (hR.cyc.inj e)
  have low : ∀ v, (∀ i, v ≠ r i) → 5 ≤ T.deg v := fun v hv =>
    h.lows3 r12 (hv i₁).symm (hv i₂).symm l1 l2
  have hic := h.image_card hR
  rw [hc] at hic
  obtain ⟨m, hm⟩ : ∃ m, m ∉ known T U r w := by
    by_contra hcon
    push Not at hcon
    rw [eq_univ_iff_forall.2 hcon, card_univ, Fintype.card_fin] at hk'
    omega
  have cov : ∀ y, y ∉ known T U r w → ∀ x, x ∈ known T U r w ∨ x = y := by
    intro y hy x
    have : insert y (known T U r w) = univ := by
      rw [← card_eq_iff_eq_univ, card_insert_of_notMem hy, hk', Fintype.card_fin]
    have hx : x ∈ insert y (known T U r w) := by rw [this]; exact mem_univ x
    exact (mem_insert.1 hx).symm
  -- some vertex of the ring is high
  by_contra hcon
  push Not at hcon
  have hs : (univ.filter fun x => T.Adj m x) ⊆ univ.image w := by
    intro x hx
    have hx := (mem_filter.1 hx).2
    rcases cov m hm x with hxk | e
    · exact h.nbr_third hR (fun i => by have := hcon i; omega) hm hx hxk
    · exact absurd e.symm hx.1
  have h1 := card_le_card hs
  have h2 : T.deg m = (univ.filter fun x => T.Adj m x).card := by
    have := T.deg_eq_nb m
    rw [this]; unfold nb; congr
  have := low m fun i e => hm (e ▸ known_mem_r i)
  omega
/-- If a vertex of the ring is high, both lows are on the ring. -/
theorem ring_two (hU : T.deg U = 6) {i : ZMod 6} (hi : 6 ≤ T.deg (r i)) :
    (univ.filter fun i => T.deg (r i) = 4).card = 2 := by
  have hk := hR.known_card h.flag le_rfl (h.hw6 hR hU.ge)
  obtain ⟨y, -, -, h1, h2, h3⟩ := h.outer' hR hU.ge i hi
  have h4 := card_le_univ (insert y (known T U r w))
  rw [card_insert_of_notMem (h.not_known h1 h2 h3), Fintype.card_fin] at h4
  have := h.low_card hR.cyc
  have := h.exc
  omega

theorem ring_low (hU : T.deg U = 6) : (univ.filter fun i => T.deg (r i) = 4).card = 1 ∨
    (univ.filter fun i => T.deg (r i) = 4).card = 2 := by
  have hk := hR.known_card h.flag le_rfl (h.hw6 hR hU.ge)
  have h2 := card_le_univ (known T U r w)
  rw [Fintype.card_fin] at h2
  have h3 := h.low_card hR.cyc
  have h4 := h.exc
  omega
end

/-- "Thus `d = 6`" for each high vertex. -/
theorem six {U : Fin 12} (hU : 6 ≤ T.deg U) : T.deg U = 6 := by
  by_contra d
  have d : T.deg U = 7 := by have := h.le_seven U; omega
  obtain ⟨a, b, -, -, -, hf⟩ := T.exists_face U
  obtain ⟨r, w, hR⟩ := exists_ring d hf
  have : NeZero 7 := ⟨by norm_num⟩
  have hk := hR.known_card h.flag (by norm_num) (fun i j e hij => by
    rcases hR.coin h.flag (by norm_num) h.four (h.hlow hR.cyc) e hij with ⟨-, e⟩ | ⟨-, e⟩ | ⟨h6, -⟩
    · exact .inr e
    · exact .inl e
    · have := h.high_seven (hR.wU i).symm d.ge; omega)
  have h2 := card_le_univ (known T U r w)
  rw [Fintype.card_fin] at h2
  have h3 := h.low_card hR.cyc
  have := h.exc
  omega

/-- "If `r = 0` the ring would be a triangulated pentagon with just one possible ear": excess one
is impossible, so the excess is two and there are two high vertices. -/
theorem two_highs (h1 : 1 ≤ T.excess) : T.excess = 2 ∧ ∃ U V, U ≠ V ∧ 6 ≤ T.deg U ∧ 6 ≤ T.deg V := by
  obtain ⟨U, hU⟩ : ∃ U, 6 ≤ T.deg U := by
    by_contra hcon
    push Not at hcon
    have : T.excess = 0 := sum_eq_zero fun v _ => by have := hcon v; omega
    omega
  obtain ⟨a, b, -, -, -, hf⟩ := T.exists_face U
  have d := h.six hU
  obtain ⟨r, w, hR⟩ := exists_ring d hf
  have e2 : T.excess = 2 := by
    rcases h.ring_low hR d with c | c
    · exact (h.case_one hR d c).1
    · have := h.low_card hR.cyc; have := h.exc; omega
  refine ⟨e2, U, ?_⟩
  by_contra hcon
  push Not at hcon
  have : T.excess = T.deg U - 5 := by
    refine sum_eq_single _ (fun v _ hv => ?_) (fun h => absurd (mem_univ _) h)
    have := hcon v hv.symm hU; omega
  omega

end Twelve
end SphereTri
end KeplerHand
