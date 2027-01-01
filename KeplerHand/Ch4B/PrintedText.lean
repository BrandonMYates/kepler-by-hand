module

public import KeplerHand.Ch4B.ThreeMain
public import KeplerHand.Ch4B.Seven
public import KeplerHand.Ch4B.PrintedTables
public import KeplerHand.Ch5.Inputs

/-! Section 4, "Four units of excess": the sentences of the text that the proof of
`excessFourHexagon` does not state on their own. Part 1: three fours, the deletion of `T`, and the
cases `r = 3` and `r = 2`. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
open Finset
variable {n : ℕ} {T : SphereTri n}

/-- "Here `D ≠ E` or `F` would have degree three." -/
theorem LowPair.three_of_eq {b c a p s q : Fin n} (L : T.LowPair b c a p s q) (e : s = q) :
    T.deg p ≤ 3 := by
  subst e
  have h1 := L.bcp; have h2 := L.cqp; have h3 := L.bsp
  exact deg_le_threeB (v := p) (a := b) (b := c) (c := s) (by perm h1) (by perm h2) (by perm h3)

/-- "Say `B, C` have degree four, their links are `(C, A, D, F)` and `(B, A, E, F)`." -/
theorem Flag.links_two (hF : T.Flag) {a b c : Fin n} (h : T.Tri b c a) (hb : T.deg b = 4)
    (hc : T.deg c = 4) : ∃ D E F, T.LowPair b c a F D E ∧
      (∃ r : ZMod 4 → Fin n, T.Cyc b r ∧ r 0 = c ∧ r 1 = a ∧ r 2 = D ∧ r 3 = F) ∧
      ∃ r : ZMod 4 → Fin n, T.Cyc c r ∧ r 0 = b ∧ r 1 = a ∧ r 2 = E ∧ r 3 = F := by
  obtain ⟨p, s, q, L⟩ : ∃ p s q, T.LowPair b c a p s q := by
    obtain ⟨a', p', s, q, L⟩ := hF.exists_low_pair h.adj hb hc
    rcases L.bca.two L.bcp L.ap h with rfl | rfl
    · exact ⟨p', s, q, L⟩
    · exact ⟨a', s, q, L.bcp, L.bca, L.bsp.swap, L.bas.swap, L.cqp.swap, L.caq.swap, L.ap.symm, L.sc, L.qb⟩
  have one : ∀ {b c a p s q}, T.LowPair b c a p s q → T.deg b = 4 →
      ∃ r : ZMod 4 → Fin n, T.Cyc b r ∧ r 0 = c ∧ r 1 = a ∧ r 2 = s ∧ r 3 = p := by
    intro b c a p s q L hb
    obtain ⟨r, hr, h0, h1⟩ := exists_cyc hb L.bca
    have f1 := hr.face 1; have f3 := hr.face 3
    rw [show (1 + 1 : ZMod 4) = 2 from rfl, h1] at f1
    rw [show (3 + 1 : ZMod 4) = 0 from rfl, h0] at f3
    refine ⟨r, hr, h0, h1, L.bca.swap.last L.bas (fun e => L.sc e.symm) f1 fun e => ?_,
      L.bca.last L.bcp L.ap f3.swap fun e => ?_⟩
    · rw [← h0] at e; exact absurd (hr.inj e) (by decide)
    · rw [← h1] at e; exact absurd (hr.inj e) (by decide)
  exact ⟨s, q, p, L, one L hb, one L.symm hc⟩

/-- "If `r = 3`, the three outside thirds of `ABC` are distinct and joined in a triangle by the links":
`p, q, s` lie across `bc, ca, ab`, and with `a, b, c` they are six vertices. That the other six, with
deficit at most one, are impossible is `Flag.no_three_lows`. -/
theorem Flag.outside_triangle (hF : T.Flag) {a b c : Fin n} (h : T.Tri a b c)
    (ha : T.deg a = 4) (hb : T.deg b = 4) (hc : T.deg c = 4) :
    ∃ p q s, T.Tri b c p ∧ T.Tri c a q ∧ T.Tri a b s ∧ p ≠ a ∧ q ≠ b ∧ s ≠ c ∧
      T.Adj p q ∧ T.Adj q s ∧ T.Adj s p ∧ ({p, q, s} ∪ {a, b, c} : Finset (Fin n)).card = 6 := by
  obtain ⟨s, q, p, L, -, -⟩ := hF.links_two h.rot hb hc
  obtain ⟨r, hr, h0, h1⟩ := exists_cyc ha h
  have f0 := hr.face 0; have f1 := hr.face 1; have f2 := hr.face 2; have f3 := hr.face 3
  rw [show (0 + 1 : ZMod 4) = 1 from rfl, h0, h1] at f0
  rw [show (1 + 1 : ZMod 4) = 2 from rfl, h1] at f1
  rw [show (2 + 1 : ZMod 4) = 3 from rfl] at f2
  rw [show (3 + 1 : ZMod 4) = 0 from rfl, h0] at f3
  have e2 : r 2 = q := by
    refine f0.swap.last L.caq.rot.swap (fun e => L.qb e.symm) f1 fun e => ?_
    rw [← h0] at e; exact absurd (hr.inj e) (by decide)
  have e3 : r 3 = s := by
    refine f0.last L.bas.rot.swap (fun e => L.sc e.symm) f3.swap fun e => ?_
    rw [← h1] at e; exact absurd (hr.inj e) (by decide)
  rw [e2, e3] at f2
  have hps : T.Adj s p := L.bsp.rot.adj
  have hsq : T.Adj q s := f2.rot.adj
  have hpq : T.Adj p q := L.cqp.rot.adj.symm
  have e1 := h.ne; have e2 := L.bas.ne; have e3 := L.bcp.ne; have e4 := L.caq.ne
  have hd : Disjoint ({p, q, s} : Finset (Fin n)) {a, b, c} := by
    rw [disjoint_left]
    intro x hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with e | e | e
    exacts [L.ap e.symm, e3.2.2 e.symm, e3.2.1 e.symm, e4.2.1 e.symm, L.qb e, e4.2.2 e.symm, e2.2.1 e.symm,
      e2.2.2 e.symm, L.sc e]
  refine ⟨p, q, s, L.bcp, L.caq, by have := L.bas; perm this, L.ap.symm, L.qb, L.sc, hpq, hsq, hps, ?_⟩
  rw [card_union_of_disjoint hd, card_eq_three.2 ⟨p, q, s, hpq.1, hps.1.symm, hsq.1, rfl⟩,
    card_eq_three.2 ⟨a, b, c, e1.1, e1.2.2, e1.2.1, rfl⟩]

/-- Case `r = 2`: "the unique low `X` on this side is internal and the exterior walk of the internal
graph is a pentagon. If `X` is on it, the remaining vertex has degree five and is adjacent to all
five on the walk. Therefore `X` is adjacent to at most one boundary vertex. The same holds if `X` is
off the walk" (then to none). -/
theorem Side.pentagon {W : Finset (Fin n)} (h : T.Side W) (h6 : W.card = 6) (hb : T.facesMeet W 1 ≤ 4)
    {X : Fin n} (hX : T.deg X = 4) (h5 : ∀ v ∈ W, v ≠ X → 5 ≤ T.deg v) :
    X ∈ W ∧ T.dfc W = 1 ∧ (T.rim W).card = 5 ∧ T.k Wᶜ X ≤ 1 ∧ (X ∉ T.rim W → T.k Wᶜ X = 0) ∧
      ∃ z, W \ T.rim W = {z} ∧ (X ∈ T.rim W → T.deg z = 5 ∧ ∀ v ∈ T.rim W, T.Adj z v) := by
  classical
  obtain ⟨hm, -, -, hδ, -⟩ := h.first_six (f := 0) rfl h6 hb (dfc_le_one hX.ge h5)
  obtain ⟨hXW, h1⟩ := h.sees_one h6 hb hX h5
  obtain ⟨z, hz⟩ : ∃ z, W \ T.rim W = {z} := by
    rw [← card_eq_one, card_sdiff_of_subset (rim_sub W)]; omega
  have hz' : z ∈ W \ T.rim W := by rw [hz]; exact mem_singleton_self z
  have k0 : ∀ z, z ∈ W \ T.rim W → T.k Wᶜ z = 0 := fun z hz =>
    (T.k_zero).2 fun a ha hza => mem_compl.1 ha (inner_nbr hz hza)
  refine ⟨hXW, hδ, hm, h1, fun hr => k0 X (mem_sdiff.2 ⟨hXW, hr⟩), z, hz, fun hr => ?_⟩
  have hzW : z ∈ W := (mem_sdiff.1 hz').1
  have hne : z ≠ X := fun e => (mem_sdiff.1 hz').2 (e ▸ hr)
  have k1 := T.k_compl W z
  have k2 := h5 z hzW hne
  have k3 : T.k W z = (W.filter (T.Adj z)).card := T.k_eq_card W z
  have k4 := k0 z hz'
  have hsub : W.filter (T.Adj z) ⊆ W.erase z := fun w hw => by
    obtain ⟨w1, w2⟩ := mem_filter.1 hw
    exact mem_erase.2 ⟨w2.1.symm, w1⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem hzW] at hc
  have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hzW]; omega)
  refine ⟨by omega, fun v hv => ?_⟩
  have : v ∈ W.filter (T.Adj z) := by
    rw [heq]; exact mem_erase.2 ⟨fun e => (mem_sdiff.1 hz').2 (e ▸ hv), rim_sub W hv⟩
  exact (mem_filter.1 this).2

/-- "Two adjacent vertices `T, X` of degree three and four: the link of `X` would have a chord cutting
off `T`, and the outer triangle would enclose `T, X`." The chord is `p q`, the triangle `p q s`. -/
theorem chord_at_four {t X : Fin n} (ht : T.deg t = 3) (hX : T.deg X = 4) (h : T.Adj X t) :
    ∃ r : ZMod 4 → Fin n, T.Cyc X r ∧ r 0 = t ∧ T.Adj (r 3) (r 1) ∧ T.Adj (r 1) (r 2) ∧ T.Adj (r 2) (r 3) ∧
      (∀ y, T.Adj t y → y = X ∨ y = r 1 ∨ y = r 3) ∧ ∀ y, T.Adj X y → y = t ∨ y = r 1 ∨ y = r 2 ∨ y = r 3 := by
  obtain ⟨u, hu⟩ := h.tri
  obtain ⟨r, hr, h0, h1⟩ := exists_cyc hX hu
  have f0 := hr.face 0; have f1 := hr.face 1; have f2 := hr.face 2; have f3 := hr.face 3
  rw [show (0 + 1 : ZMod 4) = 1 from rfl, h0] at f0
  rw [show (1 + 1 : ZMod 4) = 2 from rfl] at f1
  rw [show (2 + 1 : ZMod 4) = 3 from rfl] at f2
  rw [show (3 + 1 : ZMod 4) = 0 from rfl, h0] at f3
  have n13 : r 3 ≠ r 1 := fun e => absurd (hr.inj e) (by decide)
  obtain ⟨g, hg, g0, g1⟩ := exists_cyc ht (show T.Tri t X (r 1) by perm f0)
  have k1 := hg.face 1; have k2 := hg.face 2
  rw [show (1 + 1 : ZMod 3) = 2 from rfl, g1] at k1
  rw [show (2 + 1 : ZMod 3) = 0 from rfl, g0] at k2
  have e : g 2 = r 3 := Tri.last (a := t) (b := X) (c := r 1) (d := r 3) (by perm f0) (by perm f3) n13.symm
    (by perm k2) (by rw [← g1]; exact fun e => absurd (hg.inj e) (by decide))
  rw [e] at k1 k2
  refine ⟨r, hr, h0, k1.rot.adj.symm, f1.rot.adj, f2.rot.adj, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨i, rfl⟩ := hg.of_adj hy
    fin_cases i
    exacts [.inl g0, .inr (.inl g1), .inr (.inr e)]
  · obtain ⟨i, rfl⟩ := hr.of_adj hy
    fin_cases i
    exacts [.inl h0, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]

end SphereTri

namespace Ch4B
open Finset SphereTri

/-- "With three degree-fours and no seven the marking argument above succeeds." The nine or ten
vertices of the set are all highs and no lows. -/
theorem three_fours (hM : MarkedSet) {T : SphereTri 13} (he : T.excess = 4) (hI : T.NoIndepThree)
    (h3 : ∀ v, T.deg v ≠ 3) (h6 : ∀ v, T.deg v ≤ 6)
    (ho : ∀ a b c d, ({a, b, c} : Finset (Fin 13)) ∈ T.faces → ({a, b, d} : Finset (Fin 13)) ∈ T.faces →
      c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b → 5 ≤ T.deg c ∨ 5 ≤ T.deg d) :
    (univ.filter fun v => T.deg v = 4).card = 3 ∧ ∃ S, IsSupported T S ∧ T.GoodSum S := by
  have hdef : ∑ v, (5 - T.deg v) = 3 := by have := T.excess_add; omega
  have hlow : (univ.filter fun v => T.deg v = 4).card = 3 := by
    rw [card_filter, ← hdef]
    refine sum_congr rfl fun v _ => ?_
    have := T.three_le_deg v; have := h3 v
    split_ifs <;> omega
  refine ⟨hlow, ?_⟩
  obtain ⟨S, hS, hh, hl⟩ := hM T (by omega) (fun h => by omega) hI (fun v => by have := h6 v; omega)
    (fun v w hv _ => by have := h6 v; omega) ho
  refine ⟨S, hS, ?_⟩
  by_cases hc : S.card ≤ 9
  · exact good_nine he hh hl hc
  have hsum := sum_highs he hh hl
  have hsub : S ⊆ univ.filter fun v => ¬ T.deg v = 4 := fun v hv => by
    have := hl v hv; simp; omega
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin 13))) (fun v => T.deg v = 4)
  rw [hlow, card_univ, Fintype.card_fin] at hcard
  have heq := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨by omega, .inr ⟨by rw [heq]; omega, h6, fun v hv => ?_⟩⟩
  rw [heq]; simp; omega

namespace Del
variable {T : SphereTri 13} {T' : SphereTri 12} {t : Fin 13} {a b c X : Fin 12}

/-- "`T` and `X` are not adjacent." -/
theorem not_adj (h : Del T T' t a b c X) : ¬ T.Adj t (t.succAbove X) := fun k => by
  have inj := Fin.succAbove_right_injective (p := t)
  rcases nbr3 h.ab h.bc h.ca k with e | e | e
  exacts [h.aX (inj e).symm, h.rot.aX (inj e).symm, h.rot.rot.aX (inj e).symm]

/-- "There are no separating triangles left", and `ABC` was the only one of `T`. -/
theorem unique_sep (h : Del T T' t a b c X) {x y z : Fin 13} (h1 : T.Adj x y) (h2 : T.Adj y z)
    (h3 : T.Adj x z) : T.Tri x y z ∨
      ({x, y, z} : Finset (Fin 13)) = {t.succAbove a, t.succAbove b, t.succAbove c} := by
  have inj := Fin.succAbove_right_injective (p := t)
  have key : ∀ y z, T.Adj t y → T.Adj t z → y ≠ z → T.Tri t y z := by
    intro y z hy hz hyz
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hy.1.symm
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hz.1.symm
    have e1 := nbr3 h.ab h.bc h.ca hy
    have e2 := nbr3 h.ab h.bc h.ca hz
    simp only [inj.eq_iff] at e1 e2
    exact h.two (fun e => hyz (by rw [e])) e1 e2
  by_cases hx : x = t
  · subst hx; exact .inl (key _ _ h1 h3 h2.1)
  by_cases hy : y = t
  · subst hy; have := key _ _ h1.symm h2 h3.1; left; perm this
  by_cases hz : z = t
  · subst hz; have := key _ _ h3.symm h2.symm h1.1; left; perm this
  obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hx
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hy
  obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hz
  rw [← h.adj] at h1 h2 h3
  refine ((h.face x y z).1 (h.flag _ _ _ h1 h2 h3)).imp_right fun e => ?_
  have := congrArg (image t.succAbove) e
  simpa only [image_insert, image_singleton] using this

/-- "The only complete subgraph on four vertices is `T, A, B, C`." -/
theorem complete_four (h : Del T T' t a b c X) {x y z w : Fin 13} (xy : T.Adj x y) (xz : T.Adj x z)
    (xw : T.Adj x w) (yz : T.Adj y z) (yw : T.Adj y w) (zw : T.Adj z w) :
    ({x, y, z, w} : Finset (Fin 13)) = {t, t.succAbove a, t.succAbove b, t.succAbove c} := by
  have key : ∀ y z w, T.Adj t y → T.Adj t z → T.Adj t w → T.Adj y z → T.Adj y w → T.Adj z w →
      ({t, y, z, w} : Finset (Fin 13)) = {t, t.succAbove a, t.succAbove b, t.succAbove c} := by
    intro y z w hy hz hw yz yw zw
    congr 1
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl
      exacts [nbr3 h.ab h.bc h.ca hy, nbr3 h.ab h.bc h.ca hz, nbr3 h.ab h.bc h.ca hw]
    · rw [card_eq_three.2 ⟨y, z, w, yz.1, yw.1, zw.1, rfl⟩]; exact card_le_three
  by_cases hx : x = t
  · subst hx; exact key _ _ _ xy xz xw yz yw zw
  by_cases hy : y = t
  · subst hy
    rw [← key _ _ _ xy.symm yz yw xz xw zw]; ext; simp; tauto
  by_cases hz : z = t
  · subst hz
    rw [← key _ _ _ xz.symm yz.symm zw xy xw yw]; ext; simp; tauto
  by_cases hw : w = t
  · subst hw
    rw [← key _ _ _ xw.symm yw.symm zw.symm xy xz yz]; ext; simp; tauto
  exfalso
  obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hx
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hy
  obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hz
  obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hw
  rw [← h.adj] at xy xz xw yz yw zw
  exact h.flag.opp h.four (h.flag _ _ _ xy yz xz) (h.flag _ _ _ xy yw xw) (fun e => zw.1 e) zw

/-- "Its lows consist of `X` and the `r` vertices of degree four on `ABC`." -/
theorem lows (h : Del T T' t a b c X) (v : Fin 12) :
    T'.deg v < 5 ↔ v = X ∨ ((v = a ∨ v = b ∨ v = c) ∧ T'.deg v = 4) := by
  have h4 := h.four v
  constructor
  · intro hv
    by_cases e : v = X
    · exact .inl e
    · have h1 := h.d5 v e
      have h2 := h.dg v
      by_cases hc : v = a ∨ v = b ∨ v = c
      · exact .inr ⟨hc, by omega⟩
      · rw [ite_eq_right hc] at h2; omega
  · rintro (rfl | ⟨-, e⟩)
    · have := h.low_iff v h.aX.symm h.rot.aX.symm h.rot.rot.aX.symm
      have := h.dX; omega
    · omega

/-- "Euler gives total excess `1 + r`." -/
theorem euler (h : Del T T' t a b c X) :
    T'.excess = 1 + (({a, b, c} : Finset (Fin 12)).filter fun v => T'.deg v = 4).card := by
  have hX : T'.deg X = 4 := by
    rw [h.low_iff X h.aX.symm h.rot.aX.symm h.rot.rot.aX.symm, h.dX]
  have nX : X ∉ ({a, b, c} : Finset (Fin 12)).filter fun v => T'.deg v = 4 := by
    simp [h.aX.symm, h.rot.aX.symm, h.rot.rot.aX.symm]
  rw [← T'.deficit12, add_comm, ← card_insert_of_notMem nX, card_eq_sum_ones]
  symm
  refine (sum_congr rfl fun v hv => ?_).trans (sum_subset (subset_univ _) fun v _ hv => ?_)
  · rcases mem_insert.1 hv with rfl | hv
    · rw [hX]
    · rw [(mem_filter.1 hv).2]
  · by_contra k
    have := (h.lows v).1 (by omega)
    apply hv
    simpa [or_and_right] using this

end Del
end Ch4B
end KeplerHand
