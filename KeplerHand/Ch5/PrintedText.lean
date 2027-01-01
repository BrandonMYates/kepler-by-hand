module

public import KeplerHand.Ch5
public import KeplerHand.Ch4A.PrintedDisks
public import KeplerHand.Tri.Cycle
public import KeplerHand.Graph.FourCycles

/-! Section 5, "Two rings at excess three": printed statements that the proof of `excessThreeRings`
uses in another form or only inside a longer proof. -/

@[expose] public section

open Finset
namespace KeplerHand
open SphereTri
namespace Ch5Text
section disks
variable {n : ℕ} {T : SphereTri n} {S S' : Finset (Fin n)}

/-! ### Disks -/

/-- "Six such internal vertices are also impossible. Their internal graph has `t ≥ 11` edges by (A1), so is
connected. With `m` distinct exterior vertices, `t ≤ 15 - m`, so `m = 3, 4`. The exterior boundary
contains a cycle, so uses at least `m` distinct edges", and the display
`5(6-m) ≤ t - m + C(6-m,2) ≤ 15 - 2m + C(6-m,2) < 5(6-m)`. -/
theorem six_internal (h : T.Side S) (h6 : S.card = 6) (hy : T.facesMeet S 1 ≤ 4)
    (h5 : ∀ v ∈ S, 5 ≤ T.deg v) :
    11 ≤ T.edgesIn S ∧ T.edgesIn S + (T.rim S).card ≤ 15 ∧
    ((T.rim S).card = 3 ∨ (T.rim S).card = 4) ∧ (T.rim S).card ≤ T.edgesIn (T.rim S) ∧
    (5 * (6 - (T.rim S).card) ≤ T.edgesIn S - (T.rim S).card + (6 - (T.rim S).card).choose 2 ∧
      T.edgesIn S - (T.rim S).card + (6 - (T.rim S).card).choose 2 ≤
        15 - 2 * (T.rim S).card + (6 - (T.rim S).card).choose 2 ∧
      15 - 2 * (T.rim S).card + (6 - (T.rim S).card).choose 2 < 5 * (6 - (T.rim S).card)) := by
  have hd : T.dfc S = 0 := sum_eq_zero fun v hv => by have := h5 v hv; omega
  have a1 := h.a1 (b := T.facesMeet S 1) (f := 0) rfl
  obtain ⟨b1, b2⟩ := h.f7 (by omega)
  have b3 := h.three_le_rim (by omega)
  have c1 : (S \ T.rim S).card + (T.rim S).card = S.card :=
    card_sdiff_add_card_eq_card (rim_sub S)
  have b4 := h.rim_cycle (card_pos.1 (by omega))
  rw [← edges_eq] at b4
  have m : (T.rim S).card = 3 ∨ (T.rim S).card = 4 := by omega
  rw [h6] at b2 a1 b1
  refine ⟨by omega, by omega, m, by omega, ?_⟩
  rcases m with m | m <;> rw [m] at b2 b1 ⊢ <;> norm_num [Nat.choose] at b2 ⊢ <;> omega

/-- so six internal vertices are impossible -/
theorem no_six (h : T.Side S) (h6 : S.card = 6) (hy : T.facesMeet S 1 ≤ 4) : ¬ ∀ v ∈ S, 5 ≤ T.deg v :=
  fun h5 => by have := (six_internal h h6 hy h5).2.2.2.2; omega

/-- "If one side has two, (A1) requires both exceptions there." "If one side has three, (A1) again requires
both exceptions." -/
theorem quad_two_three (h : T.Side S) (hy : T.facesMeet S 1 = 4) (hc : S.card = 2 ∨ S.card = 3) :
    2 ≤ T.dfc S := by
  have a1 := h.a1 (b := 4) (f := 0) hy
  have a2 := edges_le (T := T) S
  rcases hc with e | e <;> rw [e] at a1 a2 <;> omega

/-- "`t ≤ 3r - 7`", "using the absence of separating triangles for the strict planar bound when `r ≥ 4`", and
"(A1) and that same strict bound give `r ≥ 6 - δ`". -/
theorem quad_strict (h : T.Side S) (hy : T.facesMeet S 1 = 4) (h4 : ∀ v, 4 ≤ T.deg v)
    (ht : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces) (hc : 4 ≤ S.card) :
    T.edgesIn S + 7 ≤ 3 * S.card ∧ 6 ≤ S.card + T.dfc S := by
  obtain ⟨-, b1, -, b2⟩ := quad_side h4 ht h hy (by omega)
  have b3 := b2 hc
  have b4 := h.edges eulerSides
  rw [← edges_eq] at b4
  have a1 := h.a1 (b := 4) (f := 0) hy
  omega

/-- "Every chordless four-cycle has a singleton side": the count of the text for the two sides, on twelve
or thirteen vertices with at most two exceptions (`δ + δ' ≤ 2`). -/
theorem quad_singleton (hn : n = 12 ∨ n = 13) (h : T.Side S) (h' : T.Side S')
    (hy : T.facesMeet S 1 = 4) (hy' : T.facesMeet S' 1 = 4) (h4 : ∀ v, 4 ≤ T.deg v)
    (ht : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces)
    (hc : S.card + S'.card = n - 4) (hδ : T.dfc S + T.dfc S' ≤ 2) : S.card = 1 ∨ S'.card = 1 := by
  have zero : ∀ A : Finset (Fin n), T.dfc A = 0 → ∀ v ∈ A, 5 ≤ T.deg v := fun A hA v hv => by
    have := sum_eq_zero_iff.1 hA v hv; omega
  -- the other side of two or three vertices
  have key : ∀ A B : Finset (Fin n), T.Side A → T.Side B → T.facesMeet A 1 = 4 → T.facesMeet B 1 = 4 →
      A.card + B.card = n - 4 → T.dfc A + T.dfc B ≤ 2 → ¬ (A.card = 2 ∨ A.card = 3) := by
    intro A B hA hB yA yB hc hδ h23
    have d2 := quad_two_three hA yA h23
    have d0 : T.dfc B = 0 := by omega
    by_cases h5 : B.card = 5
    · have := (quad_strict hB yB h4 ht (by omega)).2; omega
    · exact sevenDisk_of eulerSides hB (by omega) (zero B d0) yB.le
  have k1 := key S S' h h' hy hy' hc hδ
  have k2 := key S' S h' h hy' hy (by omega) (by omega)
  have p1 := card_pos.2 h.1.1
  have p2 := card_pos.2 h'.1.1
  by_contra hcon
  have q1 := (quad_strict h hy h4 ht (by omega)).2
  have q2 := (quad_strict h' hy' h4 ht (by omega)).2
  omega

/-- "If they were adjacent with links `(V,P,C,Q)` at `U` and `(U,Q,D,P)` at `V`, their union of incident
triangles would have outer four-cycle `P,C,Q,D`. Here `C ≠ D` since otherwise these triangles close the
sphere": then `P` would be a third vertex of degree four. The cycle has no chord. -/
theorem adjacent_fours (hF : T.Flag) (hT : T.FewLow) {u v : Fin n} (du : T.deg u = 4)
    (dv : T.deg v = 4) (huv : T.Adj u v) : ∃ p c q d, T.F u v p ∧ T.F u p c ∧ T.F u c q ∧ T.F u q v ∧
      T.F v u q ∧ T.F v q d ∧ T.F v d p ∧ T.F v p u ∧ c ≠ d ∧ T.Adj p c ∧ T.Adj c q ∧ T.Adj q d ∧
      T.Adj d p ∧ ¬ T.Adj p q ∧ ¬ T.Adj c d := by
  obtain ⟨p, U1⟩ := huv.face
  obtain ⟨c, q, U2, U3, U4, nU, -⟩ := link4 du U1
  obtain ⟨d, q', V2, V3, V4, nV, -⟩ := link4 dv U1.flip
  nd nU
  nd nV
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := nU
  obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5⟩, b6⟩ := nV
  obtain rfl : q' = q := U1.flip.uniq V4.swap U4.swap.flip (Ne.symm b5) (Ne.symm a5)
  have hpq : ¬ T.Adj p q' := fun h => by
    rcases U1.swap.two U2 (Ne.symm a2) (hF.F U2.adj h U3.swap.adj) with e | e
    exacts [a3 e.symm, a6 e.symm]
  have hud : ¬ T.Adj u d := fun h => by
    rcases U1.two U4.swap (Ne.symm a5) (hF.F huv V2.swap.adj h) with e | e
    exacts [b4 e.symm, b6 e]
  have hcd : c ≠ d := fun e => hud (e ▸ U2.swap.adj)
  have hcd' : ¬ T.Adj c d := fun h => by
    have P := hF.F U2.flip.swap.adj h V2.flip.swap.adj
    have := deg_le_four_of_link U1.rot.rot V2.flip P.swap U2.flip.swap b2 a2
    have h4 := hT.1 p
    exact hT.not_three du dv (by omega) U1.1.symm U1.2.symm U1.3
  exact ⟨p, c, q', d, U1, U2, U3, U4, U4.swap.flip, V3.swap, V2.swap, U1.flip.swap, hcd, U2.adj', U3.adj',
    V3.swap.adj', V2.swap.adj', hpq, hcd'⟩

/-! ### Twelve vertices, one exception -/

/-- "If there is just one exception use (A2) at a high vertex, which exists by Euler. It gives
`2d - 1 ≤ 11`." -/
theorem one_exception {T : SphereTri 12} {X : Fin 12} (hX : T.deg X = 4)
    (h5 : ∀ v, v ≠ X → 5 ≤ T.deg v) :
    (∃ A, 6 ≤ T.deg A) ∧ ∀ A, 6 ≤ T.deg A → 2 * T.deg A - 1 ≤ 11 := by
  classical
  have only : ∀ v, T.deg v = 4 → v = X := fun v h => by
    by_contra hv; have := h5 v hv; omega
  have sub : (univ.filter fun v => T.deg v = 4) ⊆ {X} := fun v hv => by
    rw [mem_singleton]; exact only v (mem_filter.1 hv).2
  have low : T.FewLow := ⟨fun v => by
    by_cases e : v = X
    · rw [e, hX]
    · have := h5 v e; omega, by
    have := card_le_card sub; rw [card_singleton] at this; omega⟩
  refine ⟨?_, fun A hA => ?_⟩
  · by_contra hcon
    push Not at hcon
    have e := T.excess_add
    have e0 : T.excess = 0 := sum_eq_zero fun v _ => by have := hcon v; omega
    have e1 := single_le_sum (f := fun v => 5 - T.deg v) (fun _ _ => Nat.zero_le _) (mem_univ X)
    rw [hX] at e1; omega
  · have h1 := ringCount (.inl rfl) T low A hA
    have h2 : (univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card ≤ 1 := by
      rw [← card_singleton X]
      exact card_le_card fun v hv => sub (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.2⟩)
    omega

/-- "Three are impossible as well. The third vertices on the other sides of the three triangle edges are
distinct, since coincidence would give a vertex of degree three. These outside vertices form a triangle by
the degree-four links." -/
theorem three_fours_outside {a b c : Fin n} (hF : T.F a b c) (da : T.deg a = 4) (db : T.deg b = 4)
    (dc : T.deg c = 4) : ∃ d e f, T.F b c d ∧ T.F c a e ∧ T.F a b f ∧ d ≠ e ∧ e ≠ f ∧ f ≠ d ∧
      T.Adj d e ∧ T.Adj e f ∧ T.Adj f d := by
  obtain ⟨e, f, A2, A3, A4, nA, aA⟩ := link4 da hF
  obtain ⟨f', d, B2, B3, B4, nB, aB⟩ := link4 db hF.rot
  obtain ⟨d', e', C2, C3, C4, nC, aC⟩ := link4 dc hF.rot.rot
  nd nA
  nd nB
  nd nC
  obtain ⟨⟨x1, x2, x3⟩, ⟨x4, x5⟩, x6⟩ := nA
  obtain ⟨⟨y1, y2, y3⟩, ⟨y4, y5⟩, y6⟩ := nB
  obtain ⟨⟨z1, z2, z3⟩, ⟨z4, z5⟩, z6⟩ := nC
  obtain rfl : f = f' := hF.flip.uniq A4.rot.rot B2 (Ne.symm x5) (Ne.symm y2)
  obtain rfl : d = d' := hF.rot.uniq B4.swap C2.flip (Ne.symm y5) (Ne.symm z2)
  obtain rfl : e = e' := hF.rot.rot.uniq A2.flip C4.swap (Ne.symm x2) (Ne.symm z5)
  exact ⟨d, e, f, B4.swap, C4.swap, A4.swap, z6, x6, y6, C3.adj', A3.adj', B3.adj'⟩

/-! ### The ring outside a high vertex -/

open Classical in
/-- `|S| = d + k - x ≤ 12 - d` for the outside ring of any vertex of degree at least five. -/
theorem ring_length {T : SphereTri 13} (hT : T.FewLow) (A : Fin 13) (h2 : 2 ≤ (T.out A).card) :
    (T.ring A).card + (univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card =
      T.deg A + ∑ v ∈ T.lk A, (T.deg v - 5) ∧ (T.ring A).card ≤ 12 - T.deg A := by
  classical
  have h := (hT.good (.inr rfl) A).ring_card eulerSides h2
  have hc : (univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card =
      ∑ v ∈ T.lk A, if T.deg v = 4 then 1 else 0 := by
    rw [← card_filter, lk, filter_filter]
  have h5 : ∑ v ∈ T.lk A, T.deg v + ∑ v ∈ T.lk A, (if T.deg v = 4 then 1 else 0) =
      5 * T.deg A + ∑ v ∈ T.lk A, (T.deg v - 5) := by
    rw [← card_R, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by have := hT.1 v; split_ifs <;> omega
  have e := card_E (T := T) (a := A)
  have e' : (T.ring A).card ≤ (T.out A).card := card_le_card (filter_subset _ _)
  rw [hc]; omega

/-- "At `d = 7` this gives `k = 0`, excluded by the independent-set lemma since `H = 3`." -/
theorem degree_seven {T : SphereTri 13} (hT : T.FewLow) (hH : T.excess = 3) (hI : T.NoIndepThree)
    {A : Fin 13} (hA : T.deg A = 7) :
    ∑ v ∈ T.lk A, (T.deg v - 5) = 0 ∧ False := by
  classical
  have e := card_E (T := T) (a := A)
  obtain ⟨h1, h2⟩ := ring_length hT A (by omega)
  have h3 : (univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card ≤ 2 :=
    (card_le_card fun v hv => by simp at hv ⊢; exact hv.2).trans hT.2
  have k0 : ∑ v ∈ T.lk A, (T.deg v - 5) = 0 := by omega
  refine ⟨k0, ?_⟩
  -- another high vertex, not joined to `A`
  obtain ⟨B, hBA, hB⟩ : ∃ B, B ≠ A ∧ 6 ≤ T.deg B := by
    by_contra hcon
    push Not at hcon
    have := add_sum_erase univ (fun v => T.deg v - 5) (mem_univ A)
    have h0 : ∑ v ∈ univ.erase A, (T.deg v - 5) = 0 := sum_eq_zero fun v hv => by
      have := hcon v (ne_of_mem_erase hv); omega
    have : T.excess = T.deg A - 5 + ∑ v ∈ univ.erase A, (T.deg v - 5) := this.symm
    omega
  have hn : ¬ T.Adj A B := fun h => by
    have := sum_eq_zero_iff.1 k0 B (by simp [lk, h]); omega
  have hs : ∀ x, ¬ T.Adj x x := fun x e => e.1 rfl
  have hn' : ¬ T.Adj B A := fun e => hn e.symm
  have := hI {A, B} (by
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact hs _ | assumption)
  rw [sum_pair hBA.symm] at this
  omega

/-- "Thus all three high vertices have degree six." -/
theorem highs_six {T : SphereTri 13} (hT : T.FewLow) (hH : T.excess = 3) (hI : T.NoIndepThree) :
    (∀ v, T.deg v ≤ 6) ∧ (univ.filter fun v => T.deg v = 6).card = 3 := by
  have h6 : ∀ v, T.deg v ≤ 6 := by
    intro v
    by_contra hv
    have h1 := hI {v} (by simp only [mem_singleton]; rintro a rfl b rfl h; exact h.1 rfl)
    rw [sum_singleton] at h1
    exact (degree_seven hT hH hI (show T.deg v = 7 by omega)).2
  refine ⟨h6, ?_⟩
  rw [← hH, excess, card_filter]
  refine sum_congr rfl fun v _ => ?_
  have := h6 v
  split_ifs <;> omega

open Classical in
/-- "At a high vertex with `k ≥ 1` the length bound gives `k ≤ x ≤ 2`." -/
theorem k_le_x {T : SphereTri 13} (hT : T.FewLow) {A : Fin 13} (hA : T.deg A = 6) :
    ∑ v ∈ T.lk A, (T.deg v - 5) ≤ (univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card ∧
      (univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card ≤ 2 := by
  have e := card_E (T := T) (a := A)
  obtain ⟨h1, h2⟩ := ring_length hT A (by omega)
  have h3 : (univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card ≤ 2 :=
    (card_le_card fun v hv => by simp at hv ⊢; exact hv.2).trans hT.2
  exact ⟨by omega, h3⟩

open Classical in
/-- "If `k = 1, x = 2`, the ring `S` is a pentagon with one interior vertex, necessarily joined to all five
since both exceptions lie on `R`." -/
theorem pentagon_ring {T : SphereTri 13} (hT : T.FewLow) {A : Fin 13} (hA : T.deg A = 6)
    (hk : ∑ v ∈ T.lk A, (T.deg v - 5) = 1)
    (hx : (univ.filter fun v => T.Adj A v ∧ T.deg v = 4).card = 2) :
    (T.ring A).card = 5 ∧ ∃ v, v ∉ T.ring A ∧ T.out A = insert v (T.ring A) ∧ T.deg v = 5 ∧
      ∀ u ∈ T.ring A, T.Adj v u := by
  classical
  have e := card_E (T := T) (a := A)
  obtain ⟨h1, h2⟩ := ring_length hT A (by omega)
  have h5 : (T.ring A).card = 5 := by omega
  have hsub : T.ring A ⊆ T.out A := filter_subset _ _
  obtain ⟨v, hv⟩ := card_eq_one.1 (show (T.out A \ T.ring A).card = 1 by
    rw [card_sdiff_of_subset hsub]; omega)
  have hv' : v ∈ T.out A \ T.ring A := by rw [hv]; simp
  rw [mem_sdiff] at hv'
  have hU : T.out A = insert v (T.ring A) := by
    rw [← sdiff_union_of_subset hsub, hv]; rfl
  -- all exceptions are on the link
  have all : (univ.filter fun v => T.Adj A v ∧ T.deg v = 4) = univ.filter fun v => T.deg v = 4 :=
    eq_of_subset_of_card_le (fun v hv => by simp at hv ⊢; exact hv.2) (by rw [hx]; exact hT.2)
  have hv5 : 5 ≤ T.deg v := by
    have := hT.1 v
    by_contra hcon
    have h4 : v ∈ univ.filter fun v => T.deg v = 4 := by simp; omega
    rw [← all, mem_filter] at h4
    exact (mem_E.1 hv'.1).2 h4.2.1
  have k0 : T.k (T.star A) v = 0 := by
    by_contra h0; exact hv'.2 (mem_filter.2 ⟨hv'.1, by omega⟩)
  have k1 := T.k_compl (T.star A) v
  have k2 : T.k (T.out A) v = T.k (T.ring A) v := by
    rw [hU, insert_eq, T.k_union _ _ v (disjoint_singleton_left.2 hv'.2),
      T.k_zero.2 fun a ha h => h.1 (mem_singleton.1 ha).symm, zero_add]
  have k3 : T.k (T.star A)ᶜ v = T.k (T.out A) v := rfl
  have k4 : T.k (T.ring A) v = ((T.ring A).filter (T.Adj v)).card := T.k_eq_card _ v
  have k5 := card_filter_le (T.ring A) (T.Adj v)
  refine ⟨h5, v, hv'.2, hU, by omega, fun u hu => ?_⟩
  have := eq_of_subset_of_card_le (filter_subset (T.Adj v) (T.ring A)) (by omega)
  rw [← this] at hu; exact (mem_filter.1 hu).2

/-! ### An exterior vertex and the link -/

theorem zmod_ne {d m : ℕ} (hd : 6 ≤ d) (h0 : 0 < m) (hm : m < 6) : (m : ZMod d) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd h0 h; omega

/-- cyclic distance at most two -/
def Near {d : ℕ} (i j : ZMod d) : Prop := j - i = 1 ∨ j - i = -1 ∨ j - i = 2 ∨ j - i = -2

/-- "Four members cannot be pairwise at cyclic distance at most two on a cycle of length at least six." -/
theorem no_four_near {d : ℕ} (hd : 6 ≤ d) {a b c e : ZMod d} (ab : Near a b) (ac : Near a c)
    (ae : Near a e) (bc : Near b c) (be : Near b e) (ce : Near c e) : False := by
  have n1 := zmod_ne hd (m := 1) (by omega) (by omega)
  have n2 := zmod_ne hd (m := 2) (by omega) (by omega)
  have n3 := zmod_ne hd (m := 3) (by omega) (by omega)
  have n4 := zmod_ne hd (m := 4) (by omega) (by omega)
  have n5 := zmod_ne hd (m := 5) (by omega) (by omega)
  push_cast at n1 n2 n3 n4 n5
  unfold Near at *
  rcases ab with ab | ab | ab | ab <;> rcases ac with ac | ac | ac | ac <;>
    rcases ae with ae | ae | ae | ae <;>
    first
    | exact absurd (by linear_combination ac - ab) (show ¬ c - b = 0 by
        rcases bc with h | h | h | h <;> rw [h] <;> simpa)
    | exact absurd (by linear_combination ae - ab) (show ¬ e - b = 0 by
        rcases be with h | h | h | h <;> rw [h] <;> simpa)
    | exact absurd (by linear_combination ae - ac) (show ¬ e - c = 0 by
        rcases ce with h | h | h | h <;> rw [h] <;> simpa)
    | (exfalso; rcases bc with h | h | h | h <;> first
        | exact n1 (by linear_combination h - ac + ab)
        | exact n1 (by linear_combination ac - ab - h)
        | exact n2 (by linear_combination h - ac + ab)
        | exact n2 (by linear_combination ac - ab - h)
        | exact n3 (by linear_combination h - ac + ab)
        | exact n3 (by linear_combination ac - ab - h)
        | exact n4 (by linear_combination h - ac + ab)
        | exact n4 (by linear_combination ac - ab - h)
        | exact n5 (by linear_combination h - ac + ab)
        | exact n5 (by linear_combination ac - ab - h))
    | (exfalso; rcases be with h | h | h | h <;> first
        | exact n1 (by linear_combination h - ae + ab)
        | exact n1 (by linear_combination ae - ab - h)
        | exact n2 (by linear_combination h - ae + ab)
        | exact n2 (by linear_combination ae - ab - h)
        | exact n3 (by linear_combination h - ae + ab)
        | exact n3 (by linear_combination ae - ab - h)
        | exact n4 (by linear_combination h - ae + ab)
        | exact n4 (by linear_combination ae - ab - h)
        | exact n5 (by linear_combination h - ae + ab)
        | exact n5 (by linear_combination ae - ab - h))
    | (exfalso; rcases ce with h | h | h | h <;> first
        | exact n1 (by linear_combination h - ae + ac)
        | exact n1 (by linear_combination ae - ac - h)
        | exact n2 (by linear_combination h - ae + ac)
        | exact n2 (by linear_combination ae - ac - h)
        | exact n3 (by linear_combination h - ae + ac)
        | exact n3 (by linear_combination ae - ac - h)
        | exact n4 (by linear_combination h - ae + ac)
        | exact n4 (by linear_combination ae - ac - h)
        | exact n5 (by linear_combination h - ae + ac)
        | exact n5 (by linear_combination ae - ac - h))

/-- "Three such members must be consecutive, except for the alternating triple on a hexagon." -/
theorem three_near {d : ℕ} (hd : 6 ≤ d) {a b c : ZMod d} (ab : Near a b) (ac : Near a c)
    (bc : Near b c) : (∃ k, ({a, b, c} : Set (ZMod d)) = {k - 1, k, k + 1}) ∨
      (d = 6 ∧ ({a, b, c} : Set (ZMod d)) = {a, a + 2, a - 2}) := by
  have n1 := zmod_ne hd (m := 1) (by omega) (by omega)
  have n2 := zmod_ne hd (m := 2) (by omega) (by omega)
  have n3 := zmod_ne hd (m := 3) (by omega) (by omega)
  have n4 := zmod_ne hd (m := 4) (by omega) (by omega)
  have n5 := zmod_ne hd (m := 5) (by omega) (by omega)
  have six : (6 : ZMod d) = 0 → d = 6 := by
    intro h
    have h' : ((6 : ℕ) : ZMod d) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by omega) h'; omega
  push_cast at n1 n2 n3 n4 n5
  have set3 : ∀ x y z u v w : ZMod d, (x = u ∧ y = v ∧ z = w ∨ x = u ∧ y = w ∧ z = v ∨
      x = v ∧ y = u ∧ z = w ∨ x = v ∧ y = w ∧ z = u ∨ x = w ∧ y = u ∧ z = v ∨ x = w ∧ y = v ∧ z = u) →
      ({x, y, z} : Set (ZMod d)) = {u, v, w} := by
    intro x y z u v w h
    ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
  unfold Near at *
  have bad : ∀ m : ZMod d, c - b = m → m ≠ 1 → m ≠ -1 → m ≠ 2 → m ≠ -2 → False :=
    fun m h h1 h2 h3 h4 => by rw [h] at bc; tauto
  have z0 : (0 : ZMod d) ≠ 1 ∧ (0 : ZMod d) ≠ -1 ∧ (0 : ZMod d) ≠ 2 ∧ (0 : ZMod d) ≠ -2 :=
    ⟨fun h => n1 h.symm, fun h => n1 (by linear_combination h), fun h => n2 h.symm,
      fun h => n2 (by linear_combination h)⟩
  have z3 : (3 : ZMod d) ≠ 1 ∧ (3 : ZMod d) ≠ -1 ∧ (3 : ZMod d) ≠ 2 ∧ (3 : ZMod d) ≠ -2 :=
    ⟨fun h => n2 (by linear_combination h), fun h => n4 (by linear_combination h),
      fun h => n1 (by linear_combination h), fun h => n5 (by linear_combination h)⟩
  have z3' : (-3 : ZMod d) ≠ 1 ∧ (-3 : ZMod d) ≠ -1 ∧ (-3 : ZMod d) ≠ 2 ∧ (-3 : ZMod d) ≠ -2 :=
    ⟨fun h => n4 (by linear_combination -h), fun h => n2 (by linear_combination -h),
      fun h => n5 (by linear_combination -h), fun h => n1 (by linear_combination -h)⟩
  rcases ab with ab | ab | ab | ab <;> rcases ac with ac | ac | ac | ac
  · exact (bad 0 (by linear_combination ac - ab) z0.1 z0.2.1 z0.2.2.1 z0.2.2.2).elim
  · exact .inl ⟨a, set3 _ _ _ _ _ _ (.inr (.inr (.inr (.inl ⟨rfl, by linear_combination ab, by linear_combination ac⟩))))⟩
  · exact .inl ⟨a + 1, set3 _ _ _ _ _ _ (.inl ⟨by ring, by linear_combination ab, by linear_combination ac⟩)⟩
  · exact (bad (-3) (by linear_combination ac - ab) z3'.1 z3'.2.1 z3'.2.2.1 z3'.2.2.2).elim
  · exact .inl ⟨a, set3 _ _ _ _ _ _ (.inr (.inr (.inl ⟨rfl, by linear_combination ab, by linear_combination ac⟩)))⟩
  · exact (bad 0 (by linear_combination ac - ab) z0.1 z0.2.1 z0.2.2.1 z0.2.2.2).elim
  · exact (bad 3 (by linear_combination ac - ab) z3.1 z3.2.1 z3.2.2.1 z3.2.2.2).elim
  · exact .inl ⟨a - 1, set3 _ _ _ _ _ _ (.inr (.inr (.inr (.inr (.inr ⟨by ring, by linear_combination ab, by linear_combination ac⟩)))))⟩
  · exact .inl ⟨a + 1, set3 _ _ _ _ _ _ (.inr (.inl ⟨by ring, by linear_combination ab, by linear_combination ac⟩))⟩
  · exact (bad (-3) (by linear_combination ac - ab) z3'.1 z3'.2.1 z3'.2.2.1 z3'.2.2.2).elim
  · exact (bad 0 (by linear_combination ac - ab) z0.1 z0.2.1 z0.2.2.1 z0.2.2.2).elim
  · refine .inr ⟨?_, set3 _ _ _ _ _ _ (.inl ⟨rfl, by linear_combination ab, by linear_combination ac⟩)⟩
    have e : c - b = -4 := by linear_combination ac - ab
    rcases bc with h | h | h | h
    · exact (n5 (by linear_combination e - h)).elim
    · exact (n3 (by linear_combination e - h)).elim
    · exact six (by linear_combination e - h)
    · exact (n2 (by linear_combination e - h)).elim
  · exact (bad 3 (by linear_combination ac - ab) z3.1 z3.2.1 z3.2.2.1 z3.2.2.2).elim
  · exact .inl ⟨a - 1, set3 _ _ _ _ _ _ (.inr (.inr (.inr (.inr (.inl ⟨by ring, by linear_combination ab, by linear_combination ac⟩)))))⟩
  · refine .inr ⟨?_, set3 _ _ _ _ _ _ (.inr (.inl ⟨rfl, by linear_combination ab, by linear_combination ac⟩))⟩
    have e : c - b = 4 := by linear_combination ac - ab
    rcases bc with h | h | h | h
    · exact (n3 (by linear_combination h - e)).elim
    · exact (n5 (by linear_combination h - e)).elim
    · exact (n2 (by linear_combination h - e)).elim
    · exact six (by linear_combination h - e)
  · exact (bad 0 (by linear_combination ac - ab) z0.1 z0.2.1 z0.2.2.1 z0.2.2.2).elim

section link
variable {T : SphereTri 13} {A : Fin 13} {d : ℕ} {r : ZMod d → Fin 13}

/-- "The link has no chord. An exterior vertex adjacent to two nonconsecutive members gives a chordless
four-cycle with them and `A`. One intervening arc of `R` must have exactly one intermediate member, of
degree four and adjacent to the exterior vertex." -/
theorem skip (hT : T.FewLow) (hr : T.Cyc A r) {e : Fin 13} (he : e ≠ A) (hA : ¬ T.Adj A e)
    {i j : ZMod d} (hij : i ≠ j) (h1 : T.Adj e (r i)) (h2 : T.Adj e (r j)) (h3 : ¬ T.Adj (r i) (r j)) :
    ∃ k, T.deg (r k) = 4 ∧ T.Adj (r k) e ∧ (i = k - 1 ∧ j = k + 1 ∨ i = k + 1 ∧ j = k - 1) := by
  have hF : T.Flag := noSep_flag noSepTriangle (by omega) hT
  obtain ⟨v, hv, v1, v2, v3, v4⟩ := fourCycle_two T (.inr rfl) hT.1 hT.2 (hr.adj i) h1.symm h2
    (hr.adj j).symm he.symm (fun e => hij (hr.inj e)) hA h3
  obtain ⟨k, rfl⟩ := hr.of_adj v1.symm
  refine ⟨k, hv, v3, ?_⟩
  have a1 := hr.chord hF v2
  have a2 := hr.chord hF v4
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
  · exact absurd (a1.trans a2.symm) hij
  · exact .inr ⟨a1, eq_sub_of_add_eq a2.symm⟩
  · exact .inl ⟨eq_sub_of_add_eq a1.symm, a2⟩
  · exact absurd (add_right_cancel (a1.symm.trans a2)) hij

/-- "Hence each exterior vertex meets at most two successive members, or three successive members with the
middle one exceptional." -/
theorem exterior_meets (hd : 6 ≤ d) (hT : T.FewLow) (hr : T.Cyc A r) {e : Fin 13} (he : e ≠ A)
    (hA : ¬ T.Adj A e) :
    (∀ i j, T.Adj e (r i) → T.Adj e (r j) → j = i ∨ j = i + 1 ∨ i = j + 1) ∨
    ∃ k, T.deg (r k) = 4 ∧ ∀ i, T.Adj e (r i) ↔ i = k - 1 ∨ i = k ∨ i = k + 1 := by
  have hF : T.Flag := noSep_flag noSepTriangle (by omega) hT
  by_cases h : ∀ i j, T.Adj e (r i) → T.Adj e (r j) → j = i ∨ j = i + 1 ∨ i = j + 1
  · exact .inl h
  right
  push Not at h
  obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := h
  have hn : ¬ T.Adj (r i) (r j) := fun h => by
    rcases hr.chord hF h with h | h
    exacts [h4 h, h5 h]
  obtain ⟨k, dk, ke, hk⟩ := skip hT hr he hA (Ne.symm h3) h1 h2 hn
  have near : ∀ i j, i ≠ j → T.Adj e (r i) → T.Adj e (r j) → Near i j := by
    intro i j hij h1 h2
    by_cases ha : T.Adj (r i) (r j)
    · rcases hr.chord hF ha with h | h
      · exact .inl (by rw [h]; ring)
      · exact .inr (.inl (by rw [h]; ring))
    · obtain ⟨k, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := skip hT hr he hA hij h1 h2 ha
      · exact .inr (.inr (.inl (by ring)))
      · exact .inr (.inr (.inr (by ring)))
  have hm : T.Adj e (r (k - 1)) ∧ T.Adj e (r (k + 1)) := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
  refine ⟨k, dk, fun m => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hcon
    push Not at hcon
    have n1 := zmod_ne hd (m := 1) (by omega) (by omega)
    have n2 := zmod_ne hd (m := 2) (by omega) (by omega)
    push_cast at n1 n2
    exact no_four_near hd (near (k - 1) k (fun e => n1 (by linear_combination -e)) hm.1 ke.symm)
      (near (k - 1) (k + 1) (fun e => n2 (by linear_combination -e)) hm.1 hm.2)
      (near (k - 1) m hcon.1.symm hm.1 h)
      (near k (k + 1) (fun e => n1 (by linear_combination -e)) ke.symm hm.2)
      (near k m hcon.2.1.symm ke.symm h) (near (k + 1) m hcon.2.2.symm hm.2 h)
  · rintro (rfl | rfl | rfl)
    exacts [hm.1, ke.symm, hm.2]

/-- the alternating triple "would require three exceptions" -/
theorem no_alternating (hT : T.FewLow) {r : ZMod 6 → Fin 13} (hr : T.Cyc A r) {e : Fin 13} (he : e ≠ A)
    (hA : ¬ T.Adj A e) (i : ZMod 6) (h1 : T.Adj e (r i)) (h2 : T.Adj e (r (i + 2)))
    (h3 : T.Adj e (r (i - 2))) : False := by
  have hF : T.Flag := noSep_flag noSepTriangle (by omega) hT
  have nadj : ∀ i j : ZMod 6, j - i = 2 ∨ j - i = -2 → ¬ T.Adj (r i) (r j) := by
    intro i j hij h
    have := hr.chord hF h
    clear * - this hij; revert i j; decide
  have key : ∀ i j k : ZMod 6, (i = k - 1 ∧ j = k + 1 ∨ i = k + 1 ∧ j = k - 1) →
      (j = i + 2 → k = i + 1) ∧ (j = i - 2 → k = i - 1) := by decide
  obtain ⟨k1, d1, -, a1⟩ := skip hT hr he hA (by clear * -; revert i; decide) h1 h2 (nadj _ _ (.inl (by ring)))
  obtain ⟨k2, d2, -, a2⟩ := skip hT hr he hA (by clear * -; revert i; decide) h1 h3 (nadj _ _ (.inr (by ring)))
  obtain ⟨k3, d3, -, a3⟩ := skip hT hr he hA (i := i + 2) (j := i - 2) (by clear * -; revert i; decide) h2 h3
    (nadj _ _ (.inl (by clear * -; revert i; decide)))
  have e1 := (key _ _ _ a1).1 rfl
  have e2 := (key _ _ _ a2).2 rfl
  have e3 := (key _ _ _ a3).1 (by clear * -; revert i; decide)
  subst e1 e2 e3
  exact hT.not_three d1 d2 d3 (fun e => by have := hr.inj e; clear * - this; revert i; decide)
    (fun e => by have := hr.inj e; clear * - this; revert i; decide)
    (fun e => by have := hr.inj e; clear * - this; revert i; decide)
end link

end disks

/-! ### Positions in the ring -/
open Ch5Pos

/-- "Only the insertion `I` can have degree five in the hexagon, since all other vertices have at least two
neighbors on `R`": `I = S₀` has one, `M = S_x` three, the others two. -/
theorem nbrs_on_R : ∀ x ∈ ({1, 2, 3} : Finset (Fin 6)), ∀ j : Fin 6,
    (Dl.filter (adjF (ringK x) (S j))).card = if j = 0 then 1 else if j = x then 3 else 2 := by
  decide +kernel

/-- "Thus `x = 1` and `Y = S₅` in this situation", the middle vertex `S₀ = I` being the center of a fan;
otherwise the diagonal of the quadrilateral "is therefore `S₀S₃`. Then `x = 1` or `2`, and `Y = S_{3+x}`."
The faces listed are those inside the hexagon. -/
theorem positions_text (T : SphereTri 13) (x : Fin 6) (A : Fin 13) (r s : Fin 6 → Fin 13)
    (hR : IsRing T x A r s) (hx : x = 1 ∨ x = 2 ∨ x = 3) : ∃ y, T.deg (s y) = 4 ∧
    ((x = 1 ∧ y = 5 ∧ ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 6)), {s 0, s i, s (i + 1)} ∈ T.faces) ∨
     ((x = 1 ∨ x = 2) ∧ y = 3 + x ∧ {s x, s (x - 1), s (x + 1)} ∈ T.faces ∧
        {s y, s (y - 1), s (y + 1)} ∈ T.faces ∧ {s 0, s 3, s (3 - x)} ∈ T.faces ∧
        {s 0, s 3, s (y + if x = 1 then 1 else -1)} ∈ T.faces)) := by
  obtain ⟨σ, h0, hr, hs⟩ := exists_perm hR
  have h := lab hR hx h0 hr hs
  have allE : ∀ v ∈ El, ∃ i, v = S i := by decide
  have hSE : ∀ i, S i ∈ El := by decide
  obtain ⟨y, hy, y7, yM, hadj, kM, kY, h5⟩ := h.exact hx (by
    obtain ⟨y, hy, h5⟩ := hR.low
    refine ⟨S y, hSE y, by rw [hs]; exact hy, fun v hv hne => ?_⟩
    obtain ⟨i, rfl⟩ := allE v hv
    rw [hs]; exact h5 i fun e => hne (by rw [e]))
  have hK := good hx
  obtain ⟨y₀, d₀, -⟩ := hR.low
  have hy₀ : S y₀ = y := by
    by_contra hne
    have := h5 (S y₀) (hSE y₀) hne
    rw [hs, d₀] at this; omega
  have fc : ∀ i j k, ({S i, S j, S k} : Finset (Fin 13)).image σ ∈ T.faces → {s i, s j, s k} ∈ T.faces := by
    intro i j k h; rwa [im3, hs, hs, hs] at h
  have inS : ∀ i j, S i = S j → i = j := by decide
  refine ⟨y₀, d₀, ?_⟩
  rcases hx with rfl | rfl | rfl
  · -- `M = 8`
    have : ∀ y ∈ El, y ≠ 7 → y ≠ S 1 → ¬ adjF (ringK 1) (S 1) y → y = 12 ∨ y = 10 ∨ y = 11 := by
      decide +kernel
    rcases this y hy y7 yM hadj with rfl | rfl | rfl
    · -- the middle vertex is `I`
      rcases quad h hK (M := 8) (p := 7) (q := 9) (Y := 12) (c := 11) (d := 7) (q' := 10)
        (p' := 11) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · obtain rfl : y₀ = 5 := inS _ _ hy₀
        refine .inl ⟨rfl, rfl, fun i hi => fc 0 i (i + 1) (H _ ?_)⟩
        revert i; decide +kernel
      · exact (third_ear (by decide +kernel) H 10 (by decide +kernel)
          (h5 10 (by decide) (by decide))).elim
    · rcases quad h hK (M := 8) (p := 9) (q := 7) (Y := 10) (c := 9) (d := 11) (q' := 12)
        (p' := 11) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
      · exact (third_ear (by decide +kernel) H 12 (by decide +kernel)
          (h5 12 (by decide) (by decide))).elim
    · -- opposite ears
      rcases quad h hK (M := 8) (p := 7) (q := 9) (Y := 11) (c := 10) (d := 12) (q' := 10)
        (p' := 12) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · obtain rfl : y₀ = 4 := inS _ _ hy₀
        exact .inr ⟨.inl rfl, by decide, fc _ _ _ (H _ (by decide +kernel)), fc _ _ _ (H _ (by decide +kernel)),
          fc _ _ _ (H _ (by decide +kernel)), fc _ _ _ (H _ (by decide +kernel))⟩
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
  · -- `M = 9`
    have : ∀ y ∈ El, y ≠ 7 → y ≠ S 2 → ¬ adjF (ringK 2) (S 2) y → y = 11 ∨ y = 12 := by
      decide +kernel
    rcases this y hy y7 yM hadj with rfl | rfl
    · rcases quad h hK (M := 9) (p := 10) (q := 8) (Y := 11) (c := 10) (d := 12) (q' := 7)
        (p' := 12) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
    · rcases quad h hK (M := 9) (p := 10) (q := 8) (Y := 12) (c := 11) (d := 7) (q' := 7)
        (p' := 11) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · obtain rfl : y₀ = 5 := inS _ _ hy₀
        exact .inr ⟨.inr rfl, by decide, fc _ _ _ (H _ (by decide +kernel)), fc _ _ _ (H _ (by decide +kernel)),
          fc _ _ _ (H _ (by decide +kernel)), fc _ _ _ (H _ (by decide +kernel))⟩
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
  · -- `M = 10`: `I` would be opposite
    have : ∀ y ∈ El, y ≠ 7 → y ≠ S 3 → ¬ adjF (ringK 3) (S 3) y → y = 12 ∨ y = 8 := by
      decide +kernel
    rcases this y hy y7 yM hadj with rfl | rfl
    · rcases quad h hK (M := 10) (p := 11) (q := 9) (Y := 12) (c := 11) (d := 7) (q' := 8)
        (p' := 7) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
      · exact (third_ear (by decide +kernel) H 8 (by decide +kernel)
          (h5 8 (by decide) (by decide))).elim
    · rcases quad h hK (M := 10) (p := 9) (q := 11) (Y := 8) (c := 7) (d := 9) (q' := 12)
        (p' := 7) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
      · exact (third_ear (by decide +kernel) H 12 (by decide +kernel)
          (h5 12 (by decide) (by decide))).elim

end Ch5Text
end KeplerHand
