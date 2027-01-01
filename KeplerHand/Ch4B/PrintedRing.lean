module

public import KeplerHand.Ch4B.PrintedText

/-! Section 4, "Four units of excess", `r ≤ 1`: the sentences of the text about the outside ring, its
ears, the links at `U, V` and the opposites of `T`. The outside ring of `U` is `T.ring U`, the vertices
outside the closed star `T.star U` that have a neighbor on the link `T.lk U`; `T.out U` is everything
outside the star. An ear is a vertex with two neighbors in the polygon. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
open Finset
variable {n : ℕ}

/-- The faces at a vertex whose link is `a b c d`. -/
theorem tri4 {T : SphereTri n} {v a b c d x y : Fin n} (f0 : T.Tri v a b) (f1 : T.Tri v b c)
    (f2 : T.Tri v c d) (f3 : T.Tri v d a) (hac : a ≠ c) (hbd : b ≠ d) (h : T.Tri v x y) :
    ({x, y} : Finset (Fin n)) = {a, b} ∨ ({x, y} : Finset (Fin n)) = {b, c} ∨
      ({x, y} : Finset (Fin n)) = {c, d} ∨ ({x, y} : Finset (Fin n)) = {d, a} := by
  rcases nbr4 f0 f1 f2 f3 hac hbd h.adj with e | e | e | e <;> rw [e] at h ⊢
  · rcases f0.two f3.swap hbd h with k | k <;> simp [k, pair_comm]
  · rcases f0.swap.two f1 hac h with k | k <;> simp [k, pair_comm]
  · rcases f1.swap.two f2 hbd h with k | k <;> simp [k, pair_comm]
  · rcases f2.swap.two f3 hac.symm h with k | k <;> simp [k, pair_comm]

/-- `k`: the total excess among the neighbors of `U` -/
noncomputable def kEx (T : SphereTri n) (U : Fin n) : ℕ := ∑ v ∈ T.lk U, (T.deg v - 5)
/-- `z`: the number of lows in the link of `U` -/
noncomputable def zLow (T : SphereTri n) (U : Fin n) : ℕ := ((T.lk U).filter fun v => T.deg v = 4).card

namespace Twelve
variable {T : SphereTri 12} (h : Twelve T)
include h

theorem few : T.FewLow := by
  refine ⟨h.four, le_trans ?_ h.exc⟩
  rw [← T.deficit12, card_filter]
  exact sum_le_sum fun v _ => by split_ifs <;> omega

theorem good (U : Fin 12) : T.Good U := h.few.good (.inl rfl) U

theorem out_card (U : Fin 12) : (T.out U).card + T.deg U = 11 := by
  have := card_E (T := T) (a := U); omega
theorem out_two (U : Fin 12) : 2 ≤ (T.out U).card := by
  have := h.out_card U; have := h.le_seven U; omega

/-- "At a high vertex of degree `d` the outside ring has length `d + k - z ≤ 11 - d`." -/
theorem ring_length (U : Fin 12) : (T.ring U).card + T.zLow U = T.deg U + T.kEx U ∧
    (T.ring U).card + T.deg U ≤ 11 := by
  have h1 := (h.good U).ring_card eulerSides (h.out_two U)
  have h2 : (T.ring U).card ≤ (T.out U).card := card_filter_le _ _
  have h3 := h.out_card U
  have h4 : ∑ v ∈ T.lk U, T.deg v + T.zLow U = 5 * T.deg U + T.kEx U := by
    rw [zLow, kEx, card_filter, ← card_R, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by have := h.four v; split_ifs <;> omega
  omega

omit h in
theorem zLow_eq {U : Fin 12} {r w : ZMod 6 → Fin 12} (hR : T.Ring U r w) :
    (univ.filter fun i => T.deg (r i) = 4).card = T.zLow U := by
  rw [← card_image_of_injective _ hR.cyc.inj, zLow]
  congr 1; ext v
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_R]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨hR.cyc.adj i, hi⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨i, rfl⟩ := hR.cyc.of_adj h1
    exact ⟨i, h2, rfl⟩

theorem ringAt {U : Fin 12} (hU : 6 ≤ T.deg U) : ∃ r w : ZMod 6 → Fin 12, T.Ring U r w := by
  obtain ⟨x, y, -, -, -, hf⟩ := T.exists_face U
  exact exists_ring (h.six hU) hf

/-- "Indeed the only shorter option `k = 0`, `z = 2` puts a degree-five vertex inside a quadrilateral,
impossible." -/
theorem no_short {U : Fin 12} (hU : 6 ≤ T.deg U) : ¬ (T.kEx U = 0 ∧ T.zLow U = 2) := fun ⟨k0, z2⟩ => by
  obtain ⟨r, w, hR⟩ := h.ringAt hU
  obtain ⟨i, hi⟩ := h.case_two hR (h.six hU) ((zLow_eq hR).trans z2)
  have := single_le_sum (f := fun v => T.deg v - 5) (fun _ _ => Nat.zero_le _) (mem_R.2 (hR.cyc.adj i))
  unfold kEx at k0
  omega

/-- That option is a quadrilateral with one vertex inside. -/
theorem short_count {U : Fin 12} (hU : 6 ≤ T.deg U) (k0 : T.kEx U = 0) (z2 : T.zLow U = 2) :
    (T.ring U).card = 4 ∧ (T.out U \ T.ring U).card = 1 := by
  have h1 := (h.ring_length U).1
  have h2 := h.six hU
  have h3 := h.out_card U
  have h4 := card_sdiff_of_subset (filter_subset (fun e => 0 < T.k (T.star U) e) (T.out U))
  change (T.out U \ T.ring U).card = (T.out U).card - (T.ring U).card at h4
  omega

/-- "At either high the ring is a pentagon": five vertices, all that lie outside the star, and a
triangulated polygon. -/
theorem pentagon {U : Fin 12} (hU : 6 ≤ T.deg U) : (T.ring U).card = 5 ∧ T.ring U = T.out U ∧
    T.kEx U + 1 = T.zLow U ∧ T.Side (T.out U) ∧ ∀ e ∈ T.out U, T.w (T.out U) e = 1 := by
  obtain ⟨r, w, hR⟩ := h.ringAt hU
  have h1 := h.ring_length U
  have h2 := h.six hU
  have h3 := h.out_card U
  have h4 := h.ring_low hR h2
  rw [zLow_eq hR] at h4
  have h5 := h.no_short hU
  have hc : (T.ring U).card = 5 := by omega
  have he : T.ring U = T.out U := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  refine ⟨hc, he, by omega, (h.good U).side eulerSides (card_pos.1 (by omega)), fun e hm => ?_⟩
  exact (h.good U).w_ring eulerSides (h.out_two U) (he ▸ hm)

/-- A low vertex on the link has one neighbor outside, the merger. -/
theorem merger_unique {U x e e' : Fin 12} (hx : T.Adj U x) (dx : T.deg x = 4) (he : e ∈ T.out U)
    (he' : e' ∈ T.out U) (a : T.Adj x e) (a' : T.Adj x e') : e = e' := by
  classical
  have h1 := ((h.good U).member hx).1
  have h2 := T.k_compl (T.star U) x
  have h3 : T.k (T.out U) x = 1 := by unfold out; omega
  rw [k_eq_card] at h3
  exact card_le_one.1 h3.le _ (mem_filter.2 ⟨he, a⟩) _ (mem_filter.2 ⟨he', a'⟩)

/-- "Its ears must lie at mergers or exterior lows, by the number of neighbors they have in the first
ring": an ear of degree at least five sees three vertices of the link, so it is a merger. -/
theorem ear {U e : Fin 12} (he : e ∈ T.out U) (h2 : T.k (T.out U) e = 2) :
    T.deg e = 4 ∨ ∃ x, T.deg x = 4 ∧ T.Adj U x ∧ T.Adj x e := by
  classical
  by_cases h4 : T.deg e = 4
  · exact .inl h4
  right
  obtain ⟨n1, n2⟩ := mem_E.1 he
  have h5 := h.four e
  have h6 := T.k_compl (T.star U) e
  have h7 : T.k (T.star U)ᶜ e = 2 := h2
  have h8 : 2 < ((T.star U).filter (T.Adj e)).card := by rw [← k_eq_card]; omega
  obtain ⟨b, hb, c, hc, d, hd, bc, bd, cd⟩ := two_lt_card.1 h8
  have mem : ∀ b ∈ (T.star U).filter (T.Adj e), T.Adj U b ∧ T.Adj e b := fun b hb => by
    obtain ⟨k1, k2⟩ := mem_filter.1 hb
    rcases mem_N.1 k1 with rfl | k1
    · exact absurd k2.symm n2
    · exact ⟨k1, k2⟩
  have sq : ∀ b c, T.Adj U b ∧ T.Adj e b → T.Adj U c ∧ T.Adj e c → b ≠ c → ¬ T.Adj b c →
      ∃ x, T.deg x = 4 ∧ T.Adj U x ∧ T.Adj x e := fun b c hb hc k1 k2 => by
    obtain ⟨x, x1, x2, -, -, x3⟩ := (h.good U).sq b c e hb.1 hc.1 hb.2 hc.2 k1 n1 k2 fun k => n2 k.symm
    exact ⟨x, x1, x2.symm, x3⟩
  have mb := mem b hb; have mc := mem c hc; have md := mem d hd
  by_cases a1 : T.Adj b c
  swap; · exact sq b c mb mc bc a1
  by_cases a2 : T.Adj b d
  swap; · exact sq b d mb md bd a2
  by_cases a3 : T.Adj c d
  swap; · exact sq c d mc md cd a3
  exact absurd a3 (h.flag.opp h.four (h.flag _ _ _ mb.1 a1 mc.1) (h.flag _ _ _ mb.1 a2 md.1) cd)

/-- "If `r = 0` the ring would be a triangulated pentagon with just one possible ear, the merger at
`X`." By `two_ears` this is impossible, see `two_highs`. -/
theorem one_ear (he : T.excess = 1) {U : Fin 12} (hU : 6 ≤ T.deg U) :
    (T.ring U).card = 5 ∧ ∃ X, T.deg X = 4 ∧ T.Adj U X ∧
      ∀ e ∈ T.out U, T.k (T.out U) e = 2 → T.Adj X e := by
  obtain ⟨p1, -, p3, -, -⟩ := h.pentagon hU
  have hz : 0 < T.zLow U := by omega
  obtain ⟨X, hX⟩ := card_pos.1 hz
  obtain ⟨hX1, dX⟩ := mem_filter.1 hX
  have uniq : ∀ v, T.deg v = 4 → v = X := fun v hv => by
    by_contra k
    have := sum2 (f := fun v => 5 - T.deg v) k
    rw [T.deficit12] at this
    simp only [hv, dX, he] at this
    omega
  refine ⟨p1, X, dX, mem_R.1 hX1, fun e he h2 => ?_⟩
  rcases h.ear he h2 with k | ⟨x, x1, -, x3⟩
  · exact absurd (uniq e k ▸ mem_R.1 hX1) (mem_E.1 he).2
  · rwa [← uniq x x1]

/-- "If `U, V` are adjacent they are both adjacent to `C` and `X`. These lows are the opposites of `UV`,
since every triangle is facial." -/
theorem adjacent_highs {U V C X : Fin 12} (hU : 6 ≤ T.deg U) (hV : 6 ≤ T.deg V) (hUV : T.Adj U V)
    (hCX : C ≠ X) (dC : T.deg C = 4) (dX : T.deg X = 4) :
    (T.Adj U C ∧ T.Adj U X ∧ T.Adj V C ∧ T.Adj V X) ∧ T.Tri U V C ∧ T.Tri U V X := by
  classical
  have lows : ∀ v, T.deg v = 4 → v = C ∨ v = X := fun v hv => by
    by_contra k
    push Not at k
    have := h.lows3 hCX (Ne.symm k.1) (Ne.symm k.2) dC dX; omega
  have both : ∀ U V, 6 ≤ T.deg U → 6 ≤ T.deg V → T.Adj U V → T.Adj U C ∧ T.Adj U X := by
    intro U V hU hV hadj
    obtain ⟨r, w, hR⟩ := h.ringAt hU
    obtain ⟨i, rfl⟩ := hR.cyc.of_adj hadj
    have h2 := h.ring_two hR (h.six hU) hV
    have hs : (univ.filter fun i => T.deg (r i) = 4).image r = {C, X} := by
      refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
        simpa using lows _ (mem_filter.1 hj).2
      · rw [card_image_of_injective _ hR.cyc.inj, h2]; exact card_le_two
    have hm : ∀ v, v ∈ ({C, X} : Finset (Fin 12)) → T.Adj U v := fun v hv => by
      rw [← hs] at hv
      obtain ⟨j, -, rfl⟩ := mem_image.1 hv
      exact hR.cyc.adj j
    exact ⟨hm C (by simp), hm X (by simp)⟩
  obtain ⟨u1, u2⟩ := both U V hU hV hUV
  obtain ⟨v1, v2⟩ := both V U hV hU hUV.symm
  exact ⟨⟨u1, u2, v1, v2⟩, h.flag _ _ _ hUV v1 u1, h.flag _ _ _ hUV v2 u2⟩

/-- `U, V` not adjacent: the link of `U` is `R₀, …, R₅` with the low vertex `R₀`, the pentagon is
`M, S₁, …, S₄`, and "the low ear is `S_k` with `k = 2` or `3`", adjacent to `V`. -/
theorem apart_ring {U V : Fin 12} (hUV : U ≠ V) (hU : 6 ≤ T.deg U) (hV : 6 ≤ T.deg V)
    (nUV : ¬ T.Adj U V) : ∃ r w : ZMod 6 → Fin 12, One T U r w ∧
      ∃ k : ZMod 6, (k = 2 ∨ k = 3) ∧ T.deg (w k) = 4 ∧ T.Adj V (w k) := by
  have highs : ∀ v, v ≠ U → v ≠ V → T.deg v ≤ 5 := fun v h1 h2 => h.highs hUV h1.symm h2.symm hU hV
  obtain ⟨r, w, hR⟩ := h.ringAt hU
  have d := h.six hU
  rcases h.ring_low hR d with c1 | c2
  · obtain ⟨-, i₀, o, -, k, hk, l, V', hV', n1, -, n2⟩ := h.case_one hR d c1
    obtain rfl : V' = V := by
      by_contra n; have := highs V' n1 n; omega
    exact ⟨_, _, o, k, hk, l, n2⟩
  · obtain ⟨i, hi⟩ := h.case_two hR d c2
    have hiV : r i = V := by
      by_contra n; have := highs _ (hR.cyc.adj i).1.symm n; omega
    exact absurd (hiV ▸ hR.cyc.adj i) nUV

/-- "Each high is adjacent to one low, and these two lows are different." -/
theorem apart_lows {U V : Fin 12} (hUV : U ≠ V) (hU : 6 ≤ T.deg U) (hV : 6 ≤ T.deg V)
    (nUV : ¬ T.Adj U V) : ∃ l l', l ≠ l' ∧ T.deg l = 4 ∧ T.deg l' = 4 ∧ T.Adj U l ∧ ¬ T.Adj U l' ∧
      T.Adj V l' ∧ ¬ T.Adj V l ∧ ∀ v, T.deg v = 4 → v = l ∨ v = l' := by
  obtain ⟨r, w, o, k, -, l, n⟩ := h.apart_ring hUV hU hV nUV
  obtain ⟨r', w', o', -⟩ := h.apart_ring hUV.symm hV hU fun x => nUV x.symm
  have wr := h.wr o.ring
  have one : ∀ v, T.Adj V v → T.deg v = 4 → v = r' 0 := fun v a d => by
    obtain ⟨j, rfl⟩ := o'.ring.cyc.of_adj a
    by_cases j0 : j = 0
    · rw [j0]
    · have := o'.five j j0; omega
  refine ⟨r 0, w k, (wr k 0).symm, o.l0, l, o.ring.cyc.adj 0, fun a => ?_, n, fun a => ?_, fun v hv => ?_⟩
  · obtain ⟨j, e⟩ := o.ring.cyc.of_adj a; exact wr _ _ e
  · exact wr k 0 ((one _ n l).trans (one _ a o.l0).symm)
  · by_contra c
    push Not at c
    have := h.lows3 (wr k 0).symm c.1.symm c.2.symm o.l0 l; omega

section one
variable {U : Fin 12} {r w : ZMod 6 → Fin 12} (o : One T U r w) (hU : 6 ≤ T.deg U)
include o

theorem One.low_link {x : Fin 12} (hx : T.Adj U x) (d : T.deg x = 4) : x = r 0 := by
  obtain ⟨j, rfl⟩ := o.ring.cyc.of_adj hx
  by_cases j0 : j = 0
  · rw [j0]
  · have := o.five j j0; omega

theorem One.w_out (i : ZMod 6) : w i ∈ T.out U :=
  mem_E.2 ⟨o.ring.wU i, fun a => by obtain ⟨j, e⟩ := o.ring.cyc.of_adj a; exact h.wr o.ring _ _ e⟩

include hU

/-- "One ear in its pentagon is the merger, the other the exterior low", with `M = w 0`, `S_k = w k`. -/
theorem One.ears {k : ZMod 6} (hk : k = 2 ∨ k = 3) (l : T.deg (w k) = 4) (e : Fin 12) (he : e ∈ T.out U) :
    T.k (T.out U) e = 2 ↔ e = w 0 ∨ e = w k := by
  obtain ⟨w5, wn, r1, r2, r3, r4, r5, r0, x1, x2, x3, x4, x5⟩ := One.facts h o hU
  have wr := h.wr o.ring
  have nk : w 0 ≠ w k := wn _ _ (by decide) (by rcases hk with rfl | rfl <;> decide)
    (by rcases hk with rfl | rfl <;> decide)
  have aM : T.Adj (r 0) (w 0) := r0.swap.adj
  have only : ∀ e ∈ T.out U, T.k (T.out U) e = 2 → e = w 0 ∨ e = w k := fun e he h2 => by
    rcases h.ear he h2 with d | ⟨x, d, a1, a2⟩
    · by_contra c
      push Not at c
      have ne : r 0 ≠ e := fun e' => (mem_E.1 he).2 (e' ▸ o.ring.cyc.adj 0)
      have := h.lows3 (wr k 0).symm ne c.2.symm o.l0 l; omega
    · obtain rfl := One.low_link h o a1 d
      exact .inl (h.merger_unique a1 d he (One.w_out h o 0) a2 aM)
  refine ⟨only e he, ?_⟩
  obtain ⟨-, -, -, hS, hw⟩ := h.pentagon hU
  have two : ∀ u ∈ T.out U, 2 ≤ T.k (T.out U) u := fun u hu => by
    obtain ⟨b1, b2⟩ := (h.good U).nbrs' (fun x y hx hy d d' =>
      (One.low_link h o hx.symm d).trans (One.low_link h o hy.symm d').symm) hu
    have c := T.k_compl (T.star U) u
    change _ + T.k (T.out U) u = _ at c
    have := h.four u
    by_cases h3 : 3 ≤ T.k (T.star U) u
    · obtain ⟨x, d, a1, a2⟩ := b2 h3
      obtain rfl := One.low_link h o a1.symm d
      have eM := h.merger_unique a1.symm d hu (One.w_out h o 0) a2 aM
      have := h.lows3 (wr k 0).symm (wr 0 0).symm nk.symm o.l0 l
      rw [← eM] at this; omega
    · omega
  obtain ⟨u, hu, v, hv, huv, ku, kv⟩ := two_ears (hS.chi eulerSides) hw two
  intro he'
  have mu := only u hu ku; have mv := only v hv kv
  rcases mu with rfl | rfl <;> rcases mv with rfl | rfl <;> rcases he' with rfl | rfl
  all_goals first | exact absurd rfl huv | assumption

/-- "The other high has four polygon neighbors, so it is adjacent to this exterior low." -/
theorem One.four_nbrs {V : Fin 12} (hUV : U ≠ V) (hV : 6 ≤ T.deg V) (nUV : ¬ T.Adj U V) :
    V ∈ T.out U ∧ T.k (T.out U) V = 4 ∧ ∀ e ∈ T.out U, e ≠ V → T.Adj V e := by
  classical
  have hm : V ∈ T.out U := mem_E.2 ⟨hUV.symm, nUV⟩
  obtain ⟨l1, l2, -, d1, d2, a1, a2, a3, a4, hl⟩ := h.apart_lows hUV hU hV nUV
  obtain ⟨b1, b2⟩ := (h.good U).nbrs' (fun x y hx hy d d' =>
      (One.low_link h o hx.symm d).trans (One.low_link h o hy.symm d').symm) hm
  have h3 : ¬ 3 ≤ T.k (T.star U) V := fun h3 => by
    obtain ⟨x, d, c1, c2⟩ := b2 h3
    rcases hl x d with rfl | rfl
    exacts [a4 c2.symm, a2 c1.symm]
  have c := T.k_compl (T.star U) V
  change _ + T.k (T.out U) V = _ at c
  have dV := h.six hV
  have co := h.out_card U
  have dU := h.six hU
  have hsub : (T.out U).filter (T.Adj V) ⊆ (T.out U).erase V := fun w hw => by
    obtain ⟨w1, w2⟩ := mem_filter.1 hw
    exact mem_erase.2 ⟨w2.1.symm, w1⟩
  have hc := card_le_card hsub
  rw [← k_eq_card, card_erase_of_mem hm] at hc
  have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hm, ← k_eq_card]; omega)
  refine ⟨hm, by omega, fun e he hne => ?_⟩
  have : e ∈ (T.out U).filter (T.Adj V) := by rw [heq]; exact mem_erase.2 ⟨hne, he⟩
  exact (mem_filter.1 this).2

/-- "Up to reversal `ABC` is `C R₁ M`": the faces at `C = R₀` are `U R₁`, `R₁ M`, `M R₅`, `R₅ U`. -/
theorem One.at_C {x y : Fin 12} (hf : T.Tri (r 0) x y) :
    ({x, y} : Finset (Fin 12)) = {U, r 1} ∨ ({x, y} : Finset (Fin 12)) = {r 1, w 0} ∨
      ({x, y} : Finset (Fin 12)) = {w 0, r 5} ∨ ({x, y} : Finset (Fin 12)) = {r 5, U} := by
  obtain ⟨-, -, -, -, -, -, r5, r0, -, -, -, -, -⟩ := One.facts h o hU
  have u0 : T.Tri U (r 0) (r 1) := o.ring.cyc.face 0
  have u5 : T.Tri U (r 5) (r 0) := o.ring.cyc.face 5
  exact tri4 (by perm u0) (by perm r0) (by perm r5) (by perm u5) (o.ring.wU 0).symm
    (fun e => absurd (o.ring.cyc.inj e) (by decide)) hf

/-- "The opposites of `T` are `U, R₅, S₁`", for the insertion face `C R₁ M`. -/
theorem One.opposites : T.Tri (r 0) (r 1) U ∧ T.Tri (r 0) (w 0) (r 5) ∧ T.Tri (r 1) (w 0) (w 1) ∧
    U ≠ w 0 ∧ r 5 ≠ r 1 ∧ w 1 ≠ r 0 := by
  obtain ⟨-, -, -, -, -, -, r5, -, x1, -, -, -, -⟩ := One.facts h o hU
  have u0 : T.Tri U (r 0) (r 1) := o.ring.cyc.face 0
  exact ⟨by perm u0, by perm r5, x1, (o.ring.wU 0).symm, fun e => absurd (o.ring.cyc.inj e) (by decide),
    h.wr o.ring _ _⟩

end one
end Twelve
end SphereTri

namespace Ch4B
open Finset SphereTri
variable {T : SphereTri 13} {T' : SphereTri 12} {t : Fin 13} {a b c X : Fin 12}

namespace Links
variable {U V C : Fin 12} {r s : ZMod 6 → Fin 12}

/-- "The six named `R, I, L` vertices are distinct." -/
theorem six (L : Links T' U V C X r s) (hF : T'.Flag) :
    ({r 2, r 3, r 4, s 2, s 3, s 4} : Finset (Fin 12)).card = 6 := by
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (L.hr.inj e)
  have sn : ∀ i j : ZMod 6, i ≠ j → s i ≠ s j := fun i j h e => h (L.hs.inj e)
  have cr := fun i j h1 h5 => L.cross hF i j h1 h5
  have e1 : ({s 2, s 3, s 4} : Finset (Fin 12)).card = 3 :=
    card_eq_three.2 ⟨_, _, _, sn _ _ (by decide), sn _ _ (by decide), sn _ _ (by decide), rfl⟩
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, e1]
  all_goals simp only [mem_insert, mem_singleton, not_or]
  · exact ⟨cr _ _ (by decide) (by decide), cr _ _ (by decide) (by decide), cr _ _ (by decide) (by decide)⟩
  · exact ⟨rn _ _ (by decide), cr _ _ (by decide) (by decide), cr _ _ (by decide) (by decide),
      cr _ _ (by decide) (by decide)⟩
  · exact ⟨rn _ _ (by decide), rn _ _ (by decide), cr _ _ (by decide) (by decide),
      cr _ _ (by decide) (by decide), cr _ _ (by decide) (by decide)⟩

/-- "The possibilities for the insertion face are `C U R_U`, `C V R_V`, `C R_U R_V`", besides `C U V`. -/
theorem at_C (L : Links T' U V C X r s) (dC : T'.deg C = 4) {x y : Fin 12} (hf : T'.Tri C x y) :
    ({x, y} : Finset (Fin 12)) = {U, V} ∨ ({x, y} : Finset (Fin 12)) = {V, s 2} ∨
      ({x, y} : Finset (Fin 12)) = {s 2, r 2} ∨ ({x, y} : Finset (Fin 12)) = {r 2, U} := by
  have f1 := L.hr.face 1; have g1 := L.hs.face 1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.r1] at f1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.s1] at g1
  have uv := L.uv; have cr := L.crr dC
  exact tri4 (by perm uv) (by perm g1) (by perm cr) (by perm f1)
    (by rw [← L.s0]; exact fun e => absurd (L.hs.inj e) (by decide))
    (by rw [← L.r0]; exact fun e => absurd (L.hr.inj e) (by decide)) hf

/-- "In the first the opposites of `T` are `V, R_V, I_U`": the face `C U R_U`. For `C V R_V` use
`L.symm`. -/
theorem side_opposites (L : Links T' U V C X r s) (dC : T'.deg C = 4) :
    T'.Tri C U V ∧ T'.Tri C (r 2) (s 2) ∧ T'.Tri U (r 2) (r 3) ∧ V ≠ r 2 ∧ s 2 ≠ U ∧ r 3 ≠ C := by
  have uv := L.uv
  exact ⟨by perm uv, L.crr dC, L.hr.face 2, by rw [← L.r0]; exact fun e => absurd (L.hr.inj e) (by decide),
    by rw [← L.s0]; exact fun e => absurd (L.hs.inj e) (by decide),
    by rw [← L.r1]; exact fun e => absurd (L.hr.inj e) (by decide)⟩

/-- "In the third they are `U, V` and the vertex across `R_U R_V` from `C`, which cannot be
`X, L_U, L_V` by chordlessness of the two links." -/
theorem mid_opposites (L : Links T' U V C X r s) (hF : T'.Flag) (dC : T'.deg C = 4) :
    T'.Tri C (r 2) U ∧ T'.Tri C (s 2) V ∧ U ≠ s 2 ∧ V ≠ r 2 ∧
      ∃ W, W ≠ C ∧ T'.Tri (r 2) (s 2) W ∧ W ≠ X ∧ W ≠ r 4 ∧ W ≠ s 4 := by
  have f1 := L.hr.face 1; have g1 := L.hs.face 1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.r1] at f1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.s1] at g1
  obtain ⟨W, hWC, hW, -⟩ := (L.crr dC).rot.other
  refine ⟨by perm f1, by perm g1, by rw [← L.s0]; exact fun e => absurd (L.hs.inj e) (by decide),
    by rw [← L.r0]; exact fun e => absurd (L.hr.inj e) (by decide), W, hWC, hW, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have a1 : T'.Adj (r 2) (r 5) := by rw [L.r5, ← e]; exact hW.swap.adj
    rcases L.hr.chord hF a1 with k | k <;> revert k <;> decide
  · have a1 : T'.Adj (r 2) (r 4) := by rw [← e]; exact hW.swap.adj
    rcases L.hr.chord hF a1 with k | k <;> revert k <;> decide
  · have a1 : T'.Adj (s 2) (s 4) := by rw [← e]; exact hW.rot.adj
    rcases L.hs.chord hF a1 with k | k <;> revert k <;> decide

end Links

namespace Del

theorem mem_abc {x y z : Fin 12} (e : ({x, y, z} : Finset (Fin 12)) = {a, b, c}) :
    (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) ∧ (z = a ∨ z = b ∨ z = c) := by
  have key : ∀ u, u ∈ ({x, y, z} : Finset (Fin 12)) → u = a ∨ u = b ∨ u = c := fun u hu => by
    rw [e] at hu; simpa using hu
  exact ⟨key _ (by simp), key _ (by simp), key _ (by simp)⟩

/-- An opposite of `T`: if `x y z` is the insertion face and `w` is across `x y` from `z` in `T'`, then
`T` and `w` are the opposites of `x y` in the original graph. -/
theorem opposite (h : Del T T' t a b c X) {x y z w : Fin 12} (e : ({x, y, z} : Finset (Fin 12)) = {a, b, c})
    (hf : T'.Tri x y w) (hw : w ≠ z) :
    T.Tri (t.succAbove x) (t.succAbove y) t ∧ T.Tri (t.succAbove x) (t.succAbove y) (t.succAbove w) := by
  obtain ⟨mx, my, -⟩ := mem_abc e
  refine ⟨(h.two hf.ne.1 mx my).rot, ((h.face _ _ _).1 hf).resolve_right fun k => ?_⟩
  exact hw (tri_cancel hf (k.trans e.symm))

/-- "The case `AB = UV` was already treated by (F8), since `T, X` would be opposite at `UV`": then `UV`
is a high edge of the original graph with the low opposites `T` and `X`. -/
theorem on_UV (h : Del T T' t a b c X) {U V C : Fin 12} (hU : 6 ≤ T'.deg U) (hV : 6 ≤ T'.deg V)
    (uvX : T'.Tri U V X) (e : ({U, V, C} : Finset (Fin 12)) = {a, b, c}) :
    T.Tri (t.succAbove U) (t.succAbove V) t ∧ T.Tri (t.succAbove U) (t.succAbove V) (t.succAbove X) ∧
      6 ≤ T.deg (t.succAbove U) ∧ 6 ≤ T.deg (t.succAbove V) ∧ T.deg t = 3 ∧ T.deg (t.succAbove X) = 4 := by
  obtain ⟨-, -, mC⟩ := mem_abc e
  obtain ⟨h1, h2⟩ := h.opposite e uvX (by
    rintro rfl; rcases mC with k | k | k
    exacts [h.aX k.symm, h.rot.aX k.symm, h.rot.rot.aX k.symm])
  exact ⟨h1, h2, by have := h.dg U; omega, by have := h.dg V; omega, h.dt, h.dX⟩

/-- "The last three form a face away from `T`": none of them is adjacent to `T`. -/
theorem face_away (h : Del T T' t a b c X) {p q : Fin 12} (m : T'.Tri X p q)
    (hp : ¬ (p = a ∨ p = b ∨ p = c)) (hq : ¬ (q = a ∨ q = b ∨ q = c)) :
    T.Tri (t.succAbove X) (t.succAbove p) (t.succAbove q) ∧ ¬ T.Adj t (t.succAbove X) ∧
      ¬ T.Adj t (t.succAbove p) ∧ ¬ T.Adj t (t.succAbove q) := by
  have inj := Fin.succAbove_right_injective (p := t)
  have na : ∀ x, ¬ (x = a ∨ x = b ∨ x = c) → ¬ T.Adj t (t.succAbove x) := fun x hx k => by
    have := nbr3 h.ab h.bc h.ca k
    simp only [inj.eq_iff] at this
    exact hx this
  exact ⟨((h.face _ _ _).1 m).resolve_right fun e => hp (mem_abc e).2.1, h.not_adj, na p hp, na q hq⟩

/-- "None can be an adjacent opposite pair, since the only complete subgraph on four vertices is
`T, A, B, C`": two adjacent vertices not adjacent to `T` are not both opposite one edge. -/
theorem no_opposite_pair (h : Del T T' t a b c X) {x y z w : Fin 13} (hz : T.Tri x y z) (hw : T.Tri x y w)
    (hzw : T.Adj z w) (nz : z ≠ t) (nw : w ≠ t) (az : ¬ T.Adj t z) : False := by
  have e := h.complete_four hz.adj hz.swap.adj hw.swap.adj hz.rot.adj hw.rot.adj hzw
  have : z ∈ ({t, t.succAbove a, t.succAbove b, t.succAbove c} : Finset (Fin 13)) := by rw [← e]; simp
  simp only [mem_insert, mem_singleton] at this
  rcases this with k | k | k | k
  exacts [nz k, az (k ▸ h.ab.adj), az (k ▸ h.ab.swap.adj), az (k ▸ h.ca.adj)]

/-- "If `U, V` are nonadjacent, neither can have been of degree seven in the original graph." -/
theorem not_seven (h : Del T T' t a b c X) (h12 : Twelve T') (hI : T.NoIndepThree) {U V : Fin 12}
    (hU : 6 ≤ T'.deg U) (hV : 6 ≤ T'.deg V) (hUV : U ≠ V) (nUV : ¬ T'.Adj U V) :
    T.deg (t.succAbove U) = 6 ∧ ¬ (U = a ∨ U = b ∨ U = c) := by
  have e := h.dg U
  have e' := h.dg V
  have d := h12.six hU
  have inj := Fin.succAbove_right_injective (p := t)
  have n1 : ¬ T.Adj (t.succAbove U) (t.succAbove V) := fun k => nUV ((h.adj _ _).2 k)
  have := hI {t.succAbove U, t.succAbove V} (by
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [hxy.1 rfl, n1 hxy, n1 hxy.symm, hxy.1 rfl])
  rw [sum_pair (inj.ne hUV)] at this
  by_cases hc : U = a ∨ U = b ∨ U = c
  · rw [ite_eq_left hc] at e; omega
  · rw [ite_eq_right hc] at e; exact ⟨by omega, hc⟩

/-- "Hence `A, B` now have degree five." The corners are `b, c` here, and `a` is the paper's `C`. -/
theorem ab_five (h : Del T T' t a b c X) (h12 : Twelve T') (hI : T.NoIndepThree) {U V : Fin 12}
    (hU : 6 ≤ T'.deg U) (hV : 6 ≤ T'.deg V) (hUV : U ≠ V) (nUV : ¬ T'.Adj U V)
    (hb : T'.deg b ≠ 4) (hc : T'.deg c ≠ 4) : T'.deg b = 5 ∧ T'.deg c = 5 := by
  have n1 := (h.not_seven h12 hI hU hV hUV nUV).2
  have n2 := (h.not_seven h12 hI hV hU hUV.symm fun k => nUV k.symm).2
  have b4 := h.four b; have c4 := h.four c
  have b5 := h12.highs (c := b) hUV (fun e => n1 (by simp [e])) (fun e => n2 (by simp [e])) hU hV
  have c5 := h12.highs (c := c) hUV (fun e => n1 (by simp [e])) (fun e => n2 (by simp [e])) hU hV
  omega

end Del
end Ch4B
end KeplerHand
