module

public import KeplerHand.Graph.Degrees
public import KeplerHand.Ch9A.Ring

/-! Chapter 2, Appendix A, second item at `H = 3`: three units of excess on fourteen vertices.

For a joined pair `a`, `b` of high vertices the link of `a` is read as `X, B, Y, D, E, F`. The
outside ring of `a` is a hexagon with one vertex `i` inside. If `i` has degree six it is the third
high vertex; if it has degree five the ring vertex `m` that it misses is the merger, and the third
high vertex is on the face that cuts off `m`. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand
open SphereTri

section
variable {T : SphereTri 14} {a b c x : Fin 14}

/-- (A2) at a high vertex -/
theorem high14 (h : T.excess = 3) {a : Fin 14} (ha : 6 ≤ T.deg a) : T.deg a = 6 ∧
    ∑ v ∈ T.lk a, (T.deg v - 5) ≤ ∑ v ∈ T.lk a, (5 - T.deg v) := by
  have hex := T.excess_add
  have h3 := T.deg_le_excess a
  have h4 := link_bound noSep fourCycle (.inr rfl) (by omega : ∑ v, (5 - T.deg v) ≤ 1) (a := a)
    (by omega)
  have := T.low_link a
  omega

/-- A high vertex with a high neighbor meets the vertex of degree four. -/
theorem low_of_joined (h : T.excess = 3) (hx : ∀ v, T.deg v < 5 → v = x) (ha : 6 ≤ T.deg a)
    (hb : 6 ≤ T.deg b) (hab : T.Adj a b) : T.Adj a x := by
  have h1 := (high14 h ha).2
  have h2 := Finset.single_le_sum (f := fun v => T.deg v - 5) (fun _ _ => Nat.zero_le _)
    (mem_R.2 hab)
  by_contra hn
  have : ∑ v ∈ T.lk a, (5 - T.deg v) = 0 := Finset.sum_eq_zero fun v hv => by
    by_contra h0
    have := hx v (by omega)
    exact hn (this ▸ mem_R.1 hv)
  omega

/-- A high vertex has at most one high neighbor. -/
theorem one_high (h : T.excess = 3) (ha : 6 ≤ T.deg a) (hb : 6 ≤ T.deg b) (hc : 6 ≤ T.deg c)
    (hbc : b ≠ c) (hab : T.Adj a b) : ¬ T.Adj a c := by
  intro hac
  have hex := T.excess_add
  have h1 := (high14 h ha).2
  have h3 := T.low_link a
  have h2 := Finset.sum_le_sum_of_subset (f := fun v => T.deg v - 5) (s := {b, c}) (t := T.lk a)
    (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact mem_R.2 (by assumption))
  rw [Finset.sum_pair hbc] at h2
  omega

set_option maxHeartbeats 1000000 in
/-- The third high vertex, for a joined pair. -/
theorem joined (h : T.excess = 3) (x4 : T.deg x = 4) (hx : ∀ v, T.deg v < 5 → v = x)
    (ha : T.deg a = 6) (hb : T.deg b = 6) (hc : T.deg c = 6)
    (hr : ∀ v, v ≠ a → v ≠ b → v ≠ c → T.deg v ≤ 5) (hac' : a ≠ c)
    (hab : T.Adj a b) (hac : ¬ T.Adj a c) (hbc : ¬ T.Adj b c) :
    T.Adj x a ∧ T.Adj x b ∧ ¬ T.Adj x c ∧
      ∀ v, T.deg v = 5 → ¬ (T.Adj v a ∧ T.Adj v b ∧ T.Adj v c) := by
  classical
  have hex := T.excess_add
  have hlow : ∑ v, (5 - T.deg v) ≤ 1 := by omega
  have hG := good_of_low noSep fourCycle (.inr rfl) hlow a
  have hU := (low_one hlow).2
  have hax := low_of_joined h hx ha.ge hb.ge hab
  have hbx := low_of_joined h hx hb.ge ha.ge hab.symm
  -- the link of `a`: `x, b, y, d, e, f`
  have X1 : T.F a x b := ⟨hax.1.symm, hab.1.symm, hbx.1.symm, hG.tri a x b hax hbx.symm hab⟩
  obtain ⟨y, d, e, f, A2, A3, A4, A5, A6, nA, -⟩ := link6 ha X1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nA
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨a6, a7, a8, a9⟩, ⟨a10, a11, a12⟩, ⟨a13, a14⟩, a15⟩ := nA
  -- a link vertex has just its two neighbors in the link
  have two : ∀ {u p q}, T.F a u p → T.F a u q → p ≠ q → ∀ v, T.Adj a v → T.Adj u v →
      v = p ∨ v = q := by
    intro u p q hp hq hpq v hv huv
    have := Finset.eq_of_subset_of_card_le (s := {p, q}) (t := (T.lk a).filter (T.Adj u)) (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.2 ⟨mem_R.2 hp.swap.adj, hp.adj'⟩
      · exact Finset.mem_filter.2 ⟨mem_R.2 hq.swap.adj, hq.adj'⟩)
      (by rw [hG.link hp.adj, Finset.card_pair hpq])
    have hv' : v ∈ (T.lk a).filter (T.Adj u) := Finset.mem_filter.2 ⟨mem_R.2 hv, huv⟩
    rw [← this] at hv'; simpa using hv'
  have main : ¬ T.Adj c x ∧ ¬ T.Adj c y := by
    have hcE : c ∈ T.out a := mem_E.2 ⟨hac'.symm, hac⟩
    have hEc := card_E (T := T) (a := a)
    have h2 : 2 ≤ (T.out a).card := by omega
    have h5 : ∀ v ∈ T.out a, 5 ≤ T.deg v := fun v hv => by
      by_contra hlt
      rw [hx v (by omega)] at hv
      exact (mem_E.1 hv).2 hax
    -- the ring is a hexagon
    have hsum : ∑ v ∈ T.lk a, T.deg v ≤ 30 := by
      have h1 := (high14 h ha.ge).2
      have h3 : ∑ v ∈ T.lk a, T.deg v + ∑ v ∈ T.lk a, (5 - T.deg v)
          = 5 * T.deg a + ∑ v ∈ T.lk a, (T.deg v - 5) := by
        rw [← card_R, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by omega
      omega
    have hrc := hG.ring_card eulerSides h2
    have hS := hG.side eulerSides (Finset.card_pos.1 (by omega))
    -- the vertex `i` inside
    obtain ⟨i, hiE, hir⟩ : ∃ i ∈ T.out a, i ∉ T.ring a := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card hcon; omega
    have hi0 : T.k (T.star a) i = 0 := by
      by_contra h0; exact hir (Finset.mem_filter.2 ⟨hiE, by omega⟩)
    have hsub : T.ring a = (T.out a).erase i := by
      apply Finset.eq_of_subset_of_card_le
      · exact fun v hv => Finset.mem_erase.2 ⟨fun e => hir (e ▸ hv), (Finset.mem_filter.1 hv).1⟩
      · rw [Finset.card_erase_of_mem hiE]
        have h1 := (high14 h ha.ge).2
        have : ∑ v ∈ T.lk a, 5 ≤ ∑ v ∈ T.lk a, T.deg v + ∑ v ∈ T.lk a, (5 - T.deg v) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun v _ => by omega
        have h3 : ∑ v ∈ T.lk a, T.deg v + ∑ v ∈ T.lk a, (5 - T.deg v)
            = 5 * T.deg a + ∑ v ∈ T.lk a, (T.deg v - 5) := by
          rw [← card_R, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by omega
        have h4 := Finset.single_le_sum (f := fun v => T.deg v - 5) (fun _ _ => Nat.zero_le _)
          (mem_R.2 hab)
        have h6 := T.low_link a
        omega
    have hr6 : (T.ring a).card = 6 := by rw [hsub, Finset.card_erase_of_mem hiE]; omega
    have hki := T.deg_split a i
    by_cases hci : c = i
    · -- degree six: `i` is the third high vertex
      subst hci
      exact ⟨T.k_zero.1 hi0 x (mem_N.2 (.inr hax)), T.k_zero.1 hi0 y (mem_N.2 (.inr A3.adj))⟩
    have hi5 : T.deg i = 5 := by
      have := h5 i hiE
      have := hr i (mem_E.1 hiE).1 (fun e => (mem_E.1 hiE).2 (e ▸ hab)) (Ne.symm hci)
      omega
    -- the ring vertex `m` that `i` misses
    obtain ⟨m, hm, him⟩ : ∃ m ∈ T.ring a, ¬ T.Adj i m := by
      by_contra hcon
      push Not at hcon
      have : (T.ring a).card ≤ T.k (T.out a) i := by
        rw [k_eq_card]
        exact Finset.card_le_card fun m hm =>
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hm).1, hcon m hm⟩
      omega
    have hmE := (Finset.mem_filter.1 hm).1
    have hχ := hS.chi eulerSides
    unfold chi at hχ
    rw [hG.sum_E eulerSides h2, hr6] at hχ
    have hφ : T.facesMeet (T.out a) 3 = 6 := by omega
    have hqi := (q_full (T := T) (T.out a) (v := i) (by omega)).1
    -- one face in the hexagon misses `i`
    let G := (T.faces.filter fun g => (g ∩ T.out a).card = 3).filter fun g => i ∉ g
    have hG1 : G.card ≤ 1 := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := T.faces.filter fun g => (g ∩ T.out a).card = 3) (fun g => i ∈ g)
      have h3 : ((T.faces.filter fun g => (g ∩ T.out a).card = 3).filter fun g => i ∈ g).card
          = 5 := by
        rw [← hi5, ← hqi, ← T.cnt_three _ _ hiE, cnt, Finset.filter_filter]
        congr 1; ext g; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
      have h4 : (T.faces.filter fun g => (g ∩ T.out a).card = 3).card = 6 := hφ
      have h6 : 5 + G.card = 6 := by rw [← h4, ← h3]; convert h1
      omega
    have inG : ∀ v ∈ T.out a, ∀ g ∈ T.faces, v ∈ g → (g ∩ T.out a).card = 3 → i ∉ g → g ∈ G :=
      fun v _ g hg _ h3 hi => Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hg, h3⟩, hi⟩
    -- the faces at `m`: `m` is the merger
    have hwm := hG.w_ring eulerSides h2 hm
    have hkm := T.k_eq (T.out a) m
    have hdm := T.deg_split a m
    have hqm := q_add_le hiE hmE (fun e => hir (e ▸ hm)) him
    have h5m := h5 m hmE
    obtain ⟨hm3, hmx⟩ := hG.nbrs hU hmE
    obtain ⟨x', x4', -, xm⟩ := hmx (by omega)
    obtain rfl := hU x' x x4' x4
    have hcm : c ≠ m := by rintro rfl; omega
    have hcx : ¬ T.Adj c x' := fun hcx => hcm (hG.one_out x4 hax.symm hcE hmE hcx.symm xm)
    refine ⟨hcx, fun hcy => ?_⟩
    obtain ⟨g, hg⟩ : ∃ g, g ∈ T.faces ∧ m ∈ g ∧ (g ∩ T.out a).card = 3 := by
      have : 0 < T.cnt (T.out a) 3 m := by rw [T.cnt_three _ _ hmE]; omega
      obtain ⟨g, hg⟩ := Finset.card_pos.1 this
      exact ⟨g, Finset.mem_filter.1 hg⟩
    have him' : i ≠ m := fun e => hir (e ▸ hm)
    have hgi : i ∉ g := fun hi => him ⟨him', g, hg.1, hi, hg.2.1⟩
    -- `c` is on that face
    have hcr : c ∈ T.ring a := by rw [hsub]; exact Finset.mem_erase.2 ⟨hci, hcE⟩
    have hwc := hG.w_ring eulerSides h2 hcr
    have hkc := T.k_eq (T.out a) c
    have hdc := T.deg_split a c
    have hc2 : T.k (T.star a) c ≤ 2 := by
      by_contra h3
      obtain ⟨z, z4, _, zc⟩ := (hG.nbrs hU hcE).2 (by omega)
      obtain rfl := hU z x' z4 x4
      exact hcx zc.symm
    obtain ⟨g', hg', hgi'⟩ : ∃ g', (g' ∈ T.faces ∧ c ∈ g' ∧ (g' ∩ T.out a).card = 3) ∧ i ∉ g' := by
      by_contra hcon
      push Not at hcon
      have h1 : T.cnt (T.out a) 3 c ≤ 2 := by
        by_cases hadj : T.Adj c i
        · rw [← two_at hadj]
          refine Finset.card_le_card fun g hg => ?_
          have hg := Finset.mem_filter.1 hg
          exact Finset.mem_filter.2 ⟨hg.1, hg.2.1, hcon g hg⟩
        · have : T.cnt (T.out a) 3 c = 0 := by
            refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun g hg hg' => ?_)
            exact hadj ⟨hci, g, hg, hg'.1, hcon g ⟨hg, hg'⟩⟩
          omega
      rw [T.cnt_three _ _ hcE] at h1
      omega
    have hgg : g = g' := Finset.card_le_one.1 hG1 g (inG m hmE g hg.1 hg.2.1 hg.2.2 hgi) g'
      (inG c hcE g' hg'.1 hg'.2.1 hg'.2.2 hgi')
    have hmc : T.Adj m c := ⟨hcm.symm, g, hg.1, hg.2.1, hgg ▸ hg'.2.1⟩
    -- the other face on `m c` has its third corner on the link of `a`
    obtain ⟨p, q, hpq, p1, p2, q1, q2, f1, f2, -, -⟩ := thirds hmc
    have third : ∀ z, z ≠ m → z ≠ c → ({m, c, z} : Finset (Fin 14)) ∈ T.faces → z ∈ T.out a →
        ({m, c, z} : Finset (Fin 14)) = g := by
      intro z z1 z2 hz hzE
      refine Finset.card_le_one.1 hG1 _ (inG m hmE _ hz (by simp) ?_ ?_) g
        (inG m hmE g hg.1 hg.2.1 hg.2.2 hgi)
      · rw [Finset.inter_eq_left.2, Finset.card_eq_three.2 ⟨m, c, z, hcm.symm, z1.symm, z2.symm, rfl⟩]
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      · exact fun hi => him ⟨him', _, hz, hi, by simp⟩
    obtain ⟨z, hzE, zm, zc⟩ : ∃ z, z ∉ T.out a ∧ T.Adj m z ∧ T.Adj c z := by
      by_cases hp : p ∈ T.out a
      · by_cases hq : q ∈ T.out a
        · exfalso
          have h1 : p ∈ ({m, c, q} : Finset (Fin 14)) := by
            rw [third q q1 q2 f2 hq, ← third p p1 p2 f1 hp]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h1 | h1 | h1
          exacts [p1 h1, p2 h1, hpq h1]
        · exact ⟨q, hq, ⟨q1.symm, _, f2, by simp, by simp⟩, ⟨q2.symm, _, f2, by simp, by simp⟩⟩
      · exact ⟨p, hp, ⟨p1.symm, _, f1, by simp, by simp⟩, ⟨p2.symm, _, f1, by simp, by simp⟩⟩
    have haz : T.Adj a z := by
      by_contra hn
      by_cases hza : z = a
      · subst hza; exact hac zc.symm
      · exact hzE (mem_E.2 ⟨hza, hn⟩)
    have hzx : z ≠ x' := fun e => hcx (e ▸ zc)
    have hxz : T.Adj x' z := by
      by_contra hn
      obtain ⟨u, u4, -, ux, -⟩ := hG.sq x' z m hax haz xm.symm zm hzx.symm
        (mem_E.1 hmE).1 hn fun h => (mem_E.1 hmE).2 h.symm
      exact ux.1 (hU u x' u4 x4)
    -- so it is `f`, which is not next to `y`
    have hzf : z = f := (two X1 A6.swap a9 z haz hxz).resolve_left
      fun e => hbc (e ▸ zc.symm)
    subst hzf
    have hyz : ¬ T.Adj y z := fun h => by
      rcases two A2.swap A3 a7 z haz h with e | e
      · exact a9 e.symm
      · exact a14 e.symm
    obtain ⟨u, u4, -, -, -, uc⟩ := hG.sq y z c A3.adj haz hcy zc a12 hac'.symm hyz
      fun h => hac h.symm
    obtain rfl := hU u x' u4 x4
    exact hcx uc.symm
  refine ⟨hax.symm, hbx.symm, fun h => main.1 h.symm, ?_⟩
  rintro v hv ⟨h1, h2, h3⟩
  rcases two X1.swap A2 a2 v h1.symm h2.symm with rfl | rfl
  · omega
  · exact main.2 h3.symm
end

/-- An independent triple of vertices does not touch one vertex of degree five. -/
theorem no_triple {n : ℕ} {T : SphereTri n} {v a b c : Fin n} (hv : T.deg v = 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (nab : ¬ T.Adj a b) (nac : ¬ T.Adj a c) (nbc : ¬ T.Adj b c) :
    ¬ (T.Adj v a ∧ T.Adj v b ∧ T.Adj v c) := by
  rintro ⟨⟨h1, f, hf, hvf, haf⟩, hb, hc⟩
  obtain ⟨p, p1, p2, rfl⟩ := T.face_eq_of_mem hf hvf haf h1.symm
  have X1 : T.F v a p := ⟨h1.symm, p1, p2.symm, hf⟩
  obtain ⟨q, r, s, X2, X3, X4, X5, -, all⟩ := link5 hv X1
  have nb : ∀ w, T.Adj v w → w = a ∨ w = p ∨ w = q ∨ w = r ∨ w = s := by
    rintro w ⟨hw, g, hg, h2, h3⟩
    rcases all g hg h2 with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3 <;>
      rcases h3 with h3 | h3 | h3 <;> first | exact absurd h3.symm hw | tauto
  have key : ∀ w, T.Adj v w → w ≠ a → ¬ T.Adj a w → w = q ∨ w = r := by
    intro w h2 h3 h4
    rcases nb w h2 with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h3
    · exact absurd X1.adj' h4
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd X5.swap.adj' h4
  rcases key b hb hab.symm nab with rfl | rfl <;> rcases key c hc hac.symm nac with rfl | rfl
  · exact hbc rfl
  · exact nbc X3.adj'
  · exact nbc X3.swap.adj'
  · exact hbc rfl

/-- **Fourteen vertices, excess three.** -/
theorem appA14Three : AppA14Three := by
  classical
  intro T h
  have hex := T.excess_add
  have hlow : ∑ v, (5 - T.deg v) = 1 := by omega
  obtain ⟨h4, hU⟩ := low_one hlow.le
  have h6 : ∀ v, T.deg v ≤ 6 := fun v => by
    by_contra hv; have := (high14 h (a := v) (by omega)).1; omega
  obtain ⟨x, x4⟩ : ∃ x, T.deg x = 4 := by
    by_contra hcon
    push Not at hcon
    have : ∑ v, (5 - T.deg v) = 0 := Finset.sum_eq_zero fun v _ => by
      have := h4 v; have := hcon v; omega
    omega
  have hx : ∀ v, T.deg v < 5 → v = x := fun v hv => hU v x (by have := h4 v; omega) x4
  have h3 : (Finset.univ.filter fun v => T.deg v = 6).card = 3 := by
    rw [← h, excess, Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ => by have := h6 v; split_ifs <;> omega
  obtain ⟨p, q, r, hpq, hpr, hqr, hs⟩ := Finset.card_eq_three.1 h3
  have mem : ∀ v, T.deg v = 6 ↔ v = p ∨ v = q ∨ v = r := fun v => by
    have : v ∈ Finset.univ.filter (fun v => T.deg v = 6) ↔ v ∈ ({p, q, r} : Finset (Fin 14)) := by
      rw [hs]
    simpa using this
  have dp := (mem p).2 (.inl rfl)
  have dq := (mem q).2 (.inr (.inl rfl))
  have dr := (mem r).2 (.inr (.inr rfl))
  -- a joined pair `a b` and the third `c`
  have fin : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → T.deg a = 6 → T.deg b = 6 → T.deg c = 6 →
      (∀ v, T.deg v = 6 → v = a ∨ v = b ∨ v = c) → ¬ T.Adj a c → ¬ T.Adj b c →
      ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T.deg a = 6 ∧ T.deg b = 6 ∧ T.deg c = 6 ∧
    (∀ v, v ≠ a → v ≠ b → v ≠ c → T.deg v = 4 ∨ T.deg v = 5) ∧
    (∃! x, T.deg x = 4) ∧ ¬ T.Adj a c ∧ ¬ T.Adj b c ∧
    (∀ v, T.deg v = 5 → ¬ (T.Adj v a ∧ T.Adj v b ∧ T.Adj v c)) ∧
    (T.Adj a b → ∀ x, T.deg x = 4 → T.Adj x a ∧ T.Adj x b ∧ ¬ T.Adj x c) := by
    intro a b c hab hac hbc da db dc hm nac nbc
    have hr : ∀ v, v ≠ a → v ≠ b → v ≠ c → T.deg v ≤ 5 := fun v h1 h2 h3 => by
      by_contra hv
      rcases hm v (by have := h6 v; omega) with h | h | h
      exacts [h1 h, h2 h, h3 h]
    refine ⟨a, b, c, hab, hac, hbc, da, db, dc, fun v h1 h2 h3 => ?_, ⟨x, x4, fun v hv => hU v x hv x4⟩,
      nac, nbc, ?_, ?_⟩
    · have := hr v h1 h2 h3; have := h4 v; omega
    · by_cases nab : T.Adj a b
      · exact (joined h x4 hx da db dc hr hac nab nac nbc).2.2.2
      · exact fun v hv => no_triple hv hab hac hbc nab nac nbc
    · intro nab x' hx'
      obtain rfl := hU x' x hx' x4
      obtain ⟨h1, h2, h3, -⟩ := joined h x4 hx da db dc hr hac nab nac nbc
      exact ⟨h1, h2, h3⟩
  by_cases h1 : T.Adj p q
  · exact fin p q r hpq hpr hqr dp dq dr (fun v hv => (mem v).1 hv)
      (one_high h dp.ge dq.ge dr.ge hqr h1) (one_high h dq.ge dp.ge dr.ge hpr h1.symm)
  by_cases h2 : T.Adj p r
  · exact fin p r q hpr hpq hqr.symm dp dr dq (fun v hv => ((mem v).1 hv).imp_right Or.symm) h1
      (one_high h dr.ge dp.ge dq.ge hpq h2.symm)
  exact fin q r p hqr hpq.symm hpr.symm dq dr dp (fun v hv => or_assoc.1 ((mem v).1 hv).symm)
    (fun h => h1 h.symm) (fun h => h2 h.symm)

end KeplerHand
