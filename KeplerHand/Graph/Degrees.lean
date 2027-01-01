module

public import KeplerHand.Graph.Ring
public import KeplerHand.Graph.NoSep
public import KeplerHand.Contracts.Graph

/-! Chapter 2, Appendix A: at most one vertex of degree four. The degree lemma for thirteen
vertices, and for fourteen vertices with excess two. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n} {a b c e v : Fin n}

/-- Total deficit at most one: all degrees at least four, one vertex of degree four at most. -/
theorem low_one (h : ∑ v, (5 - T.deg v) ≤ 1) : (∀ v, 4 ≤ T.deg v) ∧ T.OneLow := by
  have h1 : ∀ v, 5 - T.deg v ≤ 1 := fun v =>
    (Finset.single_le_sum (f := fun v => 5 - T.deg v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)).trans h
  refine ⟨fun v => by have := h1 v; omega, fun u v hu hv => ?_⟩
  by_contra huv
  have h2 := Finset.sum_le_sum_of_subset (f := fun v => 5 - T.deg v) (Finset.subset_univ {u, v})
  rw [Finset.sum_pair huv, hu, hv] at h2
  omega

theorem good_of_low (hN : NoSep) (hF : FourCycle) (hn : n = 13 ∨ n = 14)
    (h : ∑ v, (5 - T.deg v) ≤ 1) (a : Fin n) : T.Good a := by
  obtain ⟨h4, hU⟩ := low_one h
  have hc : (Finset.univ.filter fun v => T.deg v = 4).card ≤ 1 :=
    Finset.card_le_one.2 fun u hu v hv =>
      hU u v (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2
  refine ⟨h4, hN n T hn h4 (hc.trans (by norm_num)), fun b c e h1 h2 h3 h5 h6 h7 h8 h9 => ?_⟩
  obtain ⟨x, x1, x2, x3, x5, x6⟩ := hF n T hn h4 hc a b e c h1 h3.symm h5 h2.symm h7.symm h6
    (fun h => h9 h.symm) h8
  exact ⟨x, x1, x2, x3, x6, x5⟩

/-- (A2) at a vertex `a`: excess and deficit on its link. -/
theorem link_bound (hN : NoSep) (hF : FourCycle) (hn : n = 13 ∨ n = 14)
    (h : ∑ v, (5 - T.deg v) ≤ 1) (hd : T.deg a ≤ 8) :
    2 * T.deg a + ∑ v ∈ T.lk a, (T.deg v - 5) + 2 ≤ n + ∑ v ∈ T.lk a, (5 - T.deg v) := by
  have hE := card_E (T := T) (a := a)
  have h1 := (good_of_low hN hF hn h a).ring_lt eulerSides (low_one h).2 (by omega)
  have h2 : ∑ v ∈ T.lk a, T.deg v + ∑ v ∈ T.lk a, (5 - T.deg v)
      = 5 * T.deg a + ∑ v ∈ T.lk a, (T.deg v - 5) := by
    rw [← card_R, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by omega
  omega

theorem deg_le_excess (T : SphereTri n) (v : Fin n) : T.deg v ≤ T.excess + 5 := by
  have := Finset.single_le_sum (f := fun v => T.deg v - 5) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)
  unfold excess; omega

theorem exists_high (h : 0 < T.excess) : ∃ a, 6 ≤ T.deg a := by
  by_contra hcon
  push Not at hcon
  have : T.excess = 0 := Finset.sum_eq_zero fun v _ => by have := hcon v; omega
  omega

theorem low_link (T : SphereTri n) (a : Fin n) :
    ∑ v ∈ T.lk a, (5 - T.deg v) ≤ ∑ v, (5 - T.deg v) :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- two distinct high vertices when the excess is two and no degree exceeds six -/
theorem two_high (h : T.excess = 2) (h6 : ∀ v, T.deg v ≤ 6) : ∃ a b, a ≠ b ∧ T.deg a = 6 ∧
    T.deg b = 6 ∧ ∀ v, v ≠ a → v ≠ b → T.deg v ≤ 5 := by
  classical
  have : (Finset.univ.filter fun v => T.deg v = 6).card = 2 := by
    rw [← h, excess, Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ => by have := h6 v; split_ifs <;> omega
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 this
  have ha : a ∈ Finset.univ.filter fun v => T.deg v = 6 := by rw [hs]; simp
  have hb : b ∈ Finset.univ.filter fun v => T.deg v = 6 := by rw [hs]; simp
  refine ⟨a, b, hab, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2, fun v h1 h2 => ?_⟩
  by_contra h3
  have hv : v ∈ Finset.univ.filter fun v => T.deg v = 6 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ v, by have := h6 v; omega⟩
  rw [hs] at hv; simp [h1, h2] at hv

/-- no high neighbor when the excess on the link vanishes -/
theorem no_high (h : ∑ v ∈ T.lk a, (T.deg v - 5) = 0) (hb : 6 ≤ T.deg b) : ¬ T.Adj a b := fun hab => by
  have := (Finset.sum_eq_zero_iff.1 h) b (mem_R.2 hab); omega

/-- the faces of `S` at two nonadjacent vertices are different -/
theorem q_add_le {S : Finset (Fin n)} {m : Fin n} (hc : c ∈ S) (hm : m ∈ S) (hne : c ≠ m)
    (h : ¬ T.Adj c m) : T.q S c + T.q S m ≤ T.facesMeet S 3 := by
  rw [← T.cnt_three _ _ hc, ← T.cnt_three _ _ hm, cnt, cnt, facesMeet,
    ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun f hf => ?_
    simp only [Finset.mem_union, Finset.mem_filter] at hf ⊢; tauto
  · rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨f1, f2, _⟩ := Finset.mem_filter.1 hf
    obtain ⟨_, f3, _⟩ := Finset.mem_filter.1 hf'
    exact h ⟨hne, f, f1, f2, f3⟩

end SphereTri
open SphereTri

/-- **Thirteen vertices.** -/
theorem appA13_of (hN : NoSep) (hF : FourCycle) : AppA13 := by
  intro T
  have hex := T.excess_add
  have key : ∑ v, (5 - T.deg v) ≤ 1 → 0 < T.excess → T.excess ≤ 2 →
      ∀ a, 6 ≤ T.deg a → T.deg a = 6 ∧ ∑ v ∈ T.lk a, (T.deg v - 5) = 0 ∧
        1 ≤ ∑ v ∈ T.lk a, (5 - T.deg v) := by
    intro h _ h2 a ha
    have h3 := T.deg_le_excess a
    have h4 := link_bound hN hF (.inl rfl) h (a := a) (by omega)
    have := T.low_link a
    omega
  have h2 : 2 ≤ T.excess := by
    by_contra hlt
    obtain ⟨a, ha⟩ := exists_high (T := T) (by omega)
    have := (key (by omega) (by omega) (by omega) a ha).2.2
    have := T.low_link a
    omega
  refine ⟨h2, fun h => ?_⟩
  have hlow : ∑ v, (5 - T.deg v) = 1 := by omega
  obtain ⟨h4, hU⟩ := low_one hlow.le
  have key := key hlow.le (by omega) h.le
  obtain ⟨a, b, hab, ha, hb, hr⟩ := two_high h fun v => by
    by_contra hv; have := (key v (by omega)).1; omega
  have low : ∀ c, T.deg c = 6 → ∃ x, T.deg x = 4 ∧ T.Adj x c := by
    intro c hc
    have h1 := (key c hc.ge).2.2
    by_contra hcon
    push Not at hcon
    have : ∑ v ∈ T.lk c, (5 - T.deg v) = 0 := Finset.sum_eq_zero fun v hv => by
      have := h4 v
      have h3 : T.deg v ≠ 4 := fun h3 => hcon v h3 (mem_R.1 hv).symm
      omega
    omega
  obtain ⟨x, x4, xa⟩ := low a ha
  obtain ⟨y, y4, yb⟩ := low b hb
  obtain rfl := hU x y x4 y4
  have hnab := no_high (key a ha.ge).2.1 hb.ge
  refine ⟨a, b, x, hab, ha, hb, hnab, x4, xa, yb, fun v h1 h2 h3 => ?_, fun hf => ?_⟩
  · have := h4 v
    have := hr v h1 h2
    have : T.deg v ≠ 4 := fun h => h3 (hU v x h x4)
    omega
  · exact hnab ⟨hab, _, hf, by simp, by simp⟩

/-- **Fourteen vertices, excess two.** The only outside vertex off the hexagon around `a` has
degree six, so it is the other high vertex. -/
theorem appA14Two_of (hN : NoSep) (hF : FourCycle) : AppA14Two := by
  intro T h
  have hex := T.excess_add
  have hlow : ∑ v, (5 - T.deg v) = 0 := by omega
  have h5 : ∀ v, 5 ≤ T.deg v := fun v => by
    have := (Finset.sum_eq_zero_iff.1 hlow) v (Finset.mem_univ v); omega
  have key : ∀ a, 6 ≤ T.deg a → T.deg a = 6 ∧ ∑ v ∈ T.lk a, (T.deg v - 5) = 0 := by
    intro a ha
    have h3 := T.deg_le_excess a
    have h4 := link_bound hN hF (.inr rfl) (by omega : ∑ v, (5 - T.deg v) ≤ 1) (a := a) (by omega)
    have := T.low_link a
    omega
  obtain ⟨a, b, hab, ha, hb, hr⟩ := two_high h fun v => by
    by_contra hv; have := (key v (by omega)).1; omega
  have hnab := no_high (key a ha.ge).2 hb.ge
  refine ⟨a, b, hab, ha, hb, fun v h1 h2 => le_antisymm (hr v h1 h2) (h5 v), hnab, ?_⟩
  have hG := good_of_low hN hF (.inr rfl) (by omega : ∑ v, (5 - T.deg v) ≤ 1) a
  have hU := (low_one (by omega : ∑ v, (5 - T.deg v) ≤ 1)).2
  have hEc := card_E (T := T) (a := a)
  have h2 : 2 ≤ (T.out a).card := by omega
  have hrc := hG.ring_card eulerSides h2
  have hR : ∑ v ∈ T.lk a, T.deg v = 30 := by
    have : ∀ v ∈ T.lk a, T.deg v = 5 := fun v hv => by
      have := (Finset.sum_eq_zero_iff.1 (key a ha.ge).2) v hv
      have := h5 v; omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_R, ha]; rfl
  have hS := hG.side eulerSides (Finset.card_pos.1 (by omega))
  obtain ⟨c, hcE, hcr⟩ : ∃ c ∈ T.out a, c ∉ T.ring a := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card hcon; omega
  have hc0 : T.k (T.star a) c = 0 := by
    by_contra h0; exact hcr (Finset.mem_filter.2 ⟨hcE, by omega⟩)
  have hkc := T.deg_split a c
  -- the inner vertex sees the whole ring
  have h6 : 6 ≤ T.deg c := by
    classical
    by_contra hlt
    have hm : ∃ m ∈ T.ring a, ¬ T.Adj c m := by
      by_contra hcon
      push Not at hcon
      have : (T.ring a).card ≤ T.k (T.out a) c := by
        rw [k_eq_card]
        exact Finset.card_le_card fun m hm =>
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hm).1, hcon m hm⟩
      omega
    obtain ⟨m, hm, hcm⟩ := hm
    have hmE := (Finset.mem_filter.1 hm).1
    have hw := hG.w_ring eulerSides h2 hm
    have hkm := T.k_eq (T.out a) m
    have hds := T.deg_split a m
    have hm2 : T.k (T.star a) m ≤ 2 := by
      by_contra h3
      obtain ⟨x, x4, _⟩ := (hG.nbrs hU hmE).2 (by omega)
      have := h5 x; omega
    have hqm : 2 ≤ T.q (T.out a) m := by have := h5 m; omega
    have hχ := hS.chi eulerSides
    unfold chi at hχ
    rw [hG.sum_E eulerSides h2] at hχ
    have hφ : T.facesMeet (T.out a) 3 = 6 := by omega
    have hqc := (q_full (T := T) (T.out a) (v := c) (by omega)).1
    have := q_add_le hcE hmE (fun e => hcr (e ▸ hm)) hcm
    have h7 := h5 c
    omega
  have hcb : c = b := by
    by_contra hne
    have := hr c (mem_E.1 hcE).1 hne; omega
  subst hcb
  rintro v ⟨hva, hvc⟩
  exact T.k_zero.1 hc0 v (mem_N.2 (.inr hva.symm)) hvc.symm

theorem appA13 : AppA13 := appA13_of noSep fourCycle
theorem appA14Two : AppA14Two := appA14Two_of noSep fourCycle

end KeplerHand
