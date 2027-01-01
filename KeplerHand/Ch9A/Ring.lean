module

public import KeplerHand.Graph.Basic
public import KeplerHand.Contracts.Graph

/-! Chapter 9, section 1: the rings of the split icosahedron, built by hand from Appendix A of
Chapter 2. `link_cycle`: the link of a vertex of degree `d` is a cycle of length `d`. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} (T : SphereTri n)

/-- the ordered face `v a b` -/
structure F (v a b : Fin n) : Prop where
  ne₁ : a ≠ v
  ne₂ : b ≠ v
  ne₃ : a ≠ b
  mem : ({v, a, b} : Finset (Fin n)) ∈ T.faces

variable {T}
theorem F.swap {v a b : Fin n} (h : T.F v a b) : T.F v b a :=
  ⟨h.2, h.1, h.3.symm, by rw [Finset.pair_comm]; exact h.4⟩
theorem F.rot {v a b : Fin n} (h : T.F v a b) : T.F a b v :=
  ⟨h.3.symm, h.1.symm, h.2, by
    have : ({a, b, v} : Finset (Fin n)) = {v, a, b} := by ext; simp; tauto
    rw [this]; exact h.4⟩
theorem F.flip {v a b : Fin n} (h : T.F v a b) : T.F a v b := h.rot.swap
theorem F.other {v a b : Fin n} (h : T.F v a b) : ∃ c, c ≠ b ∧ T.F v a c := by
  obtain ⟨c, h1, h2, h3, h4, -⟩ := T.exists_other h.1 h.2 h.3 h.4
  exact ⟨c, h3, h.1, h1, h2.symm, h4⟩
/-- an edge has only two faces -/
theorem F.uniq {v a b c d : Fin n} (h : T.F v a b) (hc : T.F v a c) (hd : T.F v a d)
    (hcb : c ≠ b) (hdb : d ≠ b) : c = d := by
  obtain ⟨e, -, -, -, -, h5⟩ := T.exists_other h.1 h.2 h.3 h.4
  have key : ∀ x, T.F v a x → x ≠ b → x = e := by
    intro x hx hxb
    have hm : x ∈ ({v, a, x} : Finset (Fin n)) := by simp
    rcases h5 _ hx.4 (by simp) (by simp) with h | h <;> rw [h] at hm <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    · rcases hm with h | h | h
      exacts [absurd h hx.2, absurd h.symm hx.3, absurd h hxb]
    · rcases hm with h | h | h
      exacts [absurd h hx.2, absurd h.symm hx.3, h]
  rw [key c hc hcb, key d hd hdb]

theorem F.set_eq {v a b c d : Fin n} (h : T.F v a b) (h' : T.F v c d)
    (e : ({v, a, b} : Finset (Fin n)) = {v, c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({v, c, d} : Finset (Fin n)) := by rw [← e]; simp
  have hb : b ∈ ({v, c, d} : Finset (Fin n)) := by rw [← e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  have h1 := h.1; have h2 := h.2; have h3 := h.3
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> first
    | exact absurd ha h1
    | exact absurd hb h2
    | exact absurd (ha.trans hb.symm) h3
    | exact .inl ⟨ha, hb⟩
    | exact .inr ⟨ha, hb⟩

theorem link_walk {v a b : Fin n} (h : T.F v a b) : ∃ s : ℕ → Fin n, s 0 = a ∧ s 1 = b ∧
    (∀ k, T.F v (s k) (s (k + 1))) ∧ ∀ k, s (k + 2) ≠ s k := by
  classical
  let St := {p : Fin n × Fin n // T.F v p.1 p.2}
  have step : ∀ p : St, ∃ q : St, q.1.1 = p.1.2 ∧ q.1.2 ≠ p.1.1 := by
    rintro ⟨⟨x, y⟩, hp⟩
    obtain ⟨c, hc, hF⟩ := hp.swap.other
    exact ⟨⟨(y, c), hF⟩, rfl, hc⟩
  choose nx h1 h2 using step
  let s : ℕ → St := fun k => nx^[k] ⟨(a, b), h⟩
  have hs : ∀ k, s (k + 1) = nx (s k) := fun k => Function.iterate_succ_apply' nx k _
  have e : ∀ k, (s (k + 1)).1.1 = (s k).1.2 := fun k => by rw [hs, h1]
  refine ⟨fun k => (s k).1.1, rfl, e 0, fun k => ?_, fun k => ?_⟩
  · show T.F v (s k).1.1 (s (k + 1)).1.1
    rw [e]; exact (s k).2
  · show (s (k + 2)).1.1 ≠ (s k).1.1
    rw [show k + 2 = (k + 1) + 1 from rfl, e, hs]; exact h2 _

/-- The link of `v` is a cycle of length `deg v`, starting at any edge of it. -/
theorem link_cycle {v a b : Fin n} (h : T.F v a b) : ∃ s : ℕ → Fin n, s 0 = a ∧ s 1 = b ∧
    (∀ k, T.F v (s k) (s (k + 1))) ∧ s (T.deg v) = s 0 ∧
    Set.InjOn s (Set.Iio (T.deg v)) ∧
    ∀ f ∈ T.faces, v ∈ f → ∃ k < T.deg v, f = {v, s k, s (k + 1)} := by
  classical
  obtain ⟨s, h0, h1, hF, hne⟩ := link_walk h
  have hex : ∃ m, ∃ j < m, s m = s j := by
    by_contra hcon
    push Not at hcon
    have : Function.Injective s := by
      intro i j hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij.symm (hcon j i h)
      · exact h
      · exact absurd hij (hcon i j h)
    exact not_injective_infinite_finite s this
  obtain ⟨j, hj, hm⟩ := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, ∀ j < i, s i ≠ s j := fun i hi j hj e =>
    Nat.find_min hex hi ⟨j, hj, e⟩
  generalize Nat.find hex = m at hj hm hmin
  have inj : ∀ i < m, ∀ j < m, s i = s j → i = j := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e.symm (hmin j hj i h)
    · exact h
    · exact absurd e (hmin i hi j h)
  have hj1 : j + 1 ≠ m := by rintro rfl; exact (hF j).3 hm.symm
  have hj2 : j + 2 ≠ m := by rintro rfl; exact hne j hm
  have hj0 : j = 0 := by
    by_contra hj0
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have a1 := (hF i).swap
    have a2 := hF (i + 1)
    have a3 := (hF k).swap
    rw [hm] at a3
    have : s k ≠ s i := fun e => by have := inj k (by omega) i (by omega) e; omega
    have := a1.uniq a2 a3 (hne i) this
    have := inj _ (by omega) _ (by omega) this
    omega
  subst hj0
  have h3 : 3 ≤ m := by omega
  -- all faces at `v`
  let G : Finset (Finset (Fin n)) := (Finset.range m).image fun k => {v, s k, s (k + 1)}
  have hG : ∀ k < m, ({v, s k, s (k + 1)} : Finset (Fin n)) ∈ G := fun k hk =>
    Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
  have hedge : ∀ k < m, ∀ y, T.F v (s k) y → ({v, s k, y} : Finset (Fin n)) ∈ G := by
    intro k hk y hy
    by_cases e : y = s (k + 1)
    · rw [e]; exact hG k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      have a3 := (hF i).swap
      rw [hm] at a3
      have : s i ≠ s (0 + 1) := fun e => by have := inj i (by omega) 1 (by omega) e; omega
      have := (hF 0).uniq hy a3 e this
      rw [this, ← hm, Finset.pair_comm]; exact hG i (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have := (hF (i + 1)).uniq hy (hF i).swap e (hne i).symm
      rw [this, Finset.pair_comm]; exact hG i (by omega)
  have hGT : ∀ f ∈ G, f ∈ T.faces := by
    intro f hf
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hf
    exact (hF k).4
  have hall : ∀ g ∈ T.faces, v ∈ g → g ∈ G := by
    refine T.faces_at_mem ?_ (hG 0 (by omega)) (hF 0).4 (by simp)
    intro f hf a ha hav _ g hg hvg hag
    obtain ⟨b, hb1, hb2, rfl⟩ := T.face_eq_of_mem hg hvg hag hav
    have hFg : T.F v a b := ⟨hav, hb1, hb2.symm, hg⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hf
    have hk := Finset.mem_range.1 hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha
    · exact absurd ha hav
    · subst ha; exact hedge k hk b hFg
    · subst ha
      by_cases e : k + 1 = m
      · rw [e, hm] at hFg ⊢; exact hedge 0 (by omega) b hFg
      · exact hedge (k + 1) (by omega) b hFg
  have hcard : T.deg v = m := by
    have e : T.faces.filter (v ∈ ·) = G := by
      ext f; rw [Finset.mem_filter]
      refine ⟨fun h => hall f h.1 h.2, fun h => ⟨hGT f h, ?_⟩⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      simp
    unfold deg
    rw [e, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rcases (hF i).set_eq (hF j) e with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact inj i hi j hj e1
    · exfalso
      by_cases c1 : i + 1 = m
      · rw [c1, hm] at e2
        have := inj 0 (by omega) j hj e2
        subst this
        have := inj i hi 1 (by omega) e1
        omega
      · have := inj (i + 1) (by omega) j hj e2
        subst this
        exact hne i e1.symm
  refine ⟨s, h0, h1, hF, by rw [hcard]; exact hm, ?_, ?_⟩
  · rw [hcard]; exact fun i hi j hj e => inj i hi j hj e
  · intro f hf hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hall f hf hv)
    exact ⟨k, by rw [hcard]; exact Finset.mem_range.1 hk, rfl⟩

end SphereTri
end KeplerHand

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n}

theorem link4 {v a b : Fin n} (hd : T.deg v = 4) (h : T.F v a b) : ∃ c d, T.F v b c ∧ T.F v c d ∧
    T.F v d a ∧ [a, b, c, d].Nodup ∧ ∀ f ∈ T.faces, v ∈ f →
      f = {v, a, b} ∨ f = {v, b, c} ∨ f = {v, c, d} ∨ f = {v, d, a} := by
  obtain ⟨s, h0, h1, hF, he, hi, ha⟩ := link_cycle h
  rw [hd] at he hi ha
  subst h0 h1
  have hn : ∀ i < 4, ∀ j < 4, i ≠ j → s i ≠ s j := fun i hi' j hj hne e => hne (hi hi' hj e)
  refine ⟨s 2, s 3, hF 1, hF 2, he ▸ hF 3, ?_, fun f hf hv => ?_⟩
  · simp [hn]
  · obtain ⟨k, hk, rfl⟩ := ha f hf hv
    interval_cases k <;> simp [he]

theorem link5 {v a b : Fin n} (hd : T.deg v = 5) (h : T.F v a b) : ∃ c d e, T.F v b c ∧ T.F v c d ∧
    T.F v d e ∧ T.F v e a ∧ [a, b, c, d, e].Nodup ∧ ∀ f ∈ T.faces, v ∈ f →
      f = {v, a, b} ∨ f = {v, b, c} ∨ f = {v, c, d} ∨ f = {v, d, e} ∨ f = {v, e, a} := by
  obtain ⟨s, h0, h1, hF, he, hi, ha⟩ := link_cycle h
  rw [hd] at he hi ha
  subst h0 h1
  have hn : ∀ i < 5, ∀ j < 5, i ≠ j → s i ≠ s j := fun i hi' j hj hne e => hne (hi hi' hj e)
  refine ⟨s 2, s 3, s 4, hF 1, hF 2, hF 3, he ▸ hF 4, ?_, fun f hf hv => ?_⟩
  · simp [hn]
  · obtain ⟨k, hk, rfl⟩ := ha f hf hv
    interval_cases k <;> simp [he]

theorem link6 {v a b : Fin n} (hd : T.deg v = 6) (h : T.F v a b) : ∃ c d e g, T.F v b c ∧
    T.F v c d ∧ T.F v d e ∧ T.F v e g ∧ T.F v g a ∧ [a, b, c, d, e, g].Nodup ∧
    ∀ f ∈ T.faces, v ∈ f → f = {v, a, b} ∨ f = {v, b, c} ∨ f = {v, c, d} ∨ f = {v, d, e} ∨
      f = {v, e, g} ∨ f = {v, g, a} := by
  obtain ⟨s, h0, h1, hF, he, hi, ha⟩ := link_cycle h
  rw [hd] at he hi ha
  subst h0 h1
  have hn : ∀ i < 6, ∀ j < 6, i ≠ j → s i ≠ s j := fun i hi' j hj hne e => hne (hi hi' hj e)
  refine ⟨s 2, s 3, s 4, s 5, hF 1, hF 2, hF 3, hF 4, he ▸ hF 5, ?_, fun f hf hv => ?_⟩
  · simp [hn]
  · obtain ⟨k, hk, rfl⟩ := ha f hf hv
    interval_cases k <;> simp [he]

theorem F.adj {v a b : Fin n} (h : T.F v a b) : T.Adj v a :=
  ⟨h.1.symm, _, h.4, by simp, by simp⟩
theorem F.adj' {v a b : Fin n} (h : T.F v a b) : T.Adj a b := h.rot.adj
end SphereTri

/-- an ordered face from another order of it -/
macro "fx " h:term : tactic => `(tactic| first
  | exact $h | exact ($h).swap | exact ($h).rot | exact ($h).rot.rot | exact ($h).flip
  | exact ($h).rot.rot.swap)
macro "nq" : tactic => `(tactic| first | assumption | exact Ne.symm (by assumption))
macro "nd " h:ident : tactic => `(tactic| simp only [List.nodup_cons, List.mem_cons,
  List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at $h:ident)

/-- the image of a face of `splitFaces` -/
def img (g : Fin 13 → Fin 13) : Finset (Finset (Fin 13)) := splitFaces.image (·.image g)

set_option maxHeartbeats 1000000 in
open SphereTri in
/-- **Chapter 9, section 1.** The graph is determined by its two vertices of degree six. -/
theorem excessTwoIso_of_appA13 (hA : AppA13) : ExcessTwoIso := by
  intro T hT
  obtain ⟨a, b, x, hab, da, db, hnadj, dx, hxa, hxb, h5, hxab⟩ := (hA T).2 hT
  have nadj' : ¬ T.Adj b a := fun ⟨h, f, hf, h1, h2⟩ => hnadj ⟨h.symm, f, hf, h2, h1⟩
  -- the link of `x`
  obtain ⟨hxa', f, hf, hxf, haf⟩ := hxa
  obtain ⟨c₁, hc1, hc2, rfl⟩ := T.face_eq_of_mem hf hxf haf hxa'.symm
  have X1 : T.F x a c₁ := ⟨hxa'.symm, hc1, hc2.symm, hf⟩
  obtain ⟨b', c₂, X2, X3, X4, nX, aX⟩ := link4 dx X1
  have hb : b' = b := by
    obtain ⟨hxb', f, hf, hxf, hbf⟩ := hxb
    have hc : c₁ ≠ b := fun e => hxab (e ▸ X1.4)
    have hc' : c₂ ≠ b := fun e => hxab (e ▸ X4.swap.4)
    rcases aX f hf hxf with rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbf <;>
      rcases hbf with h | h | h <;> first
        | exact absurd h.symm hxb' | exact absurd h.symm hab | exact absurd h.symm hc
        | exact absurd h.symm hc' | exact h.symm
  subst hb
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nX
  obtain ⟨⟨x1, x2, x3⟩, ⟨x4, x5⟩, x6⟩ := nX
  -- the link of `a`
  obtain ⟨p, e, q, c, A2, A3, A4, A5, A6, nA, aA⟩ := link6 da X1.flip
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nA
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨a6, a7, a8, a9⟩, ⟨a10, a11, a12⟩, ⟨a13, a14⟩, a15⟩ := nA
  have hc : c = c₂ := X1.uniq A6.swap.flip X4.swap (Ne.symm a9) (Ne.symm x5)
  subst hc
  have ne_b : ∀ {y z}, T.F a y z → y ≠ b' := fun h e => hnadj (e ▸ h.adj)
  have dc₁ : T.deg c₁ = 5 := h5 _ X1.3.symm x4 X1.2
  have dc₂ : T.deg c = 5 := h5 _ X4.3 (Ne.symm x6) X4.1
  have dp : T.deg p = 5 := h5 _ A3.1 (ne_b A3) (Ne.symm a2)
  have de : T.deg e = 5 := h5 _ A4.1 (ne_b A4) (Ne.symm a3)
  have dq : T.deg q = 5 := h5 _ A5.1 (ne_b A5) (Ne.symm a4)
  -- the link of `c₁`
  obtain ⟨y, r, p', C2, C3, C4, C5, nC, aC⟩ := link5 dc₁ (show T.F c₁ a x by fx X1)
  nd nC
  obtain ⟨⟨k1, k2, k3, k4⟩, ⟨k5, k6, k7⟩, ⟨k8, k9⟩, k10⟩ := nC
  obtain rfl : y = b' := (show T.F c₁ x a by fx X1).uniq C2 (by fx X2) (by nq) (by nq)
  obtain rfl : p' = p := (show T.F c₁ a x by fx X1).uniq (by fx C5) (by fx A2) (by nq) (by nq)
  -- the link of `c = c₂`
  obtain ⟨y', s, q', D2, D3, D4, D5, nD, aD⟩ := link5 dc₂ (show T.F c a x by fx X4)
  nd nD
  obtain ⟨⟨l1, l2, l3, l4⟩, ⟨l5, l6, l7⟩, ⟨l8, l9⟩, l10⟩ := nD
  obtain rfl : y' = y := (show T.F c x a by fx X4).uniq D2 (by fx X3) (by nq) (by nq)
  obtain rfl : q' = q := (show T.F c a x by fx X4).uniq (by fx D5) (by fx A5) (by nq) (by nq)
  have dr : T.deg r = 5 := h5 _ (by nq) C3.3.symm (by nq)
  have ds : T.deg s = 5 := h5 _ (by nq) D3.3.symm (by nq)
  -- the link of `p`
  obtain ⟨r', d₁, e', E2, E3, E4, E5, nE, aE⟩ := link5 dp (show T.F p' a c₁ by fx A2)
  nd nE
  obtain ⟨⟨m1, m2, m3, m4⟩, ⟨m5, m6, m7⟩, ⟨m8, m9⟩, m10⟩ := nE
  obtain rfl : r' = r := (show T.F p' c₁ a by fx A2).uniq E2 (by fx C4) (by nq) (by nq)
  obtain rfl : e' = e := (show T.F p' a c₁ by fx A2).uniq (by fx E5) (by fx A3) (by nq) (by nq)
  -- the link of `q`
  obtain ⟨s', d₂, e'', G2, G3, G4, G5, nG, aG⟩ := link5 dq (show T.F q' a c by fx A5)
  nd nG
  obtain ⟨⟨o1, o2, o3, o4⟩, ⟨o5, o6, o7⟩, ⟨o8, o9⟩, o10⟩ := nG
  obtain rfl : s' = s := (show T.F q' c a by fx A5).uniq G2 (by fx D4) (by nq) (by nq)
  obtain rfl : e'' = e' := (show T.F q' a c by fx A5).uniq (by fx G5) (by fx A4) (by nq) (by nq)
  -- neighbors of `x`
  have nbx : ∀ {y z}, T.F x y z → y = a ∨ y = c₁ ∨ y = y' ∨ y = c := by
    intro y z h
    have hy : y ∈ ({x, y, z} : Finset (Fin 13)) := by simp
    have := h.1
    rcases aX _ h.4 (by simp) with h | h | h | h <;> rw [h] at hy <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy <;>
      rcases hy with h | h | h <;> first
        | exact absurd h this | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h))
        | exact .inr (.inr (.inr h))
  -- `d₁` and `d₂` are new
  have d1x : d₁ ≠ x := by
    rintro rfl
    rcases nbx (show T.F _ p' r' by fx E3) with h | h | h | h
    · exact A3.1 h
    · exact a6 h.symm
    · exact ne_b A3 h
    · exact a12 h
  have d2x : d₂ ≠ x := by
    rintro rfl
    rcases nbx (show T.F _ q' s' by fx G3) with h | h | h | h
    · exact A5.1 h
    · exact a8 h.symm
    · exact ne_b A5 h
    · exact a15 h
  have d1b : d₁ ≠ y' := by
    rintro rfl
    obtain ⟨u, v, w, R2, R3, R4, R5, nR, -⟩ := link5 dr (show T.F r' c₁ p' by fx C4)
    nd nR
    obtain ⟨⟨r1, r2, r3, r4⟩, ⟨r5, r6, r7⟩, ⟨r8, r9⟩, r10⟩ := nR
    obtain rfl := (show T.F r' p' c₁ by fx C4).uniq R2 (show T.F r' p' d₁ by fx E3) (by nq) (by nq)
    exact r3 ((show T.F r' u p' by fx R2).uniq (show T.F r' u c₁ by fx C3) R3 (by nq) (by nq))
  have d2b : d₂ ≠ y' := by
    rintro rfl
    obtain ⟨u, v, w, R2, R3, R4, R5, nR, -⟩ := link5 ds (show T.F s' c q' by fx D4)
    nd nR
    obtain ⟨⟨r1, r2, r3, r4⟩, ⟨r5, r6, r7⟩, ⟨r8, r9⟩, r10⟩ := nR
    obtain rfl := (show T.F s' q' c by fx D4).uniq R2 (show T.F s' q' d₂ by fx G3) (by nq) (by nq)
    exact r3 ((show T.F s' u q' by fx R2).uniq (show T.F s' u c by fx D3) R3 (by nq) (by nq))
  have dd₁ : T.deg d₁ = 5 := h5 _ (by nq) d1b d1x
  have dd₂ : T.deg d₂ = 5 := h5 _ (by nq) d2b d2x
  -- the link of `e`
  obtain ⟨u, v, w, H2, H3, H4, H5, nH, aH⟩ := link5 de (show T.F e'' a p' by fx A3)
  nd nH
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h6, h7, h8⟩, ⟨h9, h10⟩, h11⟩ := nH
  obtain rfl : u = d₁ := (show T.F e'' p' a by fx A3).uniq H2 (by fx E4) (by nq) (by nq)
  obtain rfl : w = q' := (show T.F e'' a p' by fx A3).uniq (by fx H5) (by fx A4) (by nq) (by nq)
  obtain rfl : v = d₂ := (show T.F e'' w a by fx A4).uniq (by fx H4) (by fx G4) (by nq) (by nq)
  -- the link of `r`
  obtain ⟨p₂, d₃, z, R2, R3, R4, R5, nR, aR⟩ := link5 dr (show T.F r' y' c₁ by fx C3)
  nd nR
  obtain ⟨⟨r1, r2, r3, r4⟩, ⟨r5, r6, r7⟩, ⟨r8, r9⟩, r10⟩ := nR
  obtain rfl : p₂ = p' := (show T.F r' c₁ y' by fx C3).uniq R2 (by fx C4) (by nq) (by nq)
  obtain rfl : d₃ = u := (show T.F r' p₂ c₁ by fx C4).uniq R3 (by fx E3) (by nq) (by nq)
  have zx : z ≠ x := by
    rintro rfl
    have hd : d₃ = c := by
      rcases nbx (show T.F _ d₃ r' by fx R4) with h | h | h | h
      · exact absurd h.symm (by assumption)
      · exact absurd h.symm (by assumption)
      · exact absurd h d1b
      · exact h
    rcases nbx (show T.F _ r' y' by fx R5) with h | h | h | h
    · exact absurd h.symm (by assumption)
    · exact C4.1 h
    · exact R2.3.elim (absurd h C3.3.symm)
    · exact R4.1 (hd.trans h.symm)
  have za : z ≠ a := by
    rintro rfl
    exact hnadj (show T.F _ y' r' by fx R5).adj
  have dz : T.deg z = 5 := h5 _ za (by nq) zx
  -- the link of `d₁`
  obtain ⟨u₁, u₂, u₃, I2, I3, I4, I5, nI, aI⟩ := link5 dd₁ (show T.F d₃ r' p₂ by fx E3)
  nd nI
  obtain ⟨⟨i1, i2, i3, i4⟩, ⟨i5, i6, i7⟩, ⟨i8, i9⟩, i10⟩ := nI
  obtain rfl : u₁ = e'' := (show T.F d₃ p₂ r' by fx E3).uniq I2 (by fx E4) (by nq) (by nq)
  obtain rfl : u₂ = v := (show T.F d₃ u₁ p₂ by fx E4).uniq I3 (by fx H3) (by nq) (by nq)
  obtain rfl : u₃ = z := (show T.F d₃ r' p₂ by fx E3).uniq (by fx I5) (by fx R4) (by nq) (by nq)
  -- the link of `d₂`
  obtain ⟨t₁, t₂, t₃, J2, J3, J4, J5, nJ, aJ⟩ := link5 dd₂ (show T.F u₂ s' w by fx G3)
  nd nJ
  obtain ⟨⟨j1, j2, j3, j4⟩, ⟨j5, j6, j7⟩, ⟨j8, j9⟩, j10⟩ := nJ
  obtain rfl : t₁ = u₁ := (show T.F u₂ w s' by fx G3).uniq J2 (by fx G4) (by nq) (by nq)
  obtain rfl : t₂ = d₃ := (show T.F u₂ t₁ w by fx G4).uniq J3 (by fx H3) (by nq) (by nq)
  obtain rfl : t₃ = u₃ := (show T.F u₂ t₂ t₁ by fx H3).uniq J4 (by fx I4) (by nq) (by nq)
  -- the link of `s`
  obtain ⟨v₁, v₂, v₃, S2, S3, S4, S5, nS, aS⟩ := link5 ds (show T.F s' c w by fx D4)
  nd nS
  obtain ⟨⟨s1, s2, s3, s4⟩, ⟨s5, s6, s7⟩, ⟨s8, s9⟩, s10⟩ := nS
  obtain rfl : v₁ = u₂ := (show T.F s' w c by fx D4).uniq S2 (by fx G3) (by nq) (by nq)
  obtain rfl : v₂ = t₃ := (show T.F s' v₁ w by fx G3).uniq S3 (by fx J5) (by nq) (by nq)
  obtain rfl : v₃ = y' := (show T.F s' c w by fx D4).uniq (by fx S5) (by fx D3) (by nq) (by nq)
  -- the link of `z`
  obtain ⟨w₁, w₂, w₃, Z2, Z3, Z4, Z5, nZ, aZ⟩ := link5 dz (show T.F v₂ r' t₂ by fx R4)
  nd nZ
  obtain ⟨⟨z1, z2, z3, z4⟩, ⟨z5, z6, z7⟩, ⟨z8, z9⟩, z10⟩ := nZ
  obtain rfl : w₁ = v₁ := (show T.F v₂ t₂ r' by fx R4).uniq Z2 (by fx I4) (by nq) (by nq)
  obtain rfl : w₂ = s' := (show T.F v₂ w₁ t₂ by fx I4).uniq Z3 (by fx S3) (by nq) (by nq)
  obtain rfl : w₃ = v₃ := (show T.F v₂ w₂ w₁ by fx S3).uniq Z4 (by fx S4) (by nq) (by nq)
  -- the link of `b`
  obtain ⟨b₂, b₃, b₄, b₅, B2, B3, B4, B5, B6, nB, aB⟩ := link6 db (show T.F w₃ x c₁ by fx X2)
  nd nB
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, ⟨f6, f7, f8, f9⟩, ⟨f10, f11, f12⟩, ⟨f13, f14⟩, f15⟩ := nB
  obtain rfl : b₂ = r' := (show T.F w₃ c₁ x by fx X2).uniq B2 (by fx C3) (by nq) (by nq)
  obtain rfl : b₃ = v₂ := (show T.F w₃ b₂ c₁ by fx C3).uniq B3 (by fx R5) (by nq) (by nq)
  obtain rfl : b₄ = w₂ := (show T.F w₃ b₃ b₂ by fx R5).uniq B4 (by fx S4) (by nq) (by nq)
  obtain rfl : b₅ = c := (show T.F w₃ b₄ b₃ by fx S4).uniq B5 (by fx D3) (by nq) (by nq)
  let g : Fin 13 → Fin 13 := ![a, w₃, x, c₁, b₅, p₂, w, b₂, b₄, t₂, w₁, t₁, b₃]
  have e3 : ∀ i j k, ({i, j, k} : Finset (Fin 13)).image g = {g i, g j, g k} := fun i j k => by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have mk : ∀ i j k, ({i, j, k} : Finset (Fin 13)) ∈ splitFaces →
      ({g i, g j, g k} : Finset (Fin 13)) ∈ img g := fun i j k h =>
    Finset.mem_image.2 ⟨_, h, e3 i j k⟩
  have hsub : img g ⊆ T.faces := by
    intro f hf
    obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hf
    have mk' : ∀ i j k, T.F (g i) (g j) (g k) → ({i, j, k} : Finset (Fin 13)).image g ∈ T.faces :=
      fun i j k h => by rw [e3]; exact h.4
    simp only [splitFaces, Finset.mem_insert, Finset.mem_singleton] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mk' 0 2 3 (show T.F a x c₁ by fx X1)
    · exact mk' 0 3 5 (show T.F a c₁ p₂ by fx A2)
    · exact mk' 0 5 11 (show T.F a p₂ t₁ by fx A3)
    · exact mk' 0 6 11 (show T.F a w t₁ by fx A4)
    · exact mk' 0 4 6 (show T.F a b₅ w by fx A5)
    · exact mk' 0 2 4 (show T.F a x b₅ by fx A6)
    · exact mk' 1 2 3 (show T.F w₃ x c₁ by fx X2)
    · exact mk' 1 2 4 (show T.F w₃ x b₅ by fx X3)
    · exact mk' 3 5 7 (show T.F c₁ p₂ b₂ by fx C4)
    · exact mk' 5 9 11 (show T.F p₂ t₂ t₁ by fx E4)
    · exact mk' 6 10 11 (show T.F w w₁ t₁ by fx G4)
    · exact mk' 4 6 8 (show T.F b₅ w b₄ by fx D4)
    · exact mk' 1 3 7 (show T.F w₃ c₁ b₂ by fx C3)
    · exact mk' 5 7 9 (show T.F p₂ b₂ t₂ by fx E3)
    · exact mk' 9 10 11 (show T.F t₂ w₁ t₁ by fx H3)
    · exact mk' 6 8 10 (show T.F w b₄ w₁ by fx G3)
    · exact mk' 1 4 8 (show T.F w₃ b₅ b₄ by fx D3)
    · exact mk' 1 7 12 (show T.F w₃ b₂ b₃ by fx R5)
    · exact mk' 7 9 12 (show T.F b₂ t₂ b₃ by fx R4)
    · exact mk' 9 10 12 (show T.F t₂ w₁ b₃ by fx I4)
    · exact mk' 8 10 12 (show T.F b₄ w₁ b₃ by fx J5)
    · exact mk' 1 8 12 (show T.F w₃ b₄ b₃ by fx S4)
  have hat : ∀ l, ∀ f ∈ T.faces, g l ∈ f → f ∈ img g := fun l => match l with
    | 0 => fun f hf h => by
      rcases aA f hf h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mk 0 2 3 (by decide)
      · exact mk 0 3 5 (by decide)
      · exact mk 0 5 11 (by decide)
      · exact mk 0 11 6 (by decide)
      · exact mk 0 6 4 (by decide)
      · exact mk 0 4 2 (by decide)
    | 1 => fun f hf h => by
      rcases aB f hf h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mk 1 2 3 (by decide)
      · exact mk 1 3 7 (by decide)
      · exact mk 1 7 12 (by decide)
      · exact mk 1 12 8 (by decide)
      · exact mk 1 8 4 (by decide)
      · exact mk 1 4 2 (by decide)
    | 2 => fun f hf h => by
      rcases aX f hf h with rfl | rfl | rfl | rfl
      · exact mk 2 0 3 (by decide)
      · exact mk 2 3 1 (by decide)
      · exact mk 2 1 4 (by decide)
      · exact mk 2 4 0 (by decide)
    | 3 => fun f hf h => by
      rcases aC f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 3 0 2 (by decide)
      · exact mk 3 2 1 (by decide)
      · exact mk 3 1 7 (by decide)
      · exact mk 3 7 5 (by decide)
      · exact mk 3 5 0 (by decide)
    | 4 => fun f hf h => by
      rcases aD f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 4 0 2 (by decide)
      · exact mk 4 2 1 (by decide)
      · exact mk 4 1 8 (by decide)
      · exact mk 4 8 6 (by decide)
      · exact mk 4 6 0 (by decide)
    | 5 => fun f hf h => by
      rcases aE f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 5 0 3 (by decide)
      · exact mk 5 3 7 (by decide)
      · exact mk 5 7 9 (by decide)
      · exact mk 5 9 11 (by decide)
      · exact mk 5 11 0 (by decide)
    | 6 => fun f hf h => by
      rcases aG f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 6 0 4 (by decide)
      · exact mk 6 4 8 (by decide)
      · exact mk 6 8 10 (by decide)
      · exact mk 6 10 11 (by decide)
      · exact mk 6 11 0 (by decide)
    | 7 => fun f hf h => by
      rcases aR f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 7 1 3 (by decide)
      · exact mk 7 3 5 (by decide)
      · exact mk 7 5 9 (by decide)
      · exact mk 7 9 12 (by decide)
      · exact mk 7 12 1 (by decide)
    | 8 => fun f hf h => by
      rcases aS f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 8 4 6 (by decide)
      · exact mk 8 6 10 (by decide)
      · exact mk 8 10 12 (by decide)
      · exact mk 8 12 1 (by decide)
      · exact mk 8 1 4 (by decide)
    | 9 => fun f hf h => by
      rcases aI f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 9 7 5 (by decide)
      · exact mk 9 5 11 (by decide)
      · exact mk 9 11 10 (by decide)
      · exact mk 9 10 12 (by decide)
      · exact mk 9 12 7 (by decide)
    | 10 => fun f hf h => by
      rcases aJ f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 10 8 6 (by decide)
      · exact mk 10 6 11 (by decide)
      · exact mk 10 11 9 (by decide)
      · exact mk 10 9 12 (by decide)
      · exact mk 10 12 8 (by decide)
    | 11 => fun f hf h => by
      rcases aH f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 11 0 5 (by decide)
      · exact mk 11 5 9 (by decide)
      · exact mk 11 9 10 (by decide)
      · exact mk 11 10 6 (by decide)
      · exact mk 11 6 0 (by decide)
    | 12 => fun f hf h => by
      rcases aZ f hf h with rfl | rfl | rfl | rfl | rfl
      · exact mk 12 7 9 (by decide)
      · exact mk 12 9 10 (by decide)
      · exact mk 12 10 8 (by decide)
      · exact mk 12 8 1 (by decide)
      · exact mk 12 1 7 (by decide)
  have hG : img g = T.faces := by
    refine T.eq_faces_of_closed hsub ⟨_, mk 0 2 3 (by decide)⟩ ?_
    intro f hf a' ha b _ _ k hk hak _
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
    exact hat l k hk hak
  have hsurj : Function.Surjective g := by
    intro v
    obtain ⟨y, z, -, -, -, h⟩ := T.exists_face v
    rw [← hG] at h
    obtain ⟨f, -, h⟩ := Finset.mem_image.1 h
    have hv : v ∈ f.image g := by rw [h]; simp
    obtain ⟨l, -, h⟩ := Finset.mem_image.1 hv
    exact ⟨l, h⟩
  exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, hG.symm⟩
end KeplerHand
