module

public import KeplerHand.Cons.ShellCorners
public import KeplerHand.Ch4B.Ring

/-! Theorem 24.1, "Seven long edges: the regions". With `k = 7` and `N₂ + 2N₃ ≤ 1` the regions are seven
quadrilaterals and six triangles, or a pentagon, five quadrilaterals and seven triangles, with the
printed angles. The count (`CountQuads`, `CountPent`) excludes both. -/

@[expose] public section

open Finset
open scoped RealInnerProductSpace Classical
namespace KeplerHand
namespace Shell
open SphereTri
variable {v : Fin 12 → V3} {T : SphereTri 12}

theorem longSides_eq {f : Finset (Fin 12)} (hf : f ∈ T.faces) :
    longSides v f = (longEdges v T).filter (· ⊆ f) := by
  ext e
  rw [mem_filter, mem_longEdges]
  constructor
  · exact fun h => ⟨⟨f, hf, h⟩, (long_sub h).1⟩
  · rintro ⟨⟨f', -, h⟩, hs⟩; exact long_of_sub h hs

/-- "fourteen triangles have one long side": the long sides of all faces, counted -/
theorem sum_longSides (h7 : (longEdges v T).card = 7) : ∑ f ∈ T.faces, (longSides v f).card = 14 := by
  rw [sum_congr rfl fun f hf => by rw [longSides_eq hf, card_filter], sum_comm,
    sum_congr rfl (g := fun _ => 2) (fun e he => by rw [← card_filter]; exact two_faces he), sum_const, h7]
  rfl

theorem longSides_le (f : Finset (Fin 12)) (hf : f ∈ T.faces) : (longSides v f).card ≤ 3 := by
  have := card_filter_le (f.powersetCard 2) fun e => ∃ a b, e = {a, b} ∧ a ≠ b ∧ ¬ Contact v a b
  rw [card_powersetCard, T.card_face f hf] at this
  exact this

theorem counts (h7 : (longEdges v T).card = 7) (h : N v T 2 + 2 * N v T 3 ≤ 1) :
    N v T 3 = 0 ∧ N v T 0 = 6 + N v T 2 := by
  have h20 : T.faces.card = 20 := by have := T.card_faces; omega
  have a1 : ∑ j ∈ range 4, N v T j = 20 := by
    rw [← h20]
    exact (card_eq_sum_card_fiberwise fun f hf => by
      have := longSides_le (v := v) f hf; simp only [coe_range, Set.mem_Iio]; omega).symm
  have a2 : ∑ j ∈ range 4, N v T j * j = 14 := by
    rw [← sum_longSides h7, ← sum_fiberwise_of_maps_to (s := T.faces) (t := range 4)
      (g := fun f => (longSides v f).card) fun f hf => mem_range.2 (by have := longSides_le (v := v) f hf; omega)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl (g := fun _ => j) (fun f hf => (mem_filter.1 hf).2), sum_const, smul_eq_mul]; rfl
  simp only [sum_range_succ, sum_range_zero] at a1 a2
  omega

theorem sum_tri : ∑ x, tri v T x = 3 * N v T 0 := by
  unfold tri N
  simp_rw [card_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  by_cases h : longSides v f = ∅
  · simp only [h, and_true, card_empty, ite_true, mul_one]
    rw [← card_filter, filter_mem_eq_inter, univ_inter, T.card_face f hf]
  · have : ¬ (longSides v f).card = 0 := fun h' => h (card_eq_zero.1 h')
    simp [h]

theorem one_of_le {f e : Finset (Fin 12)} (h : (longSides v f).card ≤ 1) (he : e ∈ longSides v f) :
    longSides v f = {e} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.2 he) (by simpa using h)).symm

/-- the other corners of a face whose only long side is `ab` -/
theorem off_contact {f : Finset (Fin 12)} {a b d : Fin 12} (h : longSides v f = {{a, b}}) (ha : a ∈ f)
    (hd : d ∈ f) (hda : d ≠ a) (hdb : d ≠ b) : Contact v a d := by
  by_contra hc
  have := (pair_long (v := v) hda.symm ha hd).2 hc
  rw [h, mem_singleton] at this
  have : d ∈ ({a, b} : Finset (Fin 12)) := this ▸ by simp
  simp only [mem_insert, mem_singleton] at this
  tauto

theorem long_dot (hv : IsShell v) {a b : Fin 12} (hab : a ≠ b) (h : ¬ Contact v a b) :
    ⟪v a, v b⟫ ≤ 0.207 := (hv.gap a b hab).resolve_left fun h' => h ⟨hab, h'⟩

/-- the area of half a quadrilateral is at least `σ + p` -/
theorem area_good (hD : Diag) (hN : AreaNNS) (hv : IsShell v) (hT : IsShellTri v T)
    {s : Finset (Fin 12) → ℝ} (hs : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → {a, b, c} ∈ T.faces →
      s {a, b, c} = F ⟪v a, v b⟫ ⟪v b, v c⟫ ⟪v c, v a⟫)
    {f : Finset (Fin 12)} (hf : f ∈ T.faces) (h : GF v T f) : 0.1025 ≤ s f := by
  obtain ⟨e, he, hfe⟩ := h
  obtain ⟨a, b, c, rfl, rfl, hab, hac, hbc⟩ := face_one hf hfe
  have ht : T.Tri a b c := hf
  obtain ⟨d, hdc, hd, -⟩ := ht.other
  have hl := he.2 _ hd (by simp [insert_subset_iff])
  have h0 := hD v T hv hT a b c d hab hdc.symm hf hd hac hbc
    (off_contact hl (by simp) (by simp) hd.ne.2.2.symm hd.ne.2.1.symm)
    (off_contact (by rw [pair_comm]; exact hl) (by simp) (by simp) hd.ne.2.1.symm hd.ne.2.2.symm)
  rw [hs a b c hab hbc.1 hac.1 hf, hbc.2, hac.symm.2]
  exact hN _ h0 (long_dot hv hab (pair_longEdge.1 he.1).2)

/-- `N₂ = 0` -/
theorem no_two (hD : Diag) (hr : QuadRange) (hadj : QuadAdj) (hC : CountQuads) (hv : IsShell v)
    (hT : IsShellTri v T) (h7 : (longEdges v T).card = 7) (h2 : N v T 2 = 0) (h3 : N v T 3 = 0)
    (h0 : N v T 0 = 6) : False := by
  have le1 : ∀ f ∈ T.faces, (longSides v f).card ≤ 1 := fun f hf => by
    have a2 := filter_eq_empty_iff.1 (card_eq_zero.1 h2) hf
    have a3 := filter_eq_empty_iff.1 (card_eq_zero.1 h3) hf
    have := longSides_le (v := v) f hf
    omega
  have good : ∀ e ∈ longEdges v T, Good v T e := fun e he => ⟨he, fun f hf hs => by
    obtain ⟨f', -, h⟩ := mem_longEdges.1 he
    exact one_of_le (le1 f hf) (long_of_sub h hs)⟩
  have hb : ∀ x, badF v T x = 0 := fun x => by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun f hf hx => hx.2.2 ?_)
    obtain ⟨e, he⟩ := ne_empty_iff_nonempty.1 hx.2.1
    exact ⟨e, good e (mem_longEdges.2 ⟨f, hf, he⟩), one_of_le (le1 f hf) he⟩
  have hb' : ∀ x, badE v T x = 0 := fun x =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun e he hx => hx.1 (good e he))
  exact hC _ _ _ _ (regions hD hr hadj hv hT h7 (P := ∅) (fun x => by simp [hb, hb']) fun x _ => hb x)
    (by rw [sum_tri, h0])

set_option maxHeartbeats 1600000 in
/-- `N₂ = 1`: "the triangle with two long sides joins the triangles across them to form a pentagon" -/
theorem no_pent (hK : Consts) (hD : Diag) (hA : AreaSum) (hr : QuadRange) (hadj : QuadAdj) (hN : AreaNNS)
    (hPD : PentDots) (hPA : PentAngles) (hC : CountPent) (hv : IsShell v)
    (hT : IsShellTri v T) (h7 : (longEdges v T).card = 7) (h2 : N v T 2 = 1) (h3 : N v T 3 = 0)
    (h0 : N v T 0 = 7) : False := by
  obtain ⟨f₀, hf₀⟩ := card_eq_one.1 h2
  have m0 : f₀ ∈ T.faces ∧ (longSides v f₀).card = 2 := mem_filter.1 (hf₀ ▸ mem_singleton_self f₀)
  have le1 : ∀ f ∈ T.faces, f ≠ f₀ → (longSides v f).card ≤ 1 := fun f hf hne => by
    have a2 : (longSides v f).card ≠ 2 := fun h => hne (by
      have : f ∈ T.faces.filter fun f => (longSides v f).card = 2 := mem_filter.2 ⟨hf, h⟩
      rwa [hf₀, mem_singleton] at this)
    have a3 := filter_eq_empty_iff.1 (card_eq_zero.1 h3) hf
    have := longSides_le (v := v) f hf
    omega
  -- the triangle `o b c` with long sides `ob`, `oc`
  obtain ⟨o, b, c, hfo, Kbc⟩ : ∃ o b c, f₀ = {o, b, c} ∧ Contact v b c := by
    obtain ⟨x, y, z, hxy, hxz, hyz, e⟩ := card_eq_three.1 (T.card_face _ m0.1)
    by_contra hcon
    push Not at hcon
    have l1 := (pair_long (v := v) (f := f₀) hyz (by simp [e]) (by simp [e])).2 (hcon x y z e)
    have l2 := (pair_long (v := v) (f := f₀) hxz (by simp [e]) (by simp [e])).2
      (hcon y x z (by rw [e, insert_comm]))
    have l3 := (pair_long (v := v) (f := f₀) hxy (by simp [e]) (by simp [e])).2
      (hcon z x y (by rw [e]; ext; simp; tauto))
    have n1 : ({y, z} : Finset (Fin 12)) ≠ {x, z} := fun h => by
      have : y ∈ ({x, z} : Finset (Fin 12)) := h ▸ by simp
      simp [hxy.symm, hyz] at this
    have n2 : ({y, z} : Finset (Fin 12)) ≠ {x, y} := fun h => by
      have : z ∈ ({x, y} : Finset (Fin 12)) := h ▸ by simp
      simp [hxz.symm, hyz.symm] at this
    have n3 : ({x, z} : Finset (Fin 12)) ≠ {x, y} := fun h => by
      have : z ∈ ({x, y} : Finset (Fin 12)) := h ▸ by simp
      simp [hxz.symm, hyz.symm] at this
    have := card_le_card (show ({{y, z}, {x, z}, {x, y}} : Finset (Finset (Fin 12))) ⊆ longSides v f₀ by
      simp [insert_subset_iff, l1, l2, l3])
    rw [card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩] at this
    omega
  subst hfo
  have t0 : T.Tri o b c := m0.1
  obtain ⟨hob, hbc, hoc⟩ := t0.ne
  have ne12 : ({o, b} : Finset (Fin 12)) ≠ {o, c} := fun h => by
    have : b ∈ ({o, c} : Finset (Fin 12)) := h ▸ by simp
    simp [hob.symm, hbc] at this
  have L0 : longSides v {o, b, c} = {{o, b}, {o, c}} := by
    refine eq_of_subset_of_card_le (fun e he => ?_) (by rw [m0.2, card_pair ne12])
    obtain ⟨p, r, rfl, hpr, hp, hq, hn⟩ := mem_longSides.1 he
    simp only [mem_insert, mem_singleton] at hp hq ⊢
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    exacts [absurd rfl hpr, .inl rfl, .inr rfl, .inl (pair_comm _ _), absurd rfl hpr, absurd Kbc hn,
      .inr (pair_comm _ _), absurd Kbc.symm hn, absurd rfl hpr]
  have lob : ({o, b} : Finset (Fin 12)) ∈ longEdges v T := mem_longEdges.2 ⟨_, m0.1, L0 ▸ by simp⟩
  have loc : ({o, c} : Finset (Fin 12)) ∈ longEdges v T := mem_longEdges.2 ⟨_, m0.1, L0 ▸ by simp⟩
  have nob := (pair_longEdge.1 lob).2
  have noc := (pair_longEdge.1 loc).2
  -- the triangles across
  obtain ⟨a, hac, t1, u1⟩ := t0.other
  have t0' : T.Tri o c b := by perm t0
  obtain ⟨d, hdb, t2, u2⟩ := t0'.other
  obtain ⟨-, hba, hoa⟩ := t1.ne
  obtain ⟨-, hcd, hod⟩ := t2.ne
  have f10 : ({o, b, a} : Finset (Fin 12)) ≠ {o, b, c} := fun h => by
    have : a ∈ ({o, b, c} : Finset (Fin 12)) := h ▸ by simp
    simp [hoa.symm, hba.symm, hac] at this
  have f20 : ({o, c, d} : Finset (Fin 12)) ≠ {o, b, c} := fun h => by
    have : d ∈ ({o, b, c} : Finset (Fin 12)) := h ▸ by simp
    simp [hod.symm, hcd.symm, hdb] at this
  have f12 : ({o, b, a} : Finset (Fin 12)) ≠ {o, c, d} := fun h => by
    have : c ∈ ({o, b, a} : Finset (Fin 12)) := h ▸ by simp
    simp [hoc.symm, hbc.symm, hac.symm] at this
  have L1 : longSides v {o, b, a} = {{o, b}} :=
    one_of_le (le1 _ t1 f10) ((pair_long hob (by simp) (by simp)).2 nob)
  have L2 : longSides v {o, c, d} = {{o, c}} :=
    one_of_le (le1 _ t2 f20) ((pair_long hoc (by simp) (by simp)).2 noc)
  have Koa : Contact v o a := off_contact L1 (by simp) (by simp) hoa.symm hba.symm
  have Kba : Contact v b a :=
    off_contact (by rw [pair_comm]; exact L1) (by simp) (by simp) hba.symm hoa.symm
  have Kod : Contact v o d := off_contact L2 (by simp) (by simp) hod.symm hcd.symm
  have Kcd : Contact v c d :=
    off_contact (by rw [pair_comm]; exact L2) (by simp) (by simp) hcd.symm hod.symm
  -- which edges and faces are not in quadrilaterals
  have bad_e : ∀ e ∈ longEdges v T, ¬ Good v T e ↔ e = {o, b} ∨ e = {o, c} := by
    intro e he
    constructor
    · intro h
      by_contra hcon
      refine h ⟨he, fun f hf hs => ?_⟩
      obtain ⟨f', -, h'⟩ := mem_longEdges.1 he
      have hl := long_of_sub h' hs
      by_cases e0 : f = {o, b, c}
      · subst e0; rw [L0] at hl; simp only [mem_insert, mem_singleton] at hl; exact absurd hl hcon
      · exact one_of_le (le1 f hf e0) hl
    · rintro (rfl | rfl) h
      · have := h.2 _ m0.1 (by simp [insert_subset_iff])
        have h' := m0.2; rw [this, card_singleton] at h'; omega
      · have := h.2 _ m0.1 (by simp [insert_subset_iff])
        have h' := m0.2; rw [this, card_singleton] at h'; omega
  have bad_f : ∀ f ∈ T.faces, Bad v T f ↔ f = {o, b, c} ∨ f = {o, b, a} ∨ f = {o, c, d} := by
    have pre : ∀ f ∈ T.faces, ∀ p r z z' : Fin 12, T.Tri p r z → (∀ e, T.Tri p r e → e = z ∨ e = z') →
        p ≠ r → ({p, r} : Finset (Fin 12)) ⊆ f → f = {p, r, z} ∨ f = {p, r, z'} := by
      intro f hf p r z z' _ hu hpr hs
      obtain ⟨y, hy⟩ : (f \ {p, r}).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hs, T.card_face f hf, card_pair hpr]; norm_num
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hy
      have e1 : ({p, r, y} : Finset (Fin 12)) = f := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          exacts [hs (by simp), hs (by simp), hy.1]
        · rw [T.card_face f hf, card_eq_three.2 ⟨p, r, y, hpr, Ne.symm hy.2.1, Ne.symm hy.2.2, rfl⟩]
      rcases hu y (show T.Tri p r y by unfold SphereTri.Tri; rwa [e1]) with rfl | rfl
      exacts [.inl e1.symm, .inr e1.symm]
    intro f hf
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨e, he⟩ := ne_empty_iff_nonempty.1 h1
      have hl := one_of_le (le1 f hf hcon.1) he
      have hs := (long_sub he).1
      by_cases hg : Good v T e
      · exact h2 ⟨e, hg, hl⟩
      · rcases (bad_e e (mem_longEdges.2 ⟨f, hf, he⟩)).1 hg with rfl | rfl
        · rcases pre f hf o b c a t0 u1 hob hs with h | h
          exacts [hcon.1 h, hcon.2.1 h]
        · rcases pre f hf o c b d t0' u2 hoc hs with h | h
          · exact hcon.1 (by rw [h, pair_comm])
          · exact hcon.2.2 h
    · have key : ∀ f e, longSides v f = {e} → (e = {o, b} ∨ e = {o, c}) → Bad v T f := by
        intro f e h1 h2
        refine ⟨by rw [h1]; exact (singleton_nonempty e).ne_empty, ?_⟩
        rintro ⟨e', hg, h3⟩
        rw [h1, singleton_inj] at h3
        subst h3
        exact (bad_e e hg.1).2 h2 hg
      rintro (rfl | rfl | rfl)
      · refine ⟨by rw [L0]; exact (insert_nonempty _ _).ne_empty, ?_⟩
        rintro ⟨e', hg, h3⟩
        have h' := m0.2; rw [h3, card_singleton] at h'; omega
      · exact key _ _ L1 (.inl rfl)
      · exact key _ _ L2 (.inr rfl)
  have setF : ∀ x, (T.faces.filter fun f => x ∈ f ∧ Bad v T f) =
      ({{o, b, c}, {o, b, a}, {o, c, d}} : Finset (Finset (Fin 12))).filter (x ∈ ·) := by
    intro x; ext f
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨(bad_f f h1).1 h3, h2⟩
    · rintro ⟨h1, h2⟩
      have hf : f ∈ T.faces := by rcases h1 with rfl | rfl | rfl; exacts [t0, t1, t2]
      exact ⟨hf, h2, (bad_f f hf).2 h1⟩
  have sumF : ∀ (φ : Finset (Fin 12) → ℝ) (x : Fin 12), ∑ f ∈ T.faces.filter (fun f => x ∈ f ∧ Bad v T f), φ f =
      (if x ∈ ({o, b, c} : Finset (Fin 12)) then φ {o, b, c} else 0) +
      ((if x ∈ ({o, b, a} : Finset (Fin 12)) then φ {o, b, a} else 0) +
      (if x ∈ ({o, c, d} : Finset (Fin 12)) then φ {o, c, d} else 0)) := by
    intro φ x
    rw [setF, sum_filter, sum_insert (by simp [f10.symm, f20.symm]), sum_pair f12]
  have cF : ∀ x, badF v T x =
      (if x ∈ ({o, b, c} : Finset (Fin 12)) then 1 else 0) +
      ((if x ∈ ({o, b, a} : Finset (Fin 12)) then 1 else 0) +
      (if x ∈ ({o, c, d} : Finset (Fin 12)) then 1 else 0)) := by
    intro x
    unfold badF
    rw [setF, card_filter, sum_insert (by simp [f10.symm, f20.symm]), sum_pair f12]
  have cE : ∀ x, badE v T x = (if x ∈ ({o, b} : Finset (Fin 12)) then 1 else 0) +
      (if x ∈ ({o, c} : Finset (Fin 12)) then 1 else 0) := by
    intro x
    unfold badE
    rw [show ((longEdges v T).filter fun e => ¬ Good v T e ∧ x ∈ e) =
      ({{o, b}, {o, c}} : Finset (Finset (Fin 12))).filter (x ∈ ·) by
        ext e
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨(bad_e e h1).1 h2, h3⟩
        · rintro ⟨h1, h2⟩
          have he : e ∈ longEdges v T := by rcases h1 with rfl | rfl; exacts [lob, loc]
          exact ⟨he, (bad_e e he).2 h1, h2⟩, card_filter, sum_pair ne12]
  -- (eq:shellpent)
  set x := ⟪v o, v b⟫ with hx
  set y := ⟪v o, v c⟫ with hy
  have hx' : ⟪v b, v o⟫ = x := real_inner_comm _ _
  have hy' : ⟪v c, v o⟫ = y := real_inner_comm _ _
  have pent : F x (1 / 2) (1 / 2) + F x y (1 / 2) + F y (1 / 2) (1 / 2) < 0.516 := by
    obtain ⟨s, hs, hsum⟩ := hA v T hv hT
    have s0 : s {o, b, c} = F x y (1 / 2) := by
      rw [hs o b c hob hbc hoc t0, Kbc.2, hy', ← F_cyc, F_swap12]
    have s1 : s {o, b, a} = F x (1 / 2) (1 / 2) := by
      rw [hs o b a hob hba hoa t1, Kba.2, Koa.symm.2]
    have s2 : s {o, c, d} = F y (1 / 2) (1 / 2) := by
      rw [hs o c d hoc hcd hod t2, Kcd.2, Kod.symm.2]
    have parts : ∑ f ∈ T.faces, s f = ∑ f ∈ T.faces.filter (fun f => longSides v f = ∅), s f +
        ∑ f ∈ T.faces.filter (fun f => GF v T f), s f + ∑ f ∈ T.faces.filter (fun f => Bad v T f), s f := by
      rw [← sum_filter_add_sum_filter_not T.faces (fun f => longSides v f = ∅),
        ← sum_filter_add_sum_filter_not (T.faces.filter fun f => ¬ longSides v f = ∅) (fun f => GF v T f),
        ← add_assoc]
      simp only [filter_filter]
      have hG : ∀ f, GF v T f → longSides v f ≠ ∅ := by
        rintro f ⟨e, -, h⟩; rw [h]; exact (singleton_nonempty e).ne_empty
      congr 1
      · congr 1
        exact sum_congr (filter_congr fun f _ => by have := hG f; tauto) fun _ _ => rfl
      · exact sum_congr (filter_congr fun f _ => by unfold Bad; tauto) fun _ _ => rfl
    have cparts : T.faces.card = N v T 0 + (T.faces.filter fun f => GF v T f).card +
        (T.faces.filter fun f => Bad v T f).card := by
      rw [← card_filter_add_card_filter_not (s := T.faces) (fun f => longSides v f = ∅),
        ← card_filter_add_card_filter_not (s := T.faces.filter fun f => ¬ longSides v f = ∅) (fun f => GF v T f),
        ← add_assoc]
      simp only [filter_filter]
      have hG : ∀ f, GF v T f → longSides v f ≠ ∅ := by
        rintro f ⟨e, -, h⟩; rw [h]; exact (singleton_nonempty e).ne_empty
      congr 1
      · congr 1
        · unfold N; congr 1; exact filter_congr fun f _ => card_eq_zero.symm
        · congr 1; exact filter_congr fun f _ => by have := hG f; tauto
      · congr 1; exact filter_congr fun f _ => by unfold Bad; tauto
    have sB : (T.faces.filter fun f => Bad v T f) = {{o, b, c}, {o, b, a}, {o, c, d}} := by
      ext f
      simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun h => (bad_f f h.1).1 h.2, fun h => by
        have hf : f ∈ T.faces := by rcases h with rfl | rfl | rfl; exacts [t0, t1, t2]
        exact ⟨hf, (bad_f f hf).2 h⟩⟩
    have c3 : (T.faces.filter fun f => Bad v T f).card = 3 := by
      rw [sB]; exact card_eq_three.2 ⟨_, _, _, f10.symm, f20.symm, f12, rfl⟩
    have c20 : T.faces.card = 20 := by have := T.card_faces; omega
    have c10 : (T.faces.filter fun f => GF v T f).card = 10 := by omega
    have z0 : ∑ f ∈ T.faces.filter (fun f => longSides v f = ∅), s f = 0 := by
      refine sum_eq_zero fun f hf => ?_
      obtain ⟨hf, he⟩ := mem_filter.1 hf
      obtain ⟨p, r, z, h1, h2, h3, rfl⟩ := card_eq_three.1 (T.card_face _ hf)
      rw [hs p r z h1 h3 h2 hf, (contacts_of_empty he h1 (by simp) (by simp)).2,
        (contacts_of_empty he h3 (by simp) (by simp)).2, (contacts_of_empty he h2.symm (by simp) (by simp)).2, F_contact]
    have g10 : (10 : ℝ) * 0.1025 ≤ ∑ f ∈ T.faces.filter (fun f => GF v T f), s f := by
      have := card_nsmul_le_sum (T.faces.filter fun f => GF v T f) s 0.1025 fun f hf =>
        area_good hD hN hv hT hs (mem_filter.1 hf).1 (mem_filter.1 hf).2
      rwa [c10, nsmul_eq_mul] at this
    rw [parts, z0, sB, sum_insert (by simp [f10.symm, f20.symm]), sum_pair f12, s0, s1, s2] at hsum
    have := hK.2.2.2.2.2.2.2
    linarith
  -- `x, y > .12`
  have xm := long_dot hv hob nob
  have ym := long_dot hv hoc noc
  have x3 : -(1 / 3) < x := hT.third_gt o b a t1 Koa.symm.2 Kba.2
  have y3 : -(1 / 3) < y := hT.third_gt o c d t2 Kod.symm.2 Kcd.2
  have gr := hT.gram_pos o b c t0
  rw [Kbc.2, hy', ← hx] at gr
  have gr1 : 0 < gramD x y (1 / 2) := by unfold gramD at gr ⊢; linarith
  have gr2 : 0 < gramD y x (1 / 2) := by unfold gramD at gr ⊢; linarith
  have xy12 : 0.12 < x ∧ 0.12 < y := by
    rcases le_total x y with h | h
    · have := hPD x y x3 h ym gr1 pent
      exact ⟨this, by linarith⟩
    · have := hPD y x y3 h xm gr2 (by rw [F_swap12 y x]; linarith)
      exact ⟨by linarith, this⟩
  obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, ⟨p5, p6⟩, p7, p8⟩ := hPA x y xy12.1.le xm xy12.2.le ym
  obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, ⟨r5, r6⟩, -, -⟩ := hPA y x xy12.2.le ym xy12.1.le xm
  -- the triangle angles in the pentagon
  have o0 : angFace v o {o, b, c} = angX x y (1 / 2) := by rw [angFace_corner hob hbc hoc, Kbc.2]
  have o1 : angFace v o {o, b, a} = angX x (1 / 2) (1 / 2) := by
    rw [angFace_corner hob hba hoa, Koa.2, Kba.2]
  have o2 : angFace v o {o, c, d} = angX y (1 / 2) (1 / 2) := by
    rw [angFace_corner hoc hcd hod, Kod.2, Kcd.2]
  have b0 : angFace v b {o, b, c} = angX (1 / 2) x y := by
    rw [insert_comm, angFace_corner hob.symm hoc hbc, hx', Kbc.2, angX_swap12]
  have b1 : angFace v b {o, b, a} = angX x (1 / 2) (1 / 2) := by
    rw [insert_comm, angFace_corner hob.symm hoa hba, hx', Kba.2, Koa.2]
  have c0 : angFace v c {o, b, c} = angX (1 / 2) y x := by
    rw [show ({o, b, c} : Finset (Fin 12)) = {c, b, o} by ext; simp; tauto,
      angFace_corner hbc.symm hob.symm hoc.symm, hy', Kbc.symm.2, hx']
  have c2 : angFace v c {o, c, d} = angX y (1 / 2) (1 / 2) := by
    rw [insert_comm, angFace_corner hoc.symm hod hcd, hy', Kcd.2, Kod.2]
  have a1 : angFace v a {o, b, a} = g x := by
    rw [show ({o, b, a} : Finset (Fin 12)) = {a, o, b} by ext; simp; tauto,
      angFace_corner hoa.symm hob hba.symm, Koa.symm.2, Kba.symm.2]; rfl
  have d2 : angFace v d {o, c, d} = g y := by
    rw [show ({o, c, d} : Finset (Fin 12)) = {d, o, c} by ext; simp; tauto,
      angFace_corner hod.symm hoc hcd.symm, Kod.symm.2, Kcd.symm.2]; rfl
  -- "The points `a` and `d` are distinct, since the angle at `o` is less than `2π`."
  have had : a ≠ d := by
    rintro rfl
    have hdeg : T.deg o ≤ 3 := deg_le_threeB (a := c) (b := a) (c := b) t2 (by perm t1) (by perm t0)
    have hsub : ({{o, b, c}, {o, b, a}, {o, c, a}} : Finset (Finset (Fin 12))) ⊆ T.faces.filter (o ∈ ·) := by
      intro f hf
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      exacts [mem_filter.2 ⟨t0, by simp⟩, mem_filter.2 ⟨t1, by simp⟩, mem_filter.2 ⟨t2, by simp⟩]
    have heq := eq_of_subset_of_card_le hsub (by
      rw [card_eq_three.2 ⟨_, _, _, f10.symm, f20.symm, f12, rfl⟩]; exact hdeg)
    have := hT.angle_sum o
    rw [← heq, sum_insert (by simp [f10.symm, f20.symm]), sum_pair f12, o0, o1, o2] at this
    have := Real.pi_gt_three
    linarith
  have hnd : [o, a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨hoa, hob, hoc, hod⟩, ⟨hba.symm, hac, had⟩, ⟨hbc, hdb.symm⟩, hcd⟩
  have hab := hba.symm; have hca := hac.symm; have hbd := hdb.symm
  have hR := regions hD hr hadj hv hT h7 (P := {o, a, b, c, d}) (fun z => by
      rw [cF, cE]
      by_cases z1 : z = o
      · subst z1; simp
      by_cases z2 : z = a
      · subst z2; simp [hoa.symm, hab, hac, had]
      by_cases z3 : z = b
      · subst z3; simp [hob.symm, hba, hbc, hbd]
      by_cases z4 : z = c
      · subst z4; simp [hoc.symm, hca, hbc.symm, hcd]
      by_cases z5 : z = d
      · subst z5; simp [hod.symm, had.symm, hdb, hcd.symm]
      simp [z1, z2, z3, z4, z5]) (fun z hz => by
      simp only [mem_insert, mem_singleton, not_or] at hz
      rw [cF]; simp [hz])
  -- the region across `bc`
  have across : ∀ z z', z = b ∧ z' = c ∨ z = c ∧ z' = b → (Q v T z).val.map (ca v T z) = 0 → 1 ≤ tri v T z' := by
    intro z z' hz hq
    obtain ⟨w, hwo, hw, -⟩ := (show T.Tri b c o from by perm t0).other
    have hzf : z ∈ ({b, c, w} : Finset (Fin 12)) ∧ z' ∈ ({b, c, w} : Finset (Fin 12)) := by
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have nb : ¬ Bad v T {b, c, w} := fun h => by
      rcases (bad_f _ hw).1 h with h | h | h
      · have : w ∈ ({o, b, c} : Finset (Fin 12)) := h ▸ by simp
        simp [hwo, hw.ne.2.1.symm, hw.ne.2.2.symm] at this
      · have : c ∈ ({o, b, a} : Finset (Fin 12)) := h ▸ by simp
        simp [hoc.symm, hbc.symm, hca] at this
      · have : b ∈ ({o, c, d} : Finset (Fin 12)) := h ▸ by simp
        simp [hob.symm, hbc, hbd] at this
    have ng : ¬ GF v T {b, c, w} := fun h => by
      have h1 := Q_filter hw hzf.1 h
      have h2 : Q v T z = ∅ := val_eq_zero.1 (Multiset.map_eq_zero.1 hq)
      rw [h2, filter_empty, card_empty] at h1; omega
    have he : longSides v {b, c, w} = ∅ := by
      by_contra hcon; exact nb ⟨hcon, ng⟩
    exact card_pos.2 ⟨_, mem_filter.2 ⟨hw, hzf.2, he⟩⟩
  refine hC _ _ _ _ o a b c d hnd hR (by rw [sum_tri, h0]) ?_ ?_ ?_ ?_ ?_
    (across b c (.inl ⟨rfl, rfl⟩)) (across c b (.inr ⟨rfl, rfl⟩))
  · have : pen v T a = g x := by
      unfold pen; rw [sumF, ← a1]; simp [hoa.symm, hab, hac, had]
    rw [this]; exact ⟨p1, p2⟩
  · have : pen v T d = g y := by
      unfold pen; rw [sumF, ← d2]; simp [hod.symm, had.symm, hdb, hcd.symm]
    rw [this]; exact ⟨r1, r2⟩
  · have : pen v T b = angX (1 / 2) x y + angX x (1 / 2) (1 / 2) := by
      unfold pen; rw [sumF, ← b0, ← b1]; simp [hob.symm, hba, hbc, hbd]
    rw [this]; constructor <;> linarith
  · have : pen v T c = angX (1 / 2) y x + angX y (1 / 2) (1 / 2) := by
      unfold pen; rw [sumF, ← c0, ← c2]; simp [hoc.symm, hca, hbc.symm, hcd]
    rw [this]; constructor <;> linarith
  · have : pen v T o = angX x y (1 / 2) + (angX x (1 / 2) (1 / 2) + angX y (1 / 2) (1 / 2)) := by
      unfold pen; rw [sumF, ← o0, ← o1, ← o2]; simp
    rw [this]; constructor <;> linarith

/-- "Hence `k = 6`." -/
theorem notSeven (hK : Consts) (hD : Diag) (hA : AreaSum) (hr : QuadRange) (hadj : QuadAdj) (hN : AreaNNS)
    (hPD : PentDots) (hPA : PentAngles) (hC : CountQuads) (hC' : CountPent) : NotSeven := by
  intro v T hv hT h h7
  obtain ⟨h3, h0⟩ := counts h7 h
  rcases Nat.eq_zero_or_pos (N v T 2) with h2 | h2
  · exact no_two hD hr hadj hC hv hT h7 h2 h3 (by omega)
  · exact no_pent hK hD hA hr hadj hN hPD hPA hC' hv hT h7 (by omega) h3 (by omega)

end Shell
end KeplerHand
