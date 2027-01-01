module

public import KeplerHand.Graph.Four
public import KeplerHand.Graph.NoSep
public import KeplerHand.Graph.Rim

/-! Chapter 2, Appendix A, four units of excess on fourteen vertices, no vertex of degree three and
four high vertices: every chordless four-cycle through a degree-five vertex has a singleton side,
by the count of the paper on the two sides. With `Good.not_four_high` this gives the last case. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.SphereTri
variable {n : ℕ} {T : SphereTri n} {S A B : Finset (Fin n)} {a b c e u v : Fin n}

/-- arcs add over two sets without edges between them -/
theorem w_union (hd : Disjoint A B) (h : ∀ a ∈ A, ∀ b ∈ B, ¬ T.Adj a b) :
    T.w (A ∪ B) v = T.w A v + T.w B v := by
  classical
  have hk := T.k_union A B v hd
  have hq : T.q (A ∪ B) v = T.q A v + T.q B v := by
    rw [q_def, q_def, q_def, ← Finset.card_union_of_disjoint]
    · congr 1; ext f
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hf, hv, hS⟩
        obtain ⟨x, y, h1, h2, h3, rfl⟩ := Ch2.face_form T hf hv
        have xy : T.Adj x y := ⟨h3, _, hf, by simp, by simp⟩
        have hx := hS x (by simp) h1.symm
        have hy := hS y (by simp) h2.symm
        have all : ∀ X : Finset (Fin n), x ∈ X → y ∈ X →
            ∀ a ∈ ({v, x, y} : Finset (Fin n)), a ≠ v → a ∈ X := by
          intro X hx hy a ha hav
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact absurd rfl hav
          · exact hx
          · exact hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact .inl ⟨hf, hv, all A hx hy⟩
        · exact absurd xy (h x hx y hy)
        · exact absurd xy.symm (h y hy x hx)
        · exact .inr ⟨hf, hv, all B hx hy⟩
      · rintro (⟨hf, hv, hS⟩ | ⟨hf, hv, hS⟩)
        · exact ⟨hf, hv, fun a ha h => .inl (hS a ha h)⟩
        · exact ⟨hf, hv, fun a ha h => .inr (hS a ha h)⟩
    · rw [Finset.disjoint_left]
      intro f hf hf'
      obtain ⟨hf, hv, h1⟩ := Finset.mem_filter.1 hf
      obtain ⟨_, _, h2⟩ := Finset.mem_filter.1 hf'
      obtain ⟨x, y, hx, _, _, rfl⟩ := Ch2.face_form T hf hv
      exact Finset.disjoint_left.1 hd (h1 x (by simp) hx.symm) (h2 x (by simp) hx.symm)
  have := T.k_eq (A ∪ B) v; have := T.k_eq A v; have := T.k_eq B v
  omega

/-- Without separating triangles, a rim that does not take up all of `S` has four vertices. -/
theorem four_le_rim (ht : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces)
    (h' : Sᶜ.Nonempty) (hO : (S \ T.rim S).Nonempty) : 4 ≤ (T.rim S).card := by
  classical
  by_contra hlt
  set O := S \ T.rim S with hOd
  set M := (T.rim S).filter fun m => ∃ a ∈ O, T.Adj m a with hM
  have memO : ∀ {a}, a ∈ O → a ∈ S ∧ ∀ w, T.Adj a w → w ∈ S := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
    refine ⟨h1, fun w haw => ?_⟩
    by_contra hw; exact h2 (mem_rim.2 ⟨h1, w, hw, haw⟩)
  have step : ∀ a ∈ O, ∀ d, d ∉ O → T.Adj a d → d ∈ M := by
    intro a ha d hd had
    have hdS := (memO ha).2 d had
    have hdr : d ∈ T.rim S := by
      by_contra hdr; exact hd (Finset.mem_sdiff.2 ⟨hdS, hdr⟩)
    exact Finset.mem_filter.2 ⟨hdr, a, ha, had.symm⟩
  have hdOM : Disjoint O M := by
    rw [Finset.disjoint_left]; intro a ha hm
    exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_filter.1 hm).1
  set D := (O ∪ M)ᶜ with hD
  have hOD : Disjoint O D := by
    rw [hD, Finset.disjoint_left]; intro a ha hd
    exact Finset.mem_compl.1 hd (Finset.mem_union_left _ ha)
  have hna : ∀ a ∈ O, ∀ d ∈ D, ¬ T.Adj a d := by
    intro a ha d hd had
    rw [hD, Finset.mem_compl, Finset.mem_union, not_or] at hd
    exact hd.2 (step a ha d hd.1 had)
  have hMc : Mᶜ = O ∪ D := by
    ext x; simp only [hD, Finset.mem_compl, Finset.mem_union, not_or]
    have : x ∈ O → x ∉ M := fun h => Finset.disjoint_left.1 hdOM h
    tauto
  have hwM : ∀ m ∈ M, 2 ≤ T.w M m := by
    intro m hm
    obtain ⟨hmr, o, ho, hmo⟩ := Finset.mem_filter.1 hm
    obtain ⟨hmS, y, hy, hmy⟩ := mem_rim.1 hmr
    have hyD : y ∈ D := by
      rw [hD, Finset.mem_compl, Finset.mem_union, not_or]
      exact ⟨fun h => hy (memO h).1, fun h => hy (mem_rim.1 (Finset.mem_filter.1 h).1).1⟩
    rw [← w_compl, hMc, w_union hOD hna]
    have h1 := T.one_le_w O m (T.k_pos.2 ⟨o, ho, hmo⟩)
      (k_lt_of_out hmy fun h => hy (memO h).1)
    have h2 := T.one_le_w D m (T.k_pos.2 ⟨y, hyD, hmy⟩)
      (k_lt_of_out hmo (Finset.disjoint_left.1 hOD ho))
    omega
  obtain ⟨m, hm⟩ : M.Nonempty := by
    obtain ⟨y, hy⟩ := h'
    obtain ⟨a, ha, b, hb, hab⟩ := T.exists_out hO
      ⟨y, Finset.mem_compl.2 fun h => Finset.mem_compl.1 hy (memO h).1⟩
    exact ⟨b, step a ha b hb hab⟩
  have hM3 : M.card ≤ 3 := (Finset.card_filter_le _ _).trans (by omega)
  have adj : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → T.Adj x y := by
    intro x hx y hy hxy
    by_contra hn
    have h1 := hwM x hx
    have h2 := T.k_eq M x
    have h3 : T.k M x ≤ ((M.erase x).erase y).card := by
      rw [k_eq_card]
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨hz, hxz⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_erase.2 ⟨fun e => hn (e ▸ hxz), Finset.mem_erase.2 ⟨hxz.1.symm, hz⟩⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx] at h3
    omega
  have h1 := hwM m hm
  have h2 := T.k_eq M m
  have h2' : T.k M m = (M.filter (T.Adj m)).card := T.k_eq_card M m
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < (M.filter (T.Adj m)).card)
  obtain ⟨hx, mx⟩ := Finset.mem_filter.1 hx
  obtain ⟨hy, my⟩ := Finset.mem_filter.1 hy
  have hf := ht m x y mx (adj x hx y hy hxy) my
  have hq : 1 ≤ T.q M m := by
    have := T.q_erase (S := M) (u := m) (v := x) mx.1.symm
    have := s_pos hx hy hf
    omega
  have h3 : (M.filter (T.Adj m)).card ≤ (M.erase m).card := Finset.card_le_card fun z hz => by
    obtain ⟨hz, hmz⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_erase.2 ⟨hmz.1.symm, hz⟩
  rw [Finset.card_erase_of_mem hm] at h3
  omega

/-- total deficit and excess of a set -/
def lowSum (T : SphereTri n) (S : Finset (Fin n)) : ℕ := ∑ v ∈ S, (5 - T.deg v)
def highSum (T : SphereTri n) (S : Finset (Fin n)) : ℕ := ∑ v ∈ S, (T.deg v - 5)

theorem deg_low_high (T : SphereTri n) (S : Finset (Fin n)) :
    ∑ v ∈ S, T.deg v + T.lowSum S = 5 * S.card + T.highSum S := by
  unfold lowSum highSum
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by omega

/-- The count on one side of a chordless four-cycle. -/
theorem quad_side (h4 : ∀ v, 4 ≤ T.deg v)
    (ht : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces)
    (h : T.Side S) (hy : T.facesMeet S 1 = 4) (h2 : 2 ≤ S.card) :
    T.facesMeet S 2 + 2 + T.highSum S = S.card + T.lowSum S ∧
    (T.rim S).card ≤ T.facesMeet S 2 ∧
    (S.card ≤ 3 → 2 + T.highSum S ≤ T.lowSum S) ∧ (4 ≤ S.card → 4 ≤ (T.rim S).card) := by
  classical
  have h1 := h.count eulerSides
  have h3 := T.deg_low_high S
  have h5 := KeplerHand.rimLe n T S h h2
  have e : T.facesMeet S 2 + 2 + T.highSum S = S.card + T.lowSum S := by omega
  have hsub := rim_sub (T := T) S
  refine ⟨e, h5, fun hS => ?_, fun hS => ?_⟩
  · have : T.rim S = S := by
      refine Finset.Subset.antisymm hsub fun v hv => ?_
      by_contra hr
      have hall : S.erase v ⊇ (Finset.univ.filter (T.Adj v)) := by
        intro w hw
        have hvw := (Finset.mem_filter.1 hw).2
        refine Finset.mem_erase.2 ⟨hvw.1.symm, ?_⟩
        by_contra hw'; exact hr (mem_rim.2 ⟨hv, w, hw', hvw⟩)
      have h7 := Finset.card_le_card hall
      have h8 : T.k Finset.univ v = (Finset.univ.filter (T.Adj v)).card := T.k_eq_card _ _
      rw [k_univ] at h8
      rw [Finset.card_erase_of_mem hv] at h7
      have := h4 v; omega
    rw [this] at h5; omega
  · rcases (S \ T.rim S).eq_empty_or_nonempty with h0 | h0
    · have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 h0); omega
    · exact four_le_rim ht h.2.1 h0

/-- Eight internal vertices of degree at least five: no excess. -/
theorem eight_side (h : T.Side S) (h5 : ∀ v ∈ S, 5 ≤ T.deg v) (h8 : S.card = 8)
    (hx : T.facesMeet S 2 + T.highSum S = 6) (hm : (T.rim S).card ≤ T.facesMeet S 2)
    (hm4 : 4 ≤ (T.rim S).card) : T.highSum S = 0 := by
  classical
  have he := h.edges eulerSides
  have ht : 2 * T.edgesIn S = ∑ v ∈ S, T.k S v := by rw [two_edges, sum_k]
  have hb := KeplerHand.rimBound n T S h (by omega)
  have hc := Finset.card_sdiff_add_card_eq_card (rim_sub (T := T) S)
  have hd : (S \ T.rim S).card * 5 ≤ ∑ v ∈ S \ T.rim S, T.deg v := by
    simpa using Finset.card_nsmul_le_sum _ _ 5 fun v hv => h5 v (Finset.mem_sdiff.1 hv).1
  by_contra h0
  have : (T.rim S).card = 4 ∨ (T.rim S).card = 5 := by omega
  rcases this with h1 | h1
  · rw [show (S \ T.rim S).card = 4 by omega] at hb hd
    have : Nat.choose 4 2 = 6 := rfl
    omega
  · rw [show (S \ T.rim S).card = 3 by omega] at hb hd
    have : Nat.choose 3 2 = 3 := rfl
    omega

/-- A chordless four-cycle. -/
theorem hole_four (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c e) (hda : T.Adj e a)
    (hac : a ≠ c) (hbd : b ≠ e) (nac : ¬ T.Adj a c) (nbd : ¬ T.Adj b e) :
    T.IsHole {a, b, c, e} ∧ ({a, b, c, e} : Finset (Fin n)).card = 4 := by
  classical
  have n1 := hab.1; have n2 := hbc.1; have n3 := hcd.1; have n4 := hda.1
  have hc4 : ({a, b, c, e} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [n1, hac, n4.symm]),
      Finset.card_insert_of_notMem (by simp [n2, hbd]), Finset.card_pair n3]
  have h1 : ∀ v, ¬ T.Adj v v := fun v h => h.1 rfl
  have nca : ¬ T.Adj c a := fun h => nac h.symm
  have ndb : ¬ T.Adj e b := fun h => nbd h.symm
  have e1 : ({b, e} : Finset (Fin n)).card = 2 := Finset.card_pair hbd
  have e2 : ({a, c} : Finset (Fin n)).card = 2 := Finset.card_pair hac
  refine ⟨⟨fun v hv => ?_, ⟨⟨a, by simp⟩, fun C hC ⟨z, hz⟩ hcl => ?_⟩, fun hf => ?_⟩, hc4⟩
  · rw [k_eq_card]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h1, hab, hab.symm, hbc, hbc.symm,
        hcd, hcd.symm, hda, hda.symm, nac, nca, nbd, ndb, e1, e2]
  · have ab : a ∈ C → b ∈ C := fun h => hcl a h b (by simp) hab
    have bc : b ∈ C → c ∈ C := fun h => hcl b h c (by simp) hbc
    have cd : c ∈ C → e ∈ C := fun h => hcl c h e (by simp) hcd
    have da : e ∈ C → a ∈ C := fun h => hcl e h a (by simp) hda
    have hz' := hC hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    have ha : a ∈ C := by rcases hz' with rfl | rfl | rfl | rfl <;> tauto
    refine Finset.Subset.antisymm hC fun y hy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> tauto
  · have := T.card_face _ hf; omega

/-- **Four-cycles at excess four.** With no vertex of degree three and four vertices of degree six,
a chordless four-cycle through a vertex of degree at most five has a singleton side. -/
theorem singleton_side {T : SphereTri 14} {a b c e : Fin 14} (hex : T.excess = 4)
    (h4 : ∀ v, 4 ≤ T.deg v) (h6 : ∀ v, T.deg v ≤ 6)
    (ht : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces) (ha : T.deg a ≤ 5)
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c e) (hda : T.Adj e a)
    (hac : a ≠ c) (hbd : b ≠ e) (nac : ¬ T.Adj a c) (nbd : ¬ T.Adj b e) :
    ∃ x, T.deg x = 4 ∧ T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ T.Adj x e := by
  classical
  obtain ⟨hC, hc⟩ := hole_four hab hbc hcd hda hac hbd nac nbd
  set C : Finset (Fin 14) := {a, b, c, e} with hCd
  obtain ⟨A, B, sA, sB, hd, hU, -, yA, yB, tC⟩ := KeplerHand.holeSides 14 T C hC
  have fin : ∀ A : Finset (Fin 14), T.Side A → T.facesMeet A 1 = C.card →
      (∀ v ∈ C, ∃ a ∈ A, T.Adj v a) → ¬ 2 ≤ A.card →
      ∃ x, T.deg x = 4 ∧ T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ T.Adj x e := by
    intro A sA yA tA h
    have h1 := sA.count eulerSides
    have h2 := sA.edges eulerSides
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1
      (by have := Finset.card_pos.2 sA.1.1; omega : A.card = 1)
    have adj : ∀ v ∈ C, T.Adj x v := fun v hv => by
      obtain ⟨y, hy, hvy⟩ := tA v hv
      rw [Finset.mem_singleton] at hy; exact hy ▸ hvy.symm
    rw [Finset.sum_singleton, Finset.card_singleton] at h1 h2
    exact ⟨x, by omega, adj a (by simp [hCd]), adj b (by simp [hCd]), adj c (by simp [hCd]),
      adj e (by simp [hCd])⟩
  by_cases hA2 : 2 ≤ A.card
  swap; · exact fin A sA yA (fun v hv => (tC v hv).1) hA2
  by_cases hB2 : 2 ≤ B.card
  swap; · exact fin B sB yB (fun v hv => (tC v hv).2) hB2
  exfalso
  have hs := Finset.card_union_of_disjoint hd
  rw [hU, Finset.card_compl, Fintype.card_fin, hc] at hs
  -- the excess is all inside
  have split : ∀ f : Fin 14 → ℕ, ∑ v, f v = ∑ v ∈ C, f v + (∑ v ∈ A, f v + ∑ v ∈ B, f v) := by
    intro f
    rw [← Finset.sum_union hd, hU, Finset.sum_add_sum_compl]
  have hη := split fun v => T.deg v - 5
  have hδ := split fun v => 5 - T.deg v
  have hC3 : ∑ v ∈ C, (T.deg v - 5) ≤ 3 := by
    rw [hCd, Finset.sum_insert (by simp [hab.1, hac, hda.1.symm]),
      Finset.sum_insert (by simp [hbc.1, hbd]), Finset.sum_pair hcd.1]
    have := h6 b; have := h6 c; have := h6 e; omega
  have hexd : ∑ v, (T.deg v - 5) = 4 := hex
  have hadd := T.excess_add
  change _ = _ + (T.highSum A + T.highSum B) at hη
  change _ = _ + (T.lowSum A + T.lowSum B) at hδ
  have h5of : ∀ S : Finset (Fin 14), T.lowSum S = 0 → ∀ v ∈ S, 5 ≤ T.deg v := fun S h v hv => by
    have := (Finset.sum_eq_zero_iff.1 h) v hv; omega
  have key : ∀ A B : Finset (Fin 14), T.Side A → T.Side B → T.facesMeet A 1 = C.card →
      T.facesMeet B 1 = C.card → 2 ≤ A.card → 2 ≤ B.card → A.card + B.card = 10 → A.card ≤ 3 →
      T.lowSum A + T.lowSum B ≤ 2 → T.highSum A + T.highSum B = 0 := by
    intro A B sA sB yA yB hA hB hs h3 hl
    obtain ⟨a1, a2, a3, a4⟩ := quad_side h4 ht sA (yA.trans hc) hA
    obtain ⟨b1, b2, b3, b4⟩ := quad_side h4 ht sB (yB.trans hc) hB
    have a5 := a3 h3
    have hB5 := h5of B (by omega)
    have h7 : B.card ≠ 7 := fun h7 => (sevenDisk 14 T B sB h7 hB5).2 (yB.trans hc)
    have := eight_side sB hB5 (by omega) (by omega) b2 (b4 (by omega))
    omega
  have hz : T.highSum A + T.highSum B = 0 := by
    by_cases hA3 : A.card ≤ 3
    · exact key A B sA sB yA yB hA2 hB2 (by omega) hA3 (by omega)
    by_cases hB3 : B.card ≤ 3
    · have := key B A sB sA yB yA hB2 hA2 (by omega) hB3 (by omega); omega
    obtain ⟨a1, a2, a3, a4⟩ := quad_side h4 ht sA (yA.trans hc) hA2
    obtain ⟨b1, b2, b3, b4⟩ := quad_side h4 ht sB (yB.trans hc) hB2
    have := a4 (by omega); have := b4 (by omega)
    omega
  omega

/-- **Excess four on fourteen vertices, the last case.** With no vertex of degree three and four
vertices of degree six, a vertex of degree five has at most three high neighbors. -/
theorem five_three_high {T : SphereTri 14} (hex : T.excess = 4) (h4 : ∀ v, 4 ≤ T.deg v)
    (h6 : ∀ v, T.deg v ≤ 6) {a : Fin 14} (ha : T.deg a = 5) :
    ((T.lk a).filter fun v => 6 ≤ T.deg v).card ≤ 3 := by
  classical
  by_contra hlt
  have hadd := T.excess_add
  have hδ : ∑ v, (5 - T.deg v) = 2 := by omega
  have low : (Finset.univ.filter fun v => T.deg v = 4).card ≤ 2 := by
    rw [← hδ, Finset.card_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs <;> omega
  have ht := noSep 14 T (.inr rfl) h4 low
  have hG : T.Good a := ⟨h4, ht, fun b c e h1 h2 h3 h5 h7 h8 h9 h10 => by
    obtain ⟨x, x1, x2, x3, x4, x5⟩ := singleton_side hex h4 h6 ht ha.le h1 h3.symm h5 h2.symm
      h8.symm h7 (fun h => h10 h.symm) h9
    exact ⟨x, x1, x2, x3, x5, x4⟩⟩
  -- all four high vertices are neighbors
  have hhigh : (Finset.univ.filter fun v => 6 ≤ T.deg v).card = 4 := by
    rw [← hex, excess, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := h6 v; split_ifs <;> omega
  have hsub : (T.lk a).filter (fun v => 6 ≤ T.deg v) ⊆ Finset.univ.filter fun v => 6 ≤ T.deg v :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hsd := Finset.card_filter_add_card_filter_not (s := T.lk a) (fun v => 6 ≤ T.deg v)
  rw [heq, hhigh, card_R, ha] at hsd
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (by omega :
    ((T.lk a).filter fun v => ¬ 6 ≤ T.deg v).card = 1)
  have hx' : x ∈ (T.lk a).filter fun v => ¬ 6 ≤ T.deg v := by rw [hx]; simp
  refine hG.not_four_high eulerSides rfl ha (mem_R.1 (Finset.mem_filter.1 hx').1) (fun u hu hux => ?_)
    (fun e he => ?_) fun x4 e he f hf e4 f4 => ?_
  · by_contra h
    have : u ∈ (T.lk a).filter fun v => ¬ 6 ≤ T.deg v :=
      Finset.mem_filter.2 ⟨mem_R.2 hu, by have := h6 u; omega⟩
    rw [hx, Finset.mem_singleton] at this; exact hux this
  · by_contra h
    have : e ∈ Finset.univ.filter fun v => 6 ≤ T.deg v :=
      Finset.mem_filter.2 ⟨Finset.mem_univ e, by omega⟩
    rw [← heq] at this
    exact (mem_E.1 he).2 (mem_R.1 (Finset.mem_filter.1 this).1)
  · by_contra hef
    have hxa := mem_R.1 (Finset.mem_filter.1 hx').1
    have hxe : x ≠ e := by rintro rfl; exact (mem_E.1 he).2 hxa
    have hxf : x ≠ f := by rintro rfl; exact (mem_E.1 hf).2 hxa
    have h1 : ({x, e, f} : Finset (Fin 14)) ⊆ Finset.univ.filter fun v => T.deg v = 4 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [*]
    have := Finset.card_le_card h1
    rw [Finset.card_insert_of_notMem (by simp [hxe, hxf]), Finset.card_pair hef] at this
    omega

/-- The same for four given neighbors. -/
theorem no_five_four_high {T : SphereTri 14} (hex : T.excess = 4) (h4 : ∀ x, 4 ≤ T.deg x)
    {v p q r s : Fin 14} (hv : T.deg v = 5) (hp : T.deg p = 6) (hq : T.deg q = 6)
    (hr : T.deg r = 6) (hs : T.deg s = 6) (vp : T.Adj v p) (vq : T.Adj v q) (vr : T.Adj v r)
    (vs : T.Adj v s) (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s)
    (rs : r ≠ s) : False := by
  classical
  have hc : ({p, q, r, s} : Finset (Fin 14)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [pq, pr, ps]),
      Finset.card_insert_of_notMem (by simp [qr, qs]), Finset.card_pair rs]
  have h6 : ∀ x, T.deg x ≤ 6 := by
    intro x
    by_contra hx
    have hx' : x ∉ ({p, q, r, s} : Finset (Fin 14)) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> omega
    have h1 := Finset.sum_le_sum_of_subset (f := fun v => T.deg v - 5)
      (Finset.subset_univ (insert x ({p, q, r, s} : Finset (Fin 14))))
    have h2 : ∑ v, (T.deg v - 5) = 4 := hex
    rw [h2, Finset.sum_insert hx', Finset.sum_insert (by simp [pq, pr, ps]),
      Finset.sum_insert (by simp [qr, qs]), Finset.sum_pair rs] at h1
    omega
  have h1 := five_three_high hex h4 h6 hv
  have h2 : ({p, q, r, s} : Finset (Fin 14)) ⊆ (T.lk v).filter fun v => 6 ≤ T.deg v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_filter.2 ⟨mem_R.2 ?_, ?_⟩ <;>
      rcases hx with rfl | rfl | rfl | rfl <;> first | assumption | omega
  have := Finset.card_le_card h2
  omega

end KeplerHand.SphereTri
