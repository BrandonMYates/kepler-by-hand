module

public import KeplerHand.Ch4A.SmallDisksFirst
public import KeplerHand.Tri.Small
public import KeplerHand.Ch4B.Ring

/-! Chapter 4, "One degree-three vertex `T` and one degree-four `X`", the cases `r = 3` and `r = 2`:
the count of the six vertices on the far side, by the small-disk argument (`Side.first_six`).

* `IsHole.far`: beyond a cycle whose near side is a known set `I` lie the other vertices, a disk.
* `Flag.no_three_lows` (`r = 3`): the outside thirds of `ABC` form a triangle; the six vertices beyond
  it have deficit at most one, which is impossible.
* `Side.sees_one` (`r = 2`): six internal vertices beyond a 4-cycle; the exterior walk is a pentagon,
  and the low vertex `X` sees at most one boundary vertex, whether or not it is on the walk.
* `LowPair.far_low` (`r = 2`): the consequence used for the marks `T, X, B, C`. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
open Finset
variable {n : ℕ} {T : SphereTri n}

/-- If the near side of a cycle `C` is the set `I` of pairwise adjacent vertices, the rest is a disk
with boundary `C`. -/
theorem IsHole.far {C I : Finset (Fin n)} (hC : T.IsHole C) (hI : I.Nonempty) (hd : Disjoint I C)
    (hp : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → T.Adj x y) (hcl : ∀ x ∈ I, ∀ y, T.Adj x y → y ∈ I ∨ y ∈ C) :
    T.Side (C ∪ I)ᶜ ∧ T.facesMeet (C ∪ I)ᶜ 1 = C.card := by
  obtain ⟨S, S', hS, hS', hdis, hU, hno, h1, h1', -⟩ := holeSides n T C hC
  have key : ∀ S S' : Finset (Fin n), T.Side S → Disjoint S S' → S ∪ S' = Cᶜ →
      (∀ a ∈ S, ∀ b ∈ S', ¬ T.Adj a b) → (∃ i ∈ I, i ∈ S) → S' = (C ∪ I)ᶜ := by
    rintro S S' hS hdis hU hno ⟨i, hi, hiS⟩
    have mem : ∀ x, x ∈ S ∨ x ∈ S' ↔ x ∉ C := fun x => by rw [← mem_union, hU, mem_compl]
    have hIS : I ⊆ S := fun x hx => by
      by_cases e : i = x
      · exact e ▸ hiS
      · exact ((mem x).2 (disjoint_left.1 hd hx)).resolve_right fun h => hno i hiS x h (hp i hi x hx e)
    have : I = S := hS.1.2 I hIS hI fun x hx y hy hxy =>
      (hcl x hx y hxy).resolve_right ((mem y).1 (.inl hy))
    subst this
    ext x
    rw [mem_compl, mem_union, not_or, ← mem x]
    have := fun h : x ∈ I => disjoint_left.1 hdis h
    tauto
  obtain ⟨i, hi⟩ := hI
  have hiU : i ∈ S ∪ S' := by rw [hU, mem_compl]; exact disjoint_left.1 hd hi
  rcases mem_union.1 hiU with h | h
  · rw [← key S S' hS hdis hU hno ⟨i, hi, h⟩]; exact ⟨hS', h1'⟩
  · rw [← key S' S hS' hdis.symm (by rw [union_comm, hU]) (fun a ha b hb h => hno b hb a ha h.symm)
      ⟨i, hi, h⟩]
    exact ⟨hS, h1⟩

/-- a vertex with a link of length four -/
theorem nbr4 {v a b c d x : Fin n} (f0 : T.Tri v a b) (f1 : T.Tri v b c) (f2 : T.Tri v c d)
    (f3 : T.Tri v d a) (hac : a ≠ c) (hbd : b ≠ d) (hx : T.Adj v x) : x = a ∨ x = b ∨ x = c ∨ x = d := by
  obtain ⟨y, hy⟩ := hx.tri
  have := link_closed4A ({a, b, c, d} : Finset (Fin n)) (p := a) (by simp) f0 (by
    intro x y hxy hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with e | e | e | e <;> rw [e] at hxy
    · rcases f0.two f3.swap hbd hxy with k | k <;> simp [k]
    · rcases f0.swap.two f1 hac hxy with k | k <;> simp [k]
    · rcases f1.swap.two f2 hbd hxy with k | k <;> simp [k]
    · rcases f2.swap.two f3 hac.symm hxy with k | k <;> simp [k]) _ _ hy
  simpa only [mem_insert, mem_singleton] using this

/-- the deficit of a set in which only `X` may be low -/
theorem dfc_le_one {W : Finset (Fin n)} {X : Fin n} (hX : 4 ≤ T.deg X)
    (h5 : ∀ v ∈ W, v ≠ X → 5 ≤ T.deg v) : T.dfc W ≤ 1 := by
  calc T.dfc W ≤ ∑ v ∈ W, if v = X then 1 else 0 := sum_le_sum fun v hv => by
        split_ifs with e
        · subst e; omega
        · have := h5 v hv e; omega
    _ ≤ 1 := by rw [sum_ite_eq']; split_ifs <;> omega

/-- Case `r = 3`: "the three outside thirds of `ABC` are distinct and joined in a triangle by the
links. The six on the far side have deficit at most one, impossible by the small-disk argument." -/
theorem Flag.no_three_lows {T : SphereTri 12} (hF : T.Flag) {a b c X : Fin 12} (h : T.Tri a b c)
    (ha : T.deg a = 4) (hb : T.deg b = 4) (hc : T.deg c = 4) (hX : 4 ≤ T.deg X)
    (h5 : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ X → 5 ≤ T.deg v) : False := by
  -- the outside thirds: `p` at `bc`, `s` at `ab`, `q` at `ca`
  obtain ⟨p, s, q, L⟩ : ∃ p s q, T.LowPair b c a p s q := by
    obtain ⟨a', p', s, q, L⟩ := hF.exists_low_pair h.rot.adj hb hc
    rcases L.bca.two L.bcp L.ap h.rot with rfl | rfl
    · exact ⟨p', s, q, L⟩
    · exact ⟨a', s, q, L.bcp, L.bca, L.bsp.swap, L.bas.swap, L.cqp.swap, L.caq.swap, L.ap.symm, L.sc, L.qb⟩
  -- the link of `a` joins `q` and `s`
  have aqs : T.Tri a q s := by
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
    rwa [e2, e3] at f2
  have sq := L.sq hF
  have na : ∀ y, T.Adj a y → y = b ∨ y = c ∨ y = q ∨ y = s := fun y =>
    nbr4 h L.caq.rot.swap aqs L.bas.rot L.qb.symm L.sc.symm
  have nb : ∀ y, T.Adj b y → y = c ∨ y = a ∨ y = s ∨ y = p := fun y =>
    nbr4 L.bca L.bas L.bsp L.bcp.swap L.sc.symm L.ap
  have nc : ∀ y, T.Adj c y → y = b ∨ y = a ∨ y = q ∨ y = p := fun y =>
    nbr4 L.bca.rot.swap L.caq L.cqp L.bcp.rot L.qb.symm L.ap
  have hps : T.Adj p s := L.bsp.rot.adj.symm
  have hsq : T.Adj s q := aqs.rot.adj.symm
  have hpq : T.Adj p q := L.cqp.rot.adj.symm
  have hcard : ({p, s, q} ∪ {a, b, c} : Finset (Fin 12)).card ≤ 6 :=
    (card_union_le _ _).trans (Nat.add_le_add card_le_three card_le_three)
  by_cases hf : ({p, s, q} : Finset (Fin 12)) ∈ T.faces
  · -- then nothing is left for the other six vertices
    have hf' : T.Tri p s q := hf
    have np : ∀ y, T.Adj p y → y = b ∨ y = c ∨ y = q ∨ y = s := fun y =>
      nbr4 (by perm L.bcp) (by perm L.cqp) (by perm hf') (by perm L.bsp) L.qb.symm L.sc.symm
    have ns : ∀ y, T.Adj s y → y = b ∨ y = a ∨ y = q ∨ y = p := fun y =>
      nbr4 (by perm L.bas) (by perm aqs) (by perm hf') (by perm L.bsp) L.qb.symm L.ap
    have nq : ∀ y, T.Adj q y → y = c ∨ y = a ∨ y = s ∨ y = p := fun y =>
      nbr4 (by perm L.caq) (by perm aqs) (by perm hf') (by perm L.cqp) L.sc.symm L.ap
    have hu := (T.conn_univ.resolve_right (by norm_num)).2 ({p, s, q} ∪ {a, b, c}) (subset_univ _)
      ⟨p, by simp⟩ (by
        intro x hx y _ hxy
        simp only [mem_union, mem_insert, mem_singleton] at hx ⊢
        rcases hx with (rfl | rfl | rfl) | rfl | rfl | rfl
        · have := np y hxy; tauto
        · have := ns y hxy; tauto
        · have := nq y hxy; tauto
        · have := na y hxy; tauto
        · have := nb y hxy; tauto
        · have := nc y hxy; tauto)
    rw [hu, card_univ, Fintype.card_fin] at hcard
    omega
  · have hC : T.IsHole {p, s, q} := card_three_faces hps hsq hpq hf
    have e1 := h.ne; have e2 := L.bas.ne; have e3 := L.bcp.ne; have e4 := L.caq.ne
    have hd : Disjoint ({a, b, c} : Finset (Fin 12)) {p, s, q} := by
      rw [disjoint_left]
      intro x hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with e | e | e
      exacts [L.ap e, e2.2.1 e, e4.2.1 e, e3.2.2 e, e2.2.2 e, L.qb e.symm, e3.2.1 e, L.sc e.symm, e4.2.2 e]
    obtain ⟨hW, hm⟩ := hC.far ⟨a, by simp⟩ hd (by
        intro x hx y hy hxy
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | exact h.adj | exact h.adj.symm | exact h.rot.adj
                | exact h.rot.adj.symm | exact h.swap.adj | exact h.swap.adj.symm) (by
        intro x hx y hxy
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · have := na y hxy; tauto
        · have := nb y hxy; tauto
        · have := nc y hxy; tauto)
    have c3 : ({p, s, q} : Finset (Fin 12)).card = 3 := card_eq_three.2 ⟨p, s, q, hps.1, hpq.1, hsq.1, rfl⟩
    have c3' : ({a, b, c} : Finset (Fin 12)).card = 3 := card_eq_three.2 ⟨a, b, c, e1.1, e1.2.2, e1.2.1, rfl⟩
    have h6 : ({p, s, q} ∪ {a, b, c} : Finset (Fin 12))ᶜ.card = 6 := by
      rw [card_compl, card_union_of_disjoint hd.symm, c3, c3']; rfl
    have hδ : T.dfc ({p, s, q} ∪ {a, b, c} : Finset (Fin 12))ᶜ ≤ 1 := dfc_le_one hX fun v hv hvX => by
      simp only [mem_compl, mem_union, mem_insert, mem_singleton, not_or] at hv
      exact h5 v hv.2.1 hv.2.2.1 hv.2.2.2 hvX
    have := hW.first_six (f := 0) rfl h6 (by omega) hδ
    omega

/-- Case `r = 2`: a disk with six internal vertices, a boundary of length at most four and deficit at
most one, where only `X` may be low. "The unique low `X` on this side is internal and the exterior
walk of the internal graph is a pentagon. If `X` is on it, the remaining vertex has degree five and
sees all five on the walk. Therefore `X` sees at most one boundary vertex. The same holds if `X` is
off the walk." -/
theorem Side.sees_one {W : Finset (Fin n)} (h : T.Side W) (h6 : W.card = 6) (hb : T.facesMeet W 1 ≤ 4)
    {X : Fin n} (hX : T.deg X = 4) (h5 : ∀ v ∈ W, v ≠ X → 5 ≤ T.deg v) :
    X ∈ W ∧ T.k Wᶜ X ≤ 1 := by
  classical
  obtain ⟨hm, -, -, hδ, -⟩ := h.first_six (f := 0) rfl h6 hb (dfc_le_one hX.ge h5)
  have hXW : X ∈ W := by
    by_contra hcon
    have : T.dfc W = 0 := sum_eq_zero fun v hv => by
      have := h5 v hv fun e => hcon (e ▸ hv)
      omega
    omega
  refine ⟨hXW, ?_⟩
  -- `z` is the vertex off the walk
  obtain ⟨z, hz⟩ : ∃ z, W \ T.rim W = {z} := by
    rw [← card_eq_one, card_sdiff_of_subset (rim_sub W)]; omega
  have hz' : z ∈ W \ T.rim W := by rw [hz]; exact mem_singleton_self z
  have hzW : z ∈ W := (mem_sdiff.1 hz').1
  have hin : ∀ {w}, T.Adj z w → w ∈ W := fun hw => inner_nbr hz' hw
  by_cases e : X = z
  · subst e
    have : T.k Wᶜ X = 0 := (T.k_zero).2 fun a ha hXa => mem_compl.1 ha (hin hXa)
    omega
  · -- `z` sees all five on the walk
    have hall : T.Adj z X := by
      have k0 : T.k Wᶜ z = 0 := (T.k_zero).2 fun a ha hza => mem_compl.1 ha (hin hza)
      have k1 := T.k_compl W z
      have k2 := h5 z hzW (Ne.symm e)
      have k3 : T.k W z = (W.filter (T.Adj z)).card := T.k_eq_card W z
      have hsub : W.filter (T.Adj z) ⊆ W.erase z := fun w hw => by
        obtain ⟨w1, w2⟩ := mem_filter.1 hw
        exact mem_erase.2 ⟨w2.1.symm, w1⟩
      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hzW]; omega)
      have : X ∈ W.filter (T.Adj z) := by rw [heq]; exact mem_erase.2 ⟨e, hXW⟩
      exact (mem_filter.1 this).2
    -- so `X` sees `z` and its two neighbors on the walk
    obtain ⟨u, hu⟩ := hall.tri
    obtain ⟨w, hwu, hw, -⟩ := hu.other
    have h3 : 3 ≤ T.k W X := by
      rw [T.k_eq_card, ← card_eq_three.2 ⟨z, u, w, hu.ne.2.2, hw.ne.2.2, hwu.symm, rfl⟩]
      refine card_le_card fun y hy => ?_
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [mem_filter.2 ⟨hzW, hall.symm⟩, mem_filter.2 ⟨hin hu.swap.adj, hu.rot.adj⟩,
        mem_filter.2 ⟨hin hw.swap.adj, hw.rot.adj⟩]
    have := T.k_compl W X
    omega

/-- Case `r = 2`: "beyond `A, D, F, E` are six internal vertices"; here `(D, E, F) = (s, q, p)`, and the
near side of this 4-cycle holds `b` and `c`. -/
theorem LowPair.beyond {T : SphereTri 12} (hF : T.Flag) {b c a p s q X : Fin 12}
    (L : T.LowPair b c a p s q) (hXb : X ≠ b) (hXc : X ≠ c) (hX : T.deg X = 4)
    (h5 : ∀ v, v ≠ b → v ≠ c → v ≠ X → 5 ≤ T.deg v) :
    T.Side ({a, s, p, q} ∪ {b, c} : Finset (Fin 12))ᶜ ∧
      T.facesMeet ({a, s, p, q} ∪ {b, c} : Finset (Fin 12))ᶜ 1 = 4 ∧
      ({a, s, p, q} ∪ {b, c} : Finset (Fin 12))ᶜ.card = 6 := by
  classical
  have hap := L.nap hF
  have sq := L.sq hF
  have hsq : ¬ T.Adj s q := fun h => by
    obtain ⟨h1, h2⟩ := L.of_sq hF h
    by_cases e : a = X
    · have := h5 p L.bcp.ne.2.2.symm L.bcp.ne.2.1.symm (fun e' => L.ap (e.trans e'.symm)); omega
    · have := h5 a L.bca.ne.2.2.symm L.bca.ne.2.1.symm e; omega
  have as := L.bas.rot.adj; have sp := L.bsp.rot.adj
  have pq := L.cqp.rot.adj.symm; have qa := L.caq.rot.adj.symm
  have c4 : ({a, s, p, q} : Finset (Fin 12)).card = 4 := by
    rw [card_insert_of_notMem (by simp [as.1, L.ap, qa.1.symm]), card_eq_three.2 ⟨s, p, q, sp.1, sq, pq.1, rfl⟩]
  have two : ∀ {C : Finset (Fin 12)} {v x y w : Fin 12}, C = {v, x, w, y} → T.Adj v x → T.Adj v y →
      ¬ T.Adj v w → x ≠ y → T.k C v = 2 := by
    intro C v x y w e h1 h2 h3 h4
    rw [T.k_eq_card, ← card_pair h4, e]
    congr 1; ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h'⟩
      exacts [absurd rfl h'.1, .inl rfl, absurd h' h3, .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨by simp, h1⟩, ⟨by simp, h2⟩]
  have hC : T.IsHole {a, s, p, q} := by
    refine ⟨?_, ⟨⟨a, by simp⟩, ?_⟩, fun h => ?_⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact two rfl as qa.symm hap sq
      · exact two (x := p) (w := q) (y := a) (by ext; simp; tauto) sp as.symm hsq L.ap.symm
      · exact two (x := q) (w := a) (y := s) (by ext; simp; tauto) pq sp.symm (fun h => hap h.symm) sq.symm
      · exact two (x := a) (w := s) (y := p) (by ext; simp; tauto) qa pq.symm (fun h => hsq h.symm) L.ap
    · intro D hD ⟨x, hx⟩ hcl
      have st : ∀ {u v}, v ∈ ({a, s, p, q} : Finset (Fin 12)) → T.Adj u v → u ∈ D → v ∈ D :=
        fun hv huv hu => hcl _ hu _ hv huv
      have s1 := st (by simp) as; have s2 := st (by simp) sp
      have s3 := st (by simp) pq; have s4 := st (by simp) qa
      have hx' := hD hx
      simp only [mem_insert, mem_singleton] at hx'
      refine Subset.antisymm hD fun y hy => ?_
      simp only [mem_insert, mem_singleton] at hy
      rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> tauto
    · have := T.card_face _ h; omega
  have nb : ∀ y, T.Adj b y → y = c ∨ y = a ∨ y = s ∨ y = p := fun y =>
    nbr4 L.bca L.bas L.bsp L.bcp.swap L.sc.symm L.ap
  have nc : ∀ y, T.Adj c y → y = b ∨ y = a ∨ y = q ∨ y = p := fun y =>
    nbr4 L.bca.rot.swap L.caq L.cqp L.bcp.rot L.qb.symm L.ap
  have e2 := L.bas.ne; have e3 := L.bcp.ne; have e4 := L.caq.ne
  have hd : Disjoint ({b, c} : Finset (Fin 12)) {a, s, p, q} := by
    rw [disjoint_left]
    intro x hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with e | e | e | e
    exacts [e2.1 e, e2.2.2 e, e3.2.2 e, L.qb e.symm, e4.1 e, L.sc e.symm, e3.2.1 e, e4.2.2 e]
  obtain ⟨hW, hm⟩ := hC.far (I := {b, c}) ⟨b, by simp⟩ hd (by
      intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | exact L.bca.adj | exact L.bca.adj.symm) (by
      intro x hx y hxy
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · have := nb y hxy; tauto
      · have := nc y hxy; tauto)
  have h6 : ({a, s, p, q} ∪ {b, c} : Finset (Fin 12))ᶜ.card = 6 := by
    rw [card_compl, card_union_of_disjoint hd.symm, c4, card_pair e3.1]; rfl
  exact ⟨hW, hm.trans c4, h6⟩

/-- Case `r = 2`: `b, c` are the two low vertices on `ABC`, with links `(c, a, s, p)` and
`(b, a, q, p)`. The low vertex `X` is not opposite an edge of the cycle `a s p q`, since it sees at
most one of these four vertices. -/
theorem LowPair.far_low {T : SphereTri 12} (hF : T.Flag) {b c a p s q X : Fin 12}
    (L : T.LowPair b c a p s q) (hXb : X ≠ b) (hXc : X ≠ c) (hX : T.deg X = 4)
    (h5 : ∀ v, v ≠ b → v ≠ c → v ≠ X → 5 ≤ T.deg v) :
    ¬ T.Tri X a s ∧ ¬ T.Tri X s p ∧ ¬ T.Tri X p q ∧ ¬ T.Tri X q a := by
  classical
  obtain ⟨hW, hm, h6⟩ := L.beyond hF hXb hXc hX h5
  obtain ⟨-, h1⟩ := hW.sees_one h6 (by omega) hX fun v hv hvX => by
    simp only [mem_compl, mem_union, mem_insert, mem_singleton, not_or] at hv
    exact h5 v hv.2.1 hv.2.2 hvX
  have key : ∀ {u v}, u ∈ ({a, s, p, q} : Finset (Fin 12)) → v ∈ ({a, s, p, q} : Finset (Fin 12)) →
      ¬ T.Tri X u v := by
    intro u v hu hv h
    have : 1 < T.k ({a, s, p, q} ∪ {b, c} : Finset (Fin 12))ᶜᶜ X := by
      rw [compl_compl, T.k_eq_card]
      exact one_lt_card.2 ⟨u, mem_filter.2 ⟨mem_union_left _ hu, h.adj⟩, v,
        mem_filter.2 ⟨mem_union_left _ hv, h.swap.adj⟩, h.ne.2.1⟩
    omega
  exact ⟨key (by simp) (by simp), key (by simp) (by simp), key (by simp) (by simp), key (by simp) (by simp)⟩

end SphereTri
end KeplerHand
