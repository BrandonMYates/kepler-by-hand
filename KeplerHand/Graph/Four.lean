module

public import KeplerHand.Graph.Ring

/-! Chapter 2, Appendix A, four units of excess: the last case. A degree-five vertex cannot have
four neighbors of degree six when every chordless four-cycle through it has a singleton side.
The outside ring is an octagon without interior vertices; its two ears are removed, and the hexagon
that remains has at most one ear. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.SphereTri
variable {n : ℕ} {T : SphereTri n} {S : Finset (Fin n)} {a b c e u v : Fin n}

/-- The two neighbors of an ear. -/
theorem ear_form (hw : T.w S u = 1) (h : T.k S u = 2) : ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧
    T.Adj u b ∧ T.Adj u c ∧ {u, b, c} ∈ T.faces ∧ (∀ d ∈ S, T.Adj u d → d = b ∨ d = c) ∧
    T.s S u b = 1 ∧ T.s S u c = 1 := by
  classical
  have hq := T.k_eq S u
  have hq1 : T.q S u = 1 := by omega
  have hp : 0 < T.q S u := by omega
  rw [q_def] at hp
  obtain ⟨f, hf⟩ := Finset.card_pos.1 hp
  obtain ⟨hf, hu, hS⟩ := Finset.mem_filter.1 hf
  obtain ⟨b, c, hub, huc, hbc, rfl⟩ := Ch2.face_form T hf hu
  have hb : b ∈ S := hS b (by simp) hub.symm
  have hc : c ∈ S := hS c (by simp) huc.symm
  have ab : T.Adj u b := ⟨hub, _, hf, by simp, by simp⟩
  have ac : T.Adj u c := ⟨huc, _, hf, by simp, by simp⟩
  have hf' : ({u, c, b} : Finset (Fin n)) ∈ T.faces := by rwa [Finset.pair_comm c b]
  have s1 := s_pos hb hc hf
  have s2 := s_pos hc hb hf'
  have e1 := T.q_erase (S := S) (u := u) (v := b) hub.symm
  have e2 := T.q_erase (S := S) (u := u) (v := c) huc.symm
  refine ⟨b, hb, c, hc, hbc, ab, ac, hf, fun d hd hud => ?_, by omega, by omega⟩
  rw [k_eq_card] at h
  have := Finset.eq_of_subset_of_card_le (s := {b, c}) (t := S.filter (T.Adj u)) (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [*]) (by rw [h, Finset.card_pair hbc])
  have hd' : d ∈ S.filter (T.Adj u) := Finset.mem_filter.2 ⟨hd, hud⟩
  rw [← this] at hd'; simpa using hd'

theorem s_zero (h : ¬ T.Adj u v) (hne : u ≠ v) : T.s S u v = 0 := by
  rw [s, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun f hf h' => h ⟨hne, f, hf, h'.1, h'.2.1⟩

theorem k_erase_of_not (h : ¬ T.Adj u v) : T.k (S.erase v) u = T.k S u := by
  classical
  rw [k_eq_card, k_eq_card, Finset.filter_erase, Finset.erase_eq_of_notMem]
  exact fun h' => h (Finset.mem_filter.1 h').2

open Classical in
/-- Removing an ear keeps every other vertex in one arc. -/
theorem w_erase_ear (hu : u ∈ S) (hw : T.w S u = 1) (h : T.k S u = 2) (hb : b ∈ S) (hbu : b ≠ u) :
    T.w (S.erase u) b = T.w S b ∧
      T.q S b = T.q (S.erase u) b + (if T.Adj u b then 1 else 0) := by
  have h1 := T.q_erase (S := S) (u := b) (v := u) hbu.symm
  have h2 := T.k_eq S b
  have h3 := T.k_eq (S.erase u) b
  by_cases hab : T.Adj u b
  · obtain ⟨c, _, d, _, _, _, _, _, hall, s1, s2⟩ := ear_form hw h
    have h4 := k_erase hab.symm hu
    have h5 : T.s S b u = 1 := by
      rw [s_symm hb hu]; rcases hall b hb hab with rfl | rfl <;> assumption
    rw [ite_eq_left hab]; omega
  · have h4 := k_erase_of_not (S := S) (fun h => hab h.symm)
    have h5 := s_zero (S := S) (fun h => hab h.symm) hbu
    rw [ite_eq_right hab]; omega

theorem chi_erase_ear (hu : u ∈ S) (hw : T.w S u = 1) (h : T.k S u = 2) :
    T.chi (S.erase u) = T.chi S := by
  classical
  have x1 := T.x_eq S
  have x2 := T.x_eq (S.erase u)
  have p1 := T.phi_eq S
  have p2 := T.phi_eq (S.erase u)
  have hc := Finset.card_erase_add_one hu
  have hq := T.k_eq S u
  rw [← Finset.add_sum_erase _ _ hu] at x1 p1
  have e1 : ∑ b ∈ S.erase u, T.w (S.erase u) b = ∑ b ∈ S.erase u, T.w S b :=
    Finset.sum_congr rfl fun b hb =>
      (w_erase_ear hu hw h (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)).1
  have e2 : ∑ b ∈ S.erase u, T.q S b = ∑ b ∈ S.erase u, T.q (S.erase u) b + T.k S u := by
    rw [Finset.sum_congr rfl fun b hb =>
      (w_erase_ear hu hw h (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)).2,
      Finset.sum_add_distrib, ← Finset.card_filter, k_eq_card, Finset.filter_erase,
      Finset.erase_eq_of_notMem (s := S.filter (T.Adj u))
        (fun h' => (Finset.mem_filter.1 h').2.1 rfl)]
  unfold chi; omega

theorem conn_erase_ear (hc : T.Conn S) (hu : u ∈ S) (hw : T.w S u = 1) (h : T.k S u = 2) :
    T.Conn (S.erase u) := by
  classical
  obtain ⟨b, hb, c, hc', hbc, ub, uc, hf, hall, _⟩ := ear_form hw h
  have abc : T.Adj b c := ⟨hbc, _, hf, by simp, by simp⟩
  have hb' : b ∈ S.erase u := Finset.mem_erase.2 ⟨ub.1.symm, hb⟩
  have hc'' : c ∈ S.erase u := Finset.mem_erase.2 ⟨uc.1.symm, hc'⟩
  refine ⟨⟨b, hb'⟩, fun C hC hne hcl => ?_⟩
  by_cases hbC : b ∈ C
  · have hcC := hcl b hbC c hc'' abc
    have := hc.2 (insert u C) (Finset.insert_subset hu (hC.trans (Finset.erase_subset _ _)))
      (Finset.insert_nonempty _ _) (by
        intro x hx y hy hxy
        by_cases hyu : y = u
        · rw [hyu]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rcases hall y hy hxy with rfl | rfl <;> exact Finset.mem_insert_of_mem (by assumption)
        · exact Finset.mem_insert_of_mem (hcl x hx y (Finset.mem_erase.2 ⟨hyu, hy⟩) hxy))
    rw [← this, Finset.erase_insert]
    exact fun h => Finset.notMem_erase _ _ (hC h)
  · have hcC : c ∉ C := fun h => hbC (hcl c h b hb' abc.symm)
    have := hc.2 C (hC.trans (Finset.erase_subset _ _)) hne (by
      intro x hx y hy hxy
      by_cases hyu : y = u
      · subst hyu
        rcases hall x (Finset.mem_of_mem_erase (hC hx)) hxy.symm with rfl | rfl
        · exact absurd hx hbC
        · exact absurd hx hcC
      · exact hcl x hx y (Finset.mem_erase.2 ⟨hyu, hy⟩) hxy)
    rw [← this] at hu
    exact absurd (hC hu) (Finset.notMem_erase _ _)

/-- an edge lies on two faces only -/
theorem no_three (h : T.Adj u v) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f1 : {u, v, a} ∈ T.faces) (f2 : {u, v, b} ∈ T.faces) (f3 : {u, v, c} ∈ T.faces) : False := by
  obtain ⟨z, z', _, _, _, _, _, _, _, _, hz⟩ := thirds h
  have g1 := hz a f1
  have g2 := hz b f2
  have g3 := hz c f3
  omega

/-- If the outside face on `ub` meets the link in a vertex `r` with other than two outside
neighbors, then `u` or `b` sees only `r` on the link. -/
theorem Good.nb_one {r : Fin n} (h : T.Good a) (hu : u ∈ T.out a) (hb : b ∈ T.out a)
    (hwu : T.w (T.star a) u = 1) (hwb : T.w (T.star a) b = 1) (hr : T.Adj a r)
    (hf : {u, b, r} ∈ T.faces) (hub : u ≠ b) (hk : T.k (T.out a) r ≠ 2)
    (hu2 : 2 ≤ T.k (T.star a) u) : T.k (T.star a) b ≤ 1 := by
  classical
  by_contra hb2
  have hrs : r ∈ T.star a := mem_N.2 (.inr hr)
  have ru : r ≠ u := fun e => (mem_E.1 hu).2 (e ▸ hr)
  have rb : r ≠ b := fun e => (mem_E.1 hb).2 (e ▸ hr)
  have hwr : T.w (T.out a) r = 1 := by
    unfold out; rw [w_compl]
    have := h.member hr; have := T.k_eq (T.star a) r; omega
  have key : ∀ u b, u ∈ T.out a → b ∈ T.out a → T.w (T.star a) u = 1 → r ≠ u →
      2 ≤ T.k (T.star a) u → {r, u, b} ∈ T.faces → T.s (T.out a) r u = 1 := by
    intro u b hu hb hwu ru hu2 hf
    have hru : T.Adj r u := ⟨ru, _, hf, by simp, by simp⟩
    have h1 : 1 ≤ T.s (T.out a) r u := s_pos hu hb hf
    have h2 : T.s (T.star a) u r ≠ 0 := fun h0 => by
      have := k_of_s_zero hwu hru.symm hrs h0; omega
    have h3 : T.s (T.out a) r u + T.s (T.star a) u r ≤ 2 := by
      rw [← two_at hru]
      unfold s
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun f hf => ?_
        simp only [Finset.mem_union, Finset.mem_filter] at hf ⊢; tauto
      · rw [Finset.disjoint_left]
        intro f hf hf'
        obtain ⟨f1, f2, f3, f4⟩ := Finset.mem_filter.1 hf
        obtain ⟨_, _, _, f5⟩ := Finset.mem_filter.1 hf'
        obtain ⟨x, y, h1, h2, h3, rfl⟩ := Ch2.face_form T f1 f2
        have hx := f4 x (by simp) h1.symm
        have hy := f4 y (by simp) h2.symm
        by_cases hxu : x = u
        · exact (Finset.mem_compl.1 hy) (f5 y (by simp) (fun e => h3 (hxu.trans e.symm)))
        · exact (Finset.mem_compl.1 hx) (f5 x (by simp) hxu)
    omega
  have f1 : ({r, u, b} : Finset (Fin n)) ∈ T.faces := by convert hf using 1; ext; simp; tauto
  have f2 : ({r, b, u} : Finset (Fin n)) ∈ T.faces := by convert hf using 1; ext; simp; tauto
  exact hk (k_of_s_one hwr hu hb f1 hub ⟨ru, _, f1, by simp, by simp⟩ ⟨rb, _, f2, by simp, by simp⟩
    (key u b hu hb hwu ru hu2 f1) (key b u hb hu hwb rb (by omega) f2))

/-- **Degree five with four high neighbors.** -/
theorem Good.not_four_high (hE : EulerSides) (hn : n = 14) (h : T.Good a) (ha : T.deg a = 5)
    {x : Fin n} (hx : T.Adj a x) (h6 : ∀ u, T.Adj a u → u ≠ x → T.deg u = 6)
    (h5 : ∀ e ∈ T.out a, T.deg e ≤ 5)
    (hlow : T.deg x = 4 → ∀ e ∈ T.out a, ∀ f ∈ T.out a, T.deg e = 4 → T.deg f = 4 → e = f) : False := by
  classical
  have hEc := card_E (T := T) (a := a)
  have h2 : 2 ≤ (T.out a).card := by omega
  have hrc := h.ring_card hE h2
  have hsum : ∑ v ∈ T.lk a, T.deg v = T.deg x + 24 := by
    rw [← Finset.add_sum_erase _ _ (mem_R.2 hx), Finset.sum_congr rfl fun v hv =>
      h6 v (mem_R.1 (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv), Finset.sum_const,
      Finset.card_erase_of_mem (mem_R.2 hx), card_R, ha]; rfl
  have hle : (T.ring a).card ≤ (T.out a).card := Finset.card_filter_le _ _
  have hx4 : T.deg x = 4 := by have := h.four x; omega
  replace hlow := hlow hx4
  have hreq : T.ring a = T.out a :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hS := h.side hE (Finset.card_pos.1 (by omega))
  have hw : ∀ u ∈ T.out a, T.w (T.out a) u = 1 := fun u hu => h.w_ring hE h2 (hreq ▸ hu)
  have hw' : ∀ u ∈ T.out a, T.w (T.star a) u = 1 := fun u hu => by
    have := hw u hu; unfold out at this; rwa [w_compl] at this
  have hpos : ∀ u ∈ T.out a, 1 ≤ T.k (T.star a) u := fun u hu =>
    (Finset.mem_filter.1 (hreq ▸ hu : u ∈ T.ring a)).2
  have only : ∀ y, T.Adj y a → T.deg y = 4 → y = x := fun y hy h4 => by
    by_contra hne; have := h6 y hy.symm hne; omega
  have hnb := fun e (he : e ∈ T.out a) => h.nbrs' (fun y z hy hz h4 h4' =>
    (only y hy h4).trans (only z hz h4').symm) he
  have hx3 : ∀ e ∈ T.out a, 3 ≤ T.k (T.star a) e → T.Adj x e := fun e he h3 => by
    obtain ⟨y, y4, ya, ye⟩ := (hnb e he).2 h3; rwa [only y ya y4] at ye
  have hone : ∀ e ∈ T.out a, ∀ f ∈ T.out a, T.Adj x e → T.Adj x f → e = f :=
    fun e he f hf => h.one_out hx4 hx.symm he hf
  -- every ring vertex has two neighbors on the ring
  have hk2 : ∀ u ∈ T.out a, 2 ≤ T.k (T.out a) u := by
    intro u hu
    by_contra hlt
    have h1 := T.deg_split a u
    have h3 := h.four u
    have h4 := (hnb u hu).1
    have hxu := hx3 u hu (by omega)
    have hwu := T.k_eq (T.out a) u
    rw [hw u hu] at hwu
    obtain ⟨f, hf, huf⟩ := T.k_pos.1 (by omega : 0 < T.k (T.out a) u)
    have hon : ∀ z ∈ T.out a, T.Adj u z → z = f := by
      have : T.k (T.out a) u ≤ 1 := by omega
      rw [k_eq_card, Finset.card_le_one] at this
      exact fun z hz huz => this z (Finset.mem_filter.2 ⟨hz, huz⟩) f (Finset.mem_filter.2 ⟨hf, huf⟩)
    obtain ⟨p, r, hpr, pu, pf, ru, rf, f1, f2, _, _⟩ := thirds huf
    have third : ∀ p, p ≠ u → p ≠ f → {u, f, p} ∈ T.faces →
        T.Adj a p ∧ T.Adj u p ∧ T.Adj f p := by
      intro p pu pf f1
      have up : T.Adj u p := ⟨pu.symm, _, f1, by simp, by simp⟩
      refine ⟨?_, up, ⟨pf.symm, _, f1, by simp, by simp⟩⟩
      by_contra hap
      by_cases hpa : p = a
      · subst hpa; exact (mem_E.1 hu).2 up.symm
      · exact pf (hon p (mem_E.2 ⟨hpa, hap⟩) up)
    obtain ⟨p1, p2, p3⟩ := third p pu pf f1
    obtain ⟨r1, r2, r3⟩ := third r ru rf f2
    obtain ⟨fa, haf⟩ := mem_E.1 hf
    obtain ⟨ua, hau⟩ := mem_E.1 hu
    by_cases hadj : T.Adj p r
    · exact no_three hadj ua.symm fa.symm huf.1 (h.tri p r a hadj r1.symm p1.symm)
        (h.tri p r u hadj r2.symm p2.symm) (h.tri p r f hadj r3.symm p3.symm)
    · obtain ⟨y, y4, ya, _, _, yf⟩ := h.sq p r f p1 r1 p3 r3 hpr fa hadj fun h => haf h.symm
      rw [only y ya y4] at yf
      exact huf.1 (hone u hu f hf hxu yf)
  -- the two ears: the merger and the other vertex of degree four
  have ear : ∀ u ∈ T.out a, T.k (T.out a) u = 2 → 2 ≤ T.k (T.star a) u ∧
      (T.deg u = 4 ∨ T.Adj x u) := by
    intro u hu hk
    have h1 := T.deg_split a u
    have h3 := h.four u
    refine ⟨by omega, ?_⟩
    by_cases h4 : 3 ≤ T.k (T.star a) u
    · exact .inr (hx3 u hu h4)
    · left; omega
  obtain ⟨u, hu, v, hv, huv, ku, kv⟩ := two_ears (hS.chi hE) hw hk2
  have hapart := ears_apart hS.1 (by omega) hw hu hv ku kv
  -- neighbors of an ear have four neighbors on the ring
  have four : ∀ u ∈ T.out a, T.k (T.out a) u = 2 → ∀ b ∈ T.out a, T.Adj u b →
      T.k (T.star a) b = 1 := by
    intro u hu ku b hb hub
    obtain ⟨c, _, d, _, _, _, _, _, hall, s1, s2⟩ := ear_form (hw u hu) ku
    have hs : T.s (T.out a) u b = 1 := by rcases hall b hb hub with rfl | rfl <;> assumption
    obtain ⟨p, r, hpr, pu, pb, ru, rb, f1, f2, _, _⟩ := thirds hub
    have hout : ∃ r, r ∉ T.out a ∧ r ≠ u ∧ {u, b, r} ∈ T.faces := by
      by_contra hcon
      push Not at hcon
      have hp : p ∈ T.out a := by by_contra h'; exact hcon p h' pu f1
      have hr : r ∈ T.out a := by by_contra h'; exact hcon r h' ru f2
      have : ({{u, b, p}, {u, b, r}} : Finset (Finset (Fin n))).card ≤ T.s (T.out a) u b := by
        apply Finset.card_le_card
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl <;> refine Finset.mem_filter.2 ⟨by assumption, by simp, by simp, ?_⟩ <;>
          intro z hz hzu <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hz <;>
          rcases hz with rfl | rfl | rfl <;> first | assumption
      rw [Finset.card_pair, hs] at this
      · omega
      · intro e
        have : p ∈ ({u, b, r} : Finset (Fin n)) := by rw [← e]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    obtain ⟨r, hr, ru, f⟩ := hout
    have aur : T.Adj u r := ⟨ru.symm, _, f, by simp, by simp⟩
    have hrb : r ≠ b := fun e => hr (e ▸ hb)
    have abr : T.Adj b r := ⟨hrb.symm, _, f, by simp, by simp⟩
    have har : T.Adj a r := by
      by_contra har
      apply hr; rw [mem_E]; refine ⟨?_, har⟩
      rintro rfl; exact (mem_E.1 hu).2 aur.symm
    have hrx : r ≠ x := by rintro rfl; exact hub.1 (hone u hu b hb aur.symm abr.symm)
    have hr6 := h6 r har hrx
    have hr3 : T.k (T.out a) r = 3 := by
      have := T.deg_split a r; have := (h.member har).1; omega
    have := h.nb_one hu hb (hw' u hu) (hw' b hb) har f hub.1 (by omega) (ear u hu ku).1
    have := hpos b hb
    omega
  -- remove both ears
  have hu5 := h5 u hu
  set S₁ := (T.out a).erase u with hS₁
  have hv1 : v ∈ S₁ := Finset.mem_erase.2 ⟨huv.symm, hv⟩
  have kv1 : T.k S₁ v = 2 := by rw [hS₁, k_erase_of_not fun h => hapart h.symm, kv]
  have w1 : ∀ b ∈ S₁, T.w S₁ b = 1 := fun b hb => by
    have hb' := Finset.mem_of_mem_erase hb
    exact (w_erase_ear hu (hw u hu) ku hb' (Finset.ne_of_mem_erase hb)).1.trans (hw b hb')
  have χ1 : T.chi S₁ = 2 := (chi_erase_ear hu (hw u hu) ku).trans (hS.chi hE)
  have c1 : T.Conn S₁ := conn_erase_ear hS.1 hu (hw u hu) ku
  set S₂ := S₁.erase v with hS₂
  have w2 : ∀ b ∈ S₂, T.w S₂ b = 1 := fun b hb => by
    have hb' := Finset.mem_of_mem_erase hb
    exact (w_erase_ear hv1 (w1 v hv1) kv1 hb' (Finset.ne_of_mem_erase hb)).1.trans (w1 b hb')
  have χ2 : T.chi S₂ = 2 := (chi_erase_ear hv1 (w1 v hv1) kv1).trans χ1
  have c2 : T.Conn S₂ := conn_erase_ear c1 hv1 (w1 v hv1) kv1
  have hcard : 4 ≤ S₂.card := by
    rw [hS₂, Finset.card_erase_of_mem hv1, hS₁, Finset.card_erase_of_mem hu]; omega
  have mem2 : ∀ b ∈ S₂, b ∈ T.out a ∧ b ≠ u ∧ b ≠ v := fun b hb =>
    ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb),
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb), Finset.ne_of_mem_erase hb⟩
  -- the ears are the merger and the vertex of degree four, so the others have degree five
  have low : ∀ b ∈ S₂, T.deg b = 5 ∧ T.k (T.star a) b ≤ 2 := by
    intro b hb
    obtain ⟨hbo, hbu, hbv⟩ := mem2 b hb
    have hd := h.four b
    have hd5 := h5 b hbo
    have h3 := hx3 b hbo
    rcases (ear u hu ku).2 with a1 | a1 <;> rcases (ear v hv kv).2 with a2 | a2
    · exact absurd (hlow u hu v hv a1 a2) huv
    · refine ⟨?_, ?_⟩
      · by_contra h'; exact hbu (hlow b hbo u hu (by omega) a1)
      · by_contra h'; exact hbv (hone b hbo v hv (h3 (by omega)) a2)
    · refine ⟨?_, ?_⟩
      · by_contra h'; exact hbv (hlow b hbo v hv (by omega) a2)
      · by_contra h'; exact hbu (hone b hbo u hu (h3 (by omega)) a1)
    · exact absurd (hone u hu v hv a1 a2) huv
  have k2 : ∀ b ∈ S₂, 2 ≤ T.k S₂ b ∧ (T.k S₂ b = 2 → T.Adj u b) := by
    intro b hb
    obtain ⟨hbo, hbu, hbv⟩ := mem2 b hb
    obtain ⟨d5, l2⟩ := low b hb
    have h1 := T.deg_split a b
    have hbv1 : v ∈ S₁ := hv1
    have e1 : T.k (T.out a) b = T.k S₁ b + if T.Adj u b then 1 else 0 := by
      by_cases hub : T.Adj u b
      · rw [ite_eq_left hub]; exact k_erase hub.symm hu
      · rw [ite_eq_right hub, hS₁, k_erase_of_not fun h => hub h.symm, Nat.add_zero]
    have e2 : T.k S₁ b = T.k S₂ b + if T.Adj v b then 1 else 0 := by
      by_cases hub : T.Adj v b
      · rw [ite_eq_left hub]; exact k_erase hub.symm hv1
      · rw [ite_eq_right hub, hS₂, k_erase_of_not fun h => hub h.symm, Nat.add_zero]
    by_cases hub : T.Adj u b
    · have := four u hu ku b hbo hub
      rw [ite_eq_left hub] at e1
      refine ⟨?_, fun _ => hub⟩
      split_ifs at e2 <;> omega
    · rw [ite_eq_right hub] at e1
      by_cases hvb : T.Adj v b
      · have := four v hv kv b hbo hvb
        rw [ite_eq_left hvb] at e2; omega
      · rw [ite_eq_right hvb] at e2; omega
  obtain ⟨b, hb, c, hc, hbc, kb, kc⟩ := two_ears χ2 w2 fun b hb => (k2 b hb).1
  have hn := ears_apart c2 hcard w2 hb hc kb kc
  -- both are neighbors of `u`, hence joined
  obtain ⟨p, _, r, _, _, _, _, f, hall, _⟩ := ear_form (hw u hu) ku
  have b1 := hall b (mem2 b hb).1 ((k2 b hb).2 kb)
  have b2 := hall c (mem2 c hc).1 ((k2 c hc).2 kc)
  apply hn
  refine ⟨hbc, _, f, ?_, ?_⟩
  · rcases b1 with rfl | rfl <;> simp
  · rcases b2 with rfl | rfl <;> simp

end KeplerHand.SphereTri
