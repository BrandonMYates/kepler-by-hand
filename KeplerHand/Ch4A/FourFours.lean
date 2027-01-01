module

public import KeplerHand.Contracts.Ch4AText

/-! Chapter 4 (`High13.tex`), excess five without vertices of degree three.
* `seven`: "A seven on a triangulation without threes".
* `high_triangle`: "Four vertices of degree four", "A triangle of high vertices".
* `isHole_highs`: first sentence of "A pentagon of high vertices": the high graph is a five-cycle.
* `excessFiveNoThree`: the cases together. -/

@[expose] public section

namespace KeplerHand
open SphereTri
variable {T : SphereTri 13} {S C : Finset (Fin 13)}

private theorem adj_of_tri {a b c : Fin 13} (h : T.Tri a b c) : T.Adj a b ∧ T.Adj b c ∧ T.Adj a c :=
  ⟨h.adj, h.rot.adj, h.rot.rot.adj.symm⟩

/-- When every triangle is facial, two ends of an edge need only a common neighbor in `S`. -/
private theorem supp (hF : T.Flag) (h : ∀ a ∈ S, ∀ b ∈ S, T.Adj a b →
    ∃ c ∈ S, T.Adj a c ∧ T.Adj b c) : IsSupported T S := by
  intro a ha b hb hab
  obtain ⟨c, hc, h1, h2⟩ := h a ha b hb hab
  refine ⟨_, hF a b c hab h2 h1, by simp, by simp, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- All high and no low vertices, at most nine: the sum suffices for excess at least four. -/
private theorem good_all (h4 : 4 ≤ T.excess) (h1 : ∀ v, 6 ≤ T.deg v → v ∈ S)
    (h2 : ∀ v ∈ S, 5 ≤ T.deg v) (h9 : S.card ≤ 9) : T.GoodSum S := by
  have e : ∑ v ∈ S, T.deg v = T.excess + 5 * S.card := by
    have e1 : T.excess = ∑ v ∈ S, (T.deg v - 5) := by
      unfold SphereTri.excess
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
      have := mt (h1 v) hv; omega
    have e2 : ∑ v ∈ S, T.deg v = ∑ v ∈ S, ((T.deg v - 5) + 5) :=
      Finset.sum_congr rfl fun v hv => by have := h2 v hv; omega
    rw [e2, Finset.sum_add_distrib, ← e1, Finset.sum_const, smul_eq_mul, mul_comm]
  unfold SphereTri.GoodSum
  rw [e]
  exact ⟨by omega, .inl (by omega)⟩

/-- "A seven on a triangulation without threes", for excess four and five. The marked complement
leaves `P` and some of its seven neighbors, all high vertices among them. -/
theorem seven (h5 : 4 ≤ T.excess) (hF : T.Flag) (hI : T.NoIndepThree)
    (ho : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d) {P : Fin 13} (hP : T.deg P = 7) :
    ∃ S, IsSupported T S ∧ T.GoodSum S := by
  classical
  -- every other high lies on the link of `P`
  have hlink : ∀ h, 6 ≤ T.deg h → h ≠ P → T.Adj P h := by
    intro h hh hne
    by_contra hn
    have hn' : ¬ T.Adj h P := fun e => hn e.symm
    have h1 : ∀ x, ¬ T.Adj x x := fun x e => e.1 rfl
    have := hI {P, h} (by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact h1 _ | assumption)
    rw [Finset.sum_pair hne.symm] at this
    omega
  refine ⟨Finset.univ.filter fun v => 6 ≤ T.deg v ∨ (T.deg v = 5 ∧ ∃ h, 6 ≤ T.deg h ∧ T.Tri P h v),
    ?_, good_all h5 (fun v hv => by simp [hv]) (fun v hv => ?_) ?_⟩
  · refine supp hF ?_
    have hPS : 6 ≤ T.deg P := by omega
    -- a face at each edge from `P`
    have key : ∀ b, (6 ≤ T.deg b ∨ (T.deg b = 5 ∧ ∃ h, 6 ≤ T.deg h ∧ T.Tri P h b)) → T.Adj P b →
        ∃ c, (6 ≤ T.deg c ∨ (T.deg c = 5 ∧ ∃ h, 6 ≤ T.deg h ∧ T.Tri P h c)) ∧ T.Adj P c ∧
          T.Adj b c := by
      intro b hb hPb
      rcases hb with hb | ⟨-, h, hh, ht⟩
      · obtain ⟨c, hc⟩ := hPb.tri
        obtain ⟨d, hdc, hd, -⟩ := hc.other
        have fin : ∀ c, T.Tri P b c → 5 ≤ T.deg c → ∃ c, (6 ≤ T.deg c ∨ (T.deg c = 5 ∧
            ∃ h, 6 ≤ T.deg h ∧ T.Tri P h c)) ∧ T.Adj P c ∧ T.Adj b c := by
          intro c hc h
          refine ⟨c, ?_, (adj_of_tri hc).2.2, (adj_of_tri hc).2.1⟩
          rcases Nat.lt_or_ge 5 (T.deg c) with h | h'
          · exact .inl h
          · exact .inr ⟨by omega, b, hb, hc⟩
        rcases ho P b c d hc hd hdc.symm hPS hb with h | h
        · exact fin c hc h
        · exact fin d hd h
      · exact ⟨h, .inl hh, ht.adj, (adj_of_tri ht).2.1.symm⟩
    have toP : ∀ b, (6 ≤ T.deg b ∨ (T.deg b = 5 ∧ ∃ h, 6 ≤ T.deg h ∧ T.Tri P h b)) → b ≠ P →
        T.Adj P b := by
      rintro b (hb | ⟨-, h, -, ht⟩) hne
      · exact hlink b hb hne
      · exact (adj_of_tri ht).2.2
    intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    by_cases haP : a = P
    · subst haP; exact key b hb hab
    by_cases hbP : b = P
    · subst hbP
      obtain ⟨c, h1, h2, h3⟩ := key a ha hab.symm
      exact ⟨c, h1, h3, h2⟩
    · exact ⟨P, .inl hPS, (toP a ha haP).symm, (toP b hb hbP).symm⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    omega
  · -- at most `P` and its seven neighbors
    have h1 := T.k_le_deg Finset.univ P
    rw [k_eq_card, hP] at h1
    refine (Finset.card_le_card (t := insert P (Finset.univ.filter fun a => T.Adj P a)) ?_).trans
      ((Finset.card_insert_le _ _).trans (by omega))
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hne : v = P
    · exact .inl hne
    · refine .inr ⟨Finset.mem_univ _, ?_⟩
      rcases hv with hv | ⟨-, h, -, ht⟩
      · exact hlink v hv hne
      · exact (adj_of_tri ht).2.2

/-- "A high triangle and any fourth high suffice." -/
theorem high_triangle (hF : T.Flag)
    (ho : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d) {a b c d : Fin 13} (ht : T.Tri a b c) (ha : 6 ≤ T.deg a)
    (hb : 6 ≤ T.deg b) (hc : 6 ≤ T.deg c) (hd : 6 ≤ T.deg d) (da : d ≠ a) (db : d ≠ b)
    (dc : d ≠ c) : ∃ S, IsSupported T S ∧ T.GoodSum S := by
  classical
  obtain ⟨ab, bc, ac⟩ := adj_of_tri ht
  have h1 : ∀ x, ¬ T.Adj x x := fun x e => e.1 rfl
  have card4 : ({d, a, b, c} : Finset (Fin 13)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [da, db, dc]),
      Finset.card_eq_three.2 ⟨a, b, c, ab.1, ac.1, bc.1, rfl⟩]
  have sum4 : ∑ v ∈ ({d, a, b, c} : Finset (Fin 13)), T.deg v =
      T.deg d + (T.deg a + (T.deg b + T.deg c)) := by
    rw [Finset.sum_insert (by simp [da, db, dc]), Finset.sum_insert (by simp [ab.1, ac.1]),
      Finset.sum_pair bc.1]
  -- the fourth meets exactly one corner
  have one : ∀ a b c : Fin 13, T.Tri a b c → 6 ≤ T.deg a → 6 ≤ T.deg b → 6 ≤ T.deg c →
      d ≠ a → d ≠ b → d ≠ c → T.Adj d a → ¬ T.Adj d b → ¬ T.Adj d c →
      ∃ S, IsSupported T S ∧ T.GoodSum S := by
    intro a b c ht ha hb hc da db dc hda hdb hdc
    obtain ⟨ab, bc, ac⟩ := adj_of_tri ht
    obtain ⟨e, he, h5⟩ : ∃ e, T.Tri d a e ∧ 5 ≤ T.deg e := by
      obtain ⟨e, he⟩ := hda.tri
      obtain ⟨f, hfe, hf, -⟩ := he.other
      rcases ho d a e f he hf hfe.symm hd ha with h | h
      exacts [⟨e, he, h⟩, ⟨f, hf, h⟩]
    obtain ⟨-, ae, de⟩ := adj_of_tri he
    have eb : e ≠ b := by rintro rfl; exact hdb de
    have ec : e ≠ c := by rintro rfl; exact hdc de
    refine ⟨{e, d, a, b, c}, supp hF ?_, ?_⟩
    · have hdb' : ¬ T.Adj b d := fun h => hdb h.symm
      have hdc' : ¬ T.Adj c d := fun h => hdc h.symm
      intro x hx y hy hxy
      have sa := ab.symm; have sb := bc.symm; have sc := ac.symm
      have s1 := hda.symm; have s2 := ae.symm; have s3 := de.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hxy (h1 _)
        | contradiction
        | exact ⟨a, by simp, by assumption, by assumption⟩
        | exact ⟨b, by simp, by assumption, by assumption⟩
        | exact ⟨c, by simp, by assumption, by assumption⟩
        | exact ⟨d, by simp, by assumption, by assumption⟩
        | exact ⟨e, by simp, by assumption, by assumption⟩
    · have hn : e ∉ ({d, a, b, c} : Finset (Fin 13)) := by simp [de.1.symm, ae.1.symm, eb, ec]
      have c5 : ({e, d, a, b, c} : Finset (Fin 13)).card = 5 := by
        rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem (by simp [da, db, dc]),
          Finset.card_eq_three.2 ⟨a, b, c, ab.1, ac.1, bc.1, rfl⟩]
      have s5 : ∑ v ∈ ({e, d, a, b, c} : Finset (Fin 13)), T.deg v =
          T.deg e + (T.deg d + (T.deg a + (T.deg b + T.deg c))) := by
        rw [Finset.sum_insert hn, Finset.sum_insert (by simp [da, db, dc]),
          Finset.sum_insert (by simp [ab.1, ac.1]), Finset.sum_pair bc.1]
      unfold SphereTri.GoodSum
      rw [c5, s5]
      exact ⟨by omega, .inl (by omega)⟩
  -- otherwise the four vertices suffice
  have four : (T.Adj d a → T.Adj d b ∨ T.Adj d c) → (T.Adj d b → T.Adj d a ∨ T.Adj d c) →
      (T.Adj d c → T.Adj d a ∨ T.Adj d b) → ∃ S, IsSupported T S ∧ T.GoodSum S := by
    intro ka kb kc
    refine ⟨{d, a, b, c}, supp hF ?_, ?_⟩
    · have sa := ab.symm; have sb := bc.symm; have sc := ac.symm
      have side : ∀ x, (x = a ∨ x = b ∨ x = c) → T.Adj d x → ∃ z ∈ ({d, a, b, c} : Finset (Fin 13)),
          T.Adj d z ∧ T.Adj x z := by
        rintro x (rfl | rfl | rfl) h
        · rcases ka h with h | h
          exacts [⟨b, by simp, h, ab⟩, ⟨c, by simp, h, ac⟩]
        · rcases kb h with h | h
          exacts [⟨a, by simp, h, sa⟩, ⟨c, by simp, h, bc⟩]
        · rcases kc h with h | h
          exacts [⟨a, by simp, h, sc⟩, ⟨b, by simp, h, sb⟩]
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact absurd hxy (h1 _)
        · exact side y (by simpa using hy) hxy
      · rcases hy with rfl | hy
        · obtain ⟨z, h1, h2, h3⟩ := side x (by simpa using hx) hxy.symm
          exact ⟨z, h1, h3, h2⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first
            | exact absurd hxy (h1 _)
            | exact ⟨a, by simp, by assumption, by assumption⟩
            | exact ⟨b, by simp, by assumption, by assumption⟩
            | exact ⟨c, by simp, by assumption, by assumption⟩
    · unfold SphereTri.GoodSum
      rw [card4, sum4]
      exact ⟨by omega, .inl (by omega)⟩
  by_cases h1 : T.Adj d a <;> by_cases h2 : T.Adj d b <;> by_cases h3 : T.Adj d c
  all_goals first
    | exact one a b c ht ha hb hc da db dc h1 h2 h3
    | exact one b c a ht.rot hb hc ha db dc da h2 h3 h1
    | exact one c a b ht.rot.rot hc ha hb dc da db h3 h1 h2
    | exact four (by tauto) (by tauto) (by tauto)

/-- "The remaining high graph is triangle-free with no independent triple, hence a five-cycle (every
degree and complementary degree is at most two)." -/
theorem isHole_highs (hF : T.Flag) (hI : T.NoIndepThree) (hC : ∀ v ∈ C, T.deg v = 6)
    (h5 : C.card = 5) (hT : ∀ a b c, a ∈ C → b ∈ C → c ∈ C → ¬ T.Tri a b c) : T.IsHole C := by
  classical
  have h1 : ∀ x, ¬ T.Adj x x := fun x e => e.1 rfl
  have free : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, T.Adj a b → T.Adj b c → ¬ T.Adj a c :=
    fun a ha b hb c hc h1 h2 h3 => hT a b c ha hb hc (hF a b c h1 h2 h3)
  have ind : ∀ I ⊆ C, (∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b) → I.card ≤ 2 := by
    intro I hIC h
    have := hI I h
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun v hv => by rw [hC v (hIC hv)]] at this
    simpa using this
  have two : ∀ v ∈ C, T.k C v = 2 := by
    intro v hv
    rw [k_eq_card]
    have n1 := ind (C.filter fun a => T.Adj v a) (Finset.filter_subset _ _) (by
      intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      exact free v hv a ha.1 b hb.1 ha.2 hab hb.2)
    -- the others are pairwise adjacent
    have n2 : ((C.erase v).filter fun a => ¬ T.Adj v a).card ≤ 2 := by
      by_contra h
      push Not at h
      obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := Finset.two_lt_card_iff.1 h
      have adj : ∀ a b, a ∈ (C.erase v).filter (fun a => ¬ T.Adj v a) →
          b ∈ (C.erase v).filter (fun a => ¬ T.Adj v a) → a ≠ b → T.Adj a b := by
        intro a b ha hb hab
        rw [Finset.mem_filter, Finset.mem_erase] at ha hb
        by_contra hn
        have hn' : ¬ T.Adj b a := fun h => hn h.symm
        have ha' : ¬ T.Adj a v := fun h => ha.2 h.symm
        have hb' : ¬ T.Adj b v := fun h => hb.2 h.symm
        have := ind {v, a, b} (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [hv, ha.1.2, hb.1.2]) (by
          intro x hx y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have := ha.2; have := hb.2
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact h1 _ | assumption)
        rw [Finset.card_eq_three.2 ⟨v, a, b, ha.1.1.symm, hb.1.1.symm, hab, rfl⟩] at this
        omega
      have mem : ∀ a, a ∈ (C.erase v).filter (fun a => ¬ T.Adj v a) → a ∈ C := fun a ha =>
        Finset.mem_of_mem_erase (Finset.mem_filter.1 ha).1
      exact free x (mem x hx) y (mem y hy) z (mem z hz) (adj x y hx hy xy) (adj y z hy hz yz)
        (adj x z hx hz xz)
    have e : (C.erase v).filter (fun a => T.Adj v a) = C.filter fun a => T.Adj v a := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2⟩⟩
    have n3 := Finset.card_filter_add_card_filter_not (s := C.erase v) (fun a => T.Adj v a)
    rw [e, Finset.card_erase_of_mem hv, h5] at n3
    omega
  -- a closed part has a vertex and its two neighbors
  have three : ∀ D ⊆ C, D.Nonempty → (∀ a ∈ D, ∀ b ∈ C, T.Adj a b → b ∈ D) → 3 ≤ D.card := by
    rintro D hD ⟨v, hv⟩ hcl
    have h2 := two v (hD hv)
    rw [k_eq_card] at h2
    have hsub : insert v (C.filter fun a => T.Adj v a) ⊆ D := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_filter] at hx
      rcases hx with rfl | hx
      exacts [hv, hcl v hv x hx.1 hx.2]
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h1]), h2] at this
    exact this
  refine ⟨two, ⟨Finset.card_pos.1 (by omega), fun D hD hne hcl => ?_⟩, fun h => ?_⟩
  · by_contra hDC
    have h' : (C \ D).Nonempty := by
      rw [Finset.sdiff_nonempty]; exact fun h => hDC (Finset.Subset.antisymm hD h)
    have a1 := three D hD hne hcl
    have a2 := three (C \ D) Finset.sdiff_subset h' (by
      intro a ha b hb hab
      rw [Finset.mem_sdiff] at ha ⊢
      exact ⟨hb, fun h => ha.2 (hcl b h a ha.1 hab.symm)⟩)
    have := Finset.card_sdiff_add_card_eq_card hD
    omega
  · have := T.card_face C h; omega

/-- `H = 5` without vertices of degree three and without a high edge with two low opposites. -/
theorem excessFiveNoThree (hflag : ExcessFiveFlag) (hpent : PentagonGood) :
    ExcessFiveNoThree := by
  classical
  intro T h5 h3 hs h7 hI ho
  have hF := hflag T h5 h3 hs h7
  by_cases hP : ∃ P, T.deg P = 7
  · obtain ⟨P, hP⟩ := hP
    exact seven (by omega) hF hI ho hP
  push Not at hP
  have h6 : ∀ v, T.deg v ≤ 6 := fun v => by have := hs v; have := hP v; omega
  set C := Finset.univ.filter fun v => T.deg v = 6 with hC
  have mem : ∀ v, v ∈ C ↔ T.deg v = 6 := fun v => by simp [hC]
  have card : C.card = 5 := by
    rw [← h5, hC, Finset.card_filter]
    unfold SphereTri.excess
    refine Finset.sum_congr rfl fun v _ => ?_
    have := h6 v
    split_ifs <;> omega
  by_cases hT : ∃ a b c, a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ T.Tri a b c
  · obtain ⟨a, b, c, ha, hb, hc, ht⟩ := hT
    obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, b, c} : Finset (Fin 13))) (t := C) (by rw [T.card_face _ ht, card]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd'
    rw [mem] at ha hb hc hd
    exact high_triangle hF ho ht ha.ge hb.ge hc.ge hd.ge hd'.1 hd'.2.1 hd'.2.2
  · push Not at hT
    refine hpent T C h5 (fun v => ⟨?_, h6 v⟩) hF mem card
      (isHole_highs hF hI (fun v hv => (mem v).1 hv) card fun a b c ha hb hc => hT a b c ha hb hc)
      (fun a b c ha hb hc => hT a b c ha hb hc) ho
    have := T.three_le_deg v
    have := h3 v
    omega

end KeplerHand
