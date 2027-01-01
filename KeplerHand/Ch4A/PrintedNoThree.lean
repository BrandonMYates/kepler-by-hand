module

public import KeplerHand.Ch4A.FourFours
public import KeplerHand.Ch4A.Pentagon
public import KeplerHand.Contracts.Numerics

/-! Section 4, "A seven on a triangulation without threes" and "Four vertices of degree four": the
sets of the text and the printed lower bounds for `Z(S)`. -/

@[expose] public section

open Finset
namespace KeplerHand
open SphereTri
variable {T : SphereTri 13} {S C : Finset (Fin 13)}

theorem Y6_pos (hA : AstarBounds) (hP : PiBounds) : 0 < Y 6 := by
  unfold Y; push_cast; linarith [hA.1, hP.2]
theorem Y5_neg (hA : AstarBounds) (hP : PiBounds) : Y 5 < 0 := by
  unfold Y; push_cast; linarith [hA.2, hP.1]

theorem Zsum_eq (T : SphereTri 13) (S : Finset (Fin 13)) :
    Zsum T S = ((∑ v ∈ S, T.deg v : ℕ) - 5 * S.card : ℝ) * Y 6 +
      (6 * S.card - (∑ v ∈ S, T.deg v : ℕ) : ℝ) * Y 5 := by
  have : Zsum T S = (∑ v ∈ S, T.deg v : ℕ) * Astar - S.card * (2 * Real.pi) := by
    unfold Zsum Y
    rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]; push_cast; rfl
  rw [this]; unfold Y; push_cast; ring

/-- `Z(S) ≥ 4 Y₆ + j Y₅` from the degree sum -/
theorem Zsum_ge (hA : AstarBounds) (hP : PiBounds) (j : ℕ) (h1 : 5 * S.card + 4 ≤ ∑ v ∈ S, T.deg v)
    (h2 : 6 * S.card ≤ ∑ v ∈ S, T.deg v + j) : 4 * Y 6 + j * Y 5 ≤ Zsum T S := by
  rw [Zsum_eq]
  have h1' : (5 * S.card + 4 : ℝ) ≤ (∑ v ∈ S, T.deg v : ℕ) := by exact_mod_cast h1
  have h2' : (6 * S.card : ℝ) ≤ (∑ v ∈ S, T.deg v : ℕ) + j := by exact_mod_cast h2
  have := Y6_pos hA hP; have := Y5_neg hA hP
  nlinarith

/-- **A seven on a triangulation without threes.** All highs, with at most two ordinary neighbors of `P`,
one for each high isolated among the highs on the link of `P`. "Every edge of `S` now lies on a face of
`S` at `P` and `Z(S) ≥ 4Y₆ + 2Y₅`", for `H = 4` and `H = 5`. -/
theorem seven_printed (hA : AstarBounds) (hPi : PiBounds) (h5 : T.excess = 4 ∨ T.excess = 5)
    (hF : T.Flag) (hI : T.NoIndepThree)
    (ho : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d) {P : Fin 13} (hP : T.deg P = 7) :
    (∀ h, 6 ≤ T.deg h → h ≠ P → T.Adj P h) ∧
    ∃ A : Finset (Fin 13), A.card ≤ 2 ∧ (∀ a ∈ A, T.deg a = 5 ∧ T.Adj P a) ∧
      (∀ h, 6 ≤ T.deg h → h ≠ P → (∀ h', 6 ≤ T.deg h' → h' ≠ P → ¬ T.Adj h h') → ∃ a ∈ A, T.Tri P h a) ∧
      (∀ a ∈ (univ.filter fun v => 6 ≤ T.deg v) ∪ A, ∀ b ∈ (univ.filter fun v => 6 ≤ T.deg v) ∪ A,
        T.Adj a b → ∃ f ∈ T.faces, P ∈ f ∧ a ∈ f ∧ b ∈ f ∧ f ⊆ (univ.filter fun v => 6 ≤ T.deg v) ∪ A) ∧
      4 * Y 6 + 2 * Y 5 ≤ Zsum T ((univ.filter fun v => 6 ≤ T.deg v) ∪ A) := by
  classical
  have h1 : ∀ x, ¬ T.Adj x x := fun x e => e.1 rfl
  have hlink : ∀ h, 6 ≤ T.deg h → h ≠ P → T.Adj P h := by
    intro h hh hne
    by_contra hn
    have hn' : ¬ T.Adj h P := fun e => hn e.symm
    have := hI {P, h} (by
      intro a ha b hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact h1 _ | assumption)
    rw [sum_pair hne.symm] at this
    omega
  refine ⟨hlink, ?_⟩
  set B := univ.filter fun h => 6 ≤ T.deg h ∧ h ≠ P ∧ ∀ h', 6 ≤ T.deg h' → h' ≠ P → ¬ T.Adj h h' with hB
  have mB : ∀ h, h ∈ B ↔ 6 ≤ T.deg h ∧ h ≠ P ∧ ∀ h', 6 ≤ T.deg h' → h' ≠ P → ¬ T.Adj h h' :=
    fun h => by simp [hB]
  -- an ordinary neighbor on the link
  have ex : ∀ h, ∃ a, h ∈ B → T.deg a = 5 ∧ T.Tri P h a := by
    intro h
    by_cases hb : h ∈ B
    · obtain ⟨b1, b2, b3⟩ := (mB h).1 hb
      obtain ⟨c, hc⟩ := (hlink h b1 b2).tri
      obtain ⟨d, hdc, hd, -⟩ := hc.other
      have fin : ∀ c, T.Tri P h c → 5 ≤ T.deg c → T.deg c = 5 := by
        intro c hc h5
        by_contra hne
        exact b3 c (by omega) hc.ne.2.2.symm hc.rot.adj
      rcases ho P h c d hc hd hdc.symm (by omega) b1 with h | h
      exacts [⟨c, fun _ => ⟨fin c hc h, hc⟩⟩, ⟨d, fun _ => ⟨fin d hd h, hd⟩⟩]
    · exact ⟨h, fun h => absurd h hb⟩
  choose g hg using ex
  have hB2 : B.card ≤ 2 := by
    have h2 := hI B fun a ha b hb =>
      ((mB a).1 ha).2.2 b ((mB b).1 hb).1 ((mB b).1 hb).2.1
    have h3 := card_nsmul_le_sum B (fun v => T.deg v - 5) 1 fun v hv => by
      have := ((mB v).1 hv).1; omega
    rw [smul_eq_mul] at h3; omega
  set H := univ.filter fun v => 6 ≤ T.deg v with hH
  have mH : ∀ v, v ∈ H ↔ 6 ≤ T.deg v := fun v => by simp [hH]
  have mA : ∀ a ∈ B.image g, T.deg a = 5 ∧ T.Adj P a := by
    intro a ha
    obtain ⟨h, hb, rfl⟩ := mem_image.1 ha
    exact ⟨(hg h hb).1, (hg h hb).2.swap.adj⟩
  have toP : ∀ b ∈ H ∪ B.image g, b ≠ P → T.Adj P b := by
    intro b hb hne
    rcases mem_union.1 hb with hb | hb
    exacts [hlink b ((mH b).1 hb) hne, (mA b hb).2]
  have hPS : P ∈ H ∪ B.image g := mem_union_left _ ((mH P).2 (by omega))
  have face : ∀ {a b}, a ∈ H ∪ B.image g → b ∈ H ∪ B.image g → T.Tri P a b →
      ∃ f ∈ T.faces, P ∈ f ∧ a ∈ f ∧ b ∈ f ∧ f ⊆ H ∪ B.image g := by
    intro a b ha hb t
    refine ⟨_, t, by simp, by simp, by simp, fun x hx => ?_⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have key : ∀ b ∈ H ∪ B.image g, T.Adj P b → ∃ f ∈ T.faces, P ∈ f ∧ b ∈ f ∧ f ⊆ H ∪ B.image g := by
    intro b hb hPb
    obtain ⟨c, hc, t⟩ : ∃ c ∈ H ∪ B.image g, T.Tri P b c := by
      rcases mem_union.1 hb with hb' | hb'
      · by_cases hbB : b ∈ B
        · exact ⟨g b, mem_union_right _ (mem_image_of_mem g hbB), (hg b hbB).2⟩
        · have : ¬ ∀ h', 6 ≤ T.deg h' → h' ≠ P → ¬ T.Adj b h' := fun h =>
            hbB ((mB b).2 ⟨(mH b).1 hb', hPb.1.symm, h⟩)
          push Not at this
          obtain ⟨h', e1, e2, e3⟩ := this
          exact ⟨h', mem_union_left _ ((mH h').2 e1), hF P b h' hPb e3 (hlink h' e1 e2)⟩
      · obtain ⟨h, hh, rfl⟩ := mem_image.1 hb'
        exact ⟨h, mem_union_left _ ((mH h).2 ((mB h).1 hh).1), (hg h hh).2.swap⟩
    obtain ⟨f, e1, e2, e3, -, e4⟩ := face hb hc t
    exact ⟨f, e1, e2, e3, e4⟩
  have hsum : ∑ v ∈ H ∪ B.image g, T.deg v = T.excess + 5 * (H ∪ B.image g).card := by
    have e1 : T.excess = ∑ v ∈ H ∪ B.image g, (T.deg v - 5) := by
      unfold SphereTri.excess
      refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
      have : v ∉ H := fun h => hv (mem_union_left _ h)
      rw [mH] at this; omega
    have e2 : ∑ v ∈ H ∪ B.image g, T.deg v = ∑ v ∈ H ∪ B.image g, ((T.deg v - 5) + 5) :=
      sum_congr rfl fun v hv => by
        rcases mem_union.1 hv with h | h
        · have := (mH v).1 h; omega
        · have := (mA v h).1; omega
    rw [e2, sum_add_distrib, ← e1, sum_const, smul_eq_mul, mul_comm]
  have hcard : H.card + 1 ≤ T.excess := by
    have h2 : ∑ v ∈ H, (T.deg v - 5) ≤ T.excess := sum_le_sum_of_subset (subset_univ _)
    have h3 := add_sum_erase H (fun v => T.deg v - 5) ((mH P).2 (by omega))
    have h4 := card_nsmul_le_sum (H.erase P) (fun v => T.deg v - 5) 1 fun v hv => by
      have := (mH v).1 (mem_of_mem_erase hv); omega
    rw [card_erase_of_mem ((mH P).2 (by omega)), smul_eq_mul] at h4
    have h6 := card_pos.2 ⟨P, (mH P).2 (by omega)⟩
    omega
  refine ⟨B.image g, card_image_le.trans hB2, mA, fun h e1 e2 e3 =>
    ⟨g h, mem_image_of_mem g ((mB h).2 ⟨e1, e2, e3⟩), (hg h ((mB h).2 ⟨e1, e2, e3⟩)).2⟩, ?_, ?_⟩
  · intro a ha b hb hab
    by_cases haP : a = P
    · subst haP
      obtain ⟨f, e1, e2, e3, e4⟩ := key b hb hab
      exact ⟨f, e1, e2, e2, e3, e4⟩
    by_cases hbP : b = P
    · subst hbP
      obtain ⟨f, e1, e2, e3, e4⟩ := key a ha hab.symm
      exact ⟨f, e1, e2, e3, e2, e4⟩
    exact face ha hb (hF P a b (toP a ha haP) hab (toP b hb hbP))
  · have h2 := card_union_le H (B.image g)
    have h3 : (B.image g).card ≤ 2 := card_image_le.trans hB2
    exact_mod_cast Zsum_ge (T := T) hA hPi 2 (by omega) (by omega)

/-- the sets for a high triangle and a fourth high: at most five vertices, one of them ordinary -/
def TriSum (T : SphereTri 13) (S : Finset (Fin 13)) : Prop :=
  5 * S.card + 4 ≤ ∑ v ∈ S, T.deg v ∧ 6 * S.card ≤ ∑ v ∈ S, T.deg v + 1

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

/-- "A high triangle and any fourth high suffice." -/
theorem high_triangle_sum (hF : T.Flag)
    (ho : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d) {a b c d : Fin 13} (ht : T.Tri a b c) (ha : 6 ≤ T.deg a)
    (hb : 6 ≤ T.deg b) (hc : 6 ≤ T.deg c) (hd : 6 ≤ T.deg d) (da : d ≠ a) (db : d ≠ b)
    (dc : d ≠ c) : ∃ S, IsSupported T S ∧ TriSum T S := by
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
      ∃ S, IsSupported T S ∧ TriSum T S := by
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
      unfold TriSum
      rw [c5, s5]
      exact ⟨by omega, by omega⟩
  -- otherwise the four vertices suffice
  have four : (T.Adj d a → T.Adj d b ∨ T.Adj d c) → (T.Adj d b → T.Adj d a ∨ T.Adj d c) →
      (T.Adj d c → T.Adj d a ∨ T.Adj d b) → ∃ S, IsSupported T S ∧ TriSum T S := by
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
    · unfold TriSum
      rw [card4, sum4]
      exact ⟨by omega, by omega⟩
  by_cases h1 : T.Adj d a <;> by_cases h2 : T.Adj d b <;> by_cases h3 : T.Adj d c
  all_goals first
    | exact one a b c ht ha hb hc da db dc h1 h2 h3
    | exact one b c a ht.rot hb hc ha db dc da h2 h3 h1
    | exact one c a b ht.rot.rot hc ha hb dc da db h3 h1 h2
    | exact four (by tauto) (by tauto) (by tauto)


/-- "A high triangle and any fourth high suffice. ... All these choices have `Z ≥ 4Y₆ + Y₅`." -/
theorem high_triangle_printed (hA : AstarBounds) (hPi : PiBounds) (hF : T.Flag)
    (ho : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d) {a b c d : Fin 13} (ht : T.Tri a b c) (ha : 6 ≤ T.deg a)
    (hb : 6 ≤ T.deg b) (hc : 6 ≤ T.deg c) (hd : 6 ≤ T.deg d) (da : d ≠ a) (db : d ≠ b)
    (dc : d ≠ c) : ∃ S, IsSupported T S ∧ 4 * Y 6 + Y 5 ≤ Zsum T S := by
  obtain ⟨S, h1, h2, h3⟩ := high_triangle_sum hF ho ht ha hb hc hd da db dc
  exact ⟨S, h1, by simpa using Zsum_ge (T := T) hA hPi 1 h2 h3⟩

end KeplerHand
