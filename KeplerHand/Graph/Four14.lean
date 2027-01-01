module

public import KeplerHand.Graph.Rim
public import KeplerHand.Graph.FourCycles
public import KeplerHand.Contracts.NoSep
public import KeplerHand.Contracts.Graph
public import KeplerHand.Ch9A.Ring
public import KeplerHand.Tri.Flip
public import KeplerHand.Tri.Delete

/-! Appendix A of Chapter 2, third item: four units of excess on fourteen vertices. A vertex
of degree four with four high neighbors is removed after a flip at it, or the vertex of degree three
is removed, and the result on thirteen vertices is impossible. A vertex of degree five with four
high neighbors is excluded in Graph/FourCycles.lean by the octagon argument. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand
namespace SphereTri
namespace Four14
set_option linter.unusedSimpArgs false
variable {n : ℕ} {T : SphereTri n}

theorem exF {v a : Fin n} (h : T.Adj v a) : ∃ b, T.F v a b := by
  obtain ⟨hne, f, hf, h1, h2⟩ := h
  obtain ⟨b, g1, g2, rfl⟩ := T.face_eq_of_mem hf h1 h2 hne.symm
  exact ⟨b, hne.symm, g1, g2.symm, hf⟩
theorem of_mem {v a b : Fin n} (h : ({v, a, b} : Finset (Fin n)) ∈ T.faces) : T.F v a b := by
  obtain ⟨h1, h2, h3⟩ := T.ne_of_face h
  exact ⟨h1.symm, h2.symm, h3, h⟩

/-- the link of a vertex of degree three -/
theorem lk3 {v a b : Fin n} (hd : T.deg v = 3) (h : T.F v a b) : ∃ c, T.F v b c ∧ T.F v c a ∧
    ∀ x, T.Adj v x → x = a ∨ x = b ∨ x = c := by
  obtain ⟨s, rfl, rfl, hF, hs, -, hall⟩ := link_cycle h
  rw [hd] at hs hall
  refine ⟨s 2, hF 1, by have := hF 2; rwa [hs] at this, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := exF hx
  obtain ⟨k, hk, e⟩ := hall _ hy.mem (by simp)
  have := hy.set_eq (hF k) e
  interval_cases k <;> simp only [Nat.zero_add, Nat.reduceAdd, hs] at this <;> tauto

theorem lk4 {v a b : Fin n} (hd : T.deg v = 4) (h : T.F v a b) : ∃ c e, T.F v b c ∧ T.F v c e ∧
    T.F v e a ∧ a ≠ c ∧ b ≠ e ∧ ∀ x y, T.F v x y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = b) ∨
      (x = c ∧ y = e) ∨ (x = e ∧ y = c) ∨ (x = e ∧ y = a) ∨ (x = a ∧ y = e) := by
  obtain ⟨s, rfl, rfl, hF, hs, hi, hall⟩ := link_cycle h
  rw [hd] at hs hall hi
  refine ⟨s 2, s 3, hF 1, hF 2, by have := hF 3; rwa [hs] at this,
    fun e => absurd (hi (by simp) (by simp) e) (by norm_num),
    fun e => absurd (hi (by simp) (by simp) e) (by norm_num), fun x y hy => ?_⟩
  obtain ⟨k, hk, e⟩ := hall _ hy.mem (by simp)
  have := hy.set_eq (hF k) e
  interval_cases k <;> simp only [Nat.zero_add, Nat.reduceAdd, hs] at this <;>
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

theorem lk5 {v a b : Fin n} (hd : T.deg v = 5) (h : T.F v a b) : ∃ c d e, T.F v b c ∧ T.F v c d ∧
    T.F v d e ∧ T.F v e a ∧ a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧ ∀ x y, T.F v x y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = b) ∨
      (x = c ∧ y = d) ∨ (x = d ∧ y = c) ∨ (x = d ∧ y = e) ∨ (x = e ∧ y = d) ∨
      (x = e ∧ y = a) ∨ (x = a ∧ y = e) := by
  obtain ⟨s, rfl, rfl, hF, hs, hi, hall⟩ := link_cycle h
  rw [hd] at hs hall hi
  refine ⟨s 2, s 3, s 4, hF 1, hF 2, hF 3, by have := hF 4; rwa [hs] at this,
    fun e => absurd (hi (by simp) (by simp) e) (by norm_num),
    fun e => absurd (hi (by simp) (by simp) e) (by norm_num),
    fun e => absurd (hi (by simp) (by simp) e) (by norm_num),
    fun e => absurd (hi (by simp) (by simp) e) (by norm_num),
    fun e => absurd (hi (by simp) (by simp) e) (by norm_num), fun x y hy => ?_⟩
  obtain ⟨k, hk, e⟩ := hall _ hy.mem (by simp)
  have := hy.set_eq (hF k) e
  interval_cases k <;> simp only [Nat.zero_add, Nat.reduceAdd, hs] at this <;>
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

theorem closes3 {v a b c : Fin n} (h1 : T.F v a b) (h2 : T.F v b c) (h3 : T.F v c a) :
    T.deg v = 3 := by
  obtain ⟨s, h0, h1', hF, hs, hi, -⟩ := link_cycle h1
  have hd := T.three_le_deg v
  by_contra hne
  have inj : ∀ i j, i < T.deg v → j < T.deg v → i ≠ j → s i ≠ s j := fun i j hi' hj h e =>
    h (hi (by simpa using hi') (by simpa using hj) e)
  have e2 : s 2 = c := (h1.swap).uniq (h1' ▸ hF 1) h2
    (h0 ▸ inj 2 0 (by omega) (by omega) (by norm_num)) h3.ne₃
  have e3 : s 3 = a := (h2.swap).uniq (e2 ▸ hF 2) h3
    (h1' ▸ inj 3 1 (by omega) (by omega) (by norm_num)) h1.ne₃
  exact inj 3 0 (by omega) (by omega) (by norm_num) (e3.trans h0.symm)

theorem closes4 {v a b c e : Fin n} (h1 : T.F v a b) (h2 : T.F v b c) (h3 : T.F v c e)
    (h4 : T.F v e a) (hac : a ≠ c) (hbe : b ≠ e) : T.deg v = 4 := by
  obtain ⟨s, h0, h1', hF, hs, hi, -⟩ := link_cycle h1
  have hd := T.three_le_deg v
  by_contra hne
  have inj : ∀ i j, i < T.deg v → j < T.deg v → i ≠ j → s i ≠ s j := fun i j hi' hj h e =>
    h (hi (by simpa using hi') (by simpa using hj) e)
  have e2 : s 2 = c := (h1.swap).uniq (h1' ▸ hF 1) h2
    (h0 ▸ inj 2 0 (by omega) (by omega) (by norm_num)) hac.symm
  rcases Nat.lt_or_ge (T.deg v) 4 with h | h
  · have hd3 : T.deg v = 3 := by omega
    rw [hd3] at hs
    have : T.F v c a := by have := hF 2; rwa [e2, hs, h0] at this
    exact h4.ne₃ ((h2.swap).uniq h3 this hbe.symm h1.ne₃)
  have e3 : s 3 = e := (h2.swap).uniq (e2 ▸ hF 2) h3
    (h1' ▸ inj 3 1 (by omega) (by omega) (by norm_num)) hbe.symm
  have e4 : s 4 = a := (h3.swap).uniq (e3 ▸ hF 3) h4
    (e2 ▸ inj 4 2 (by omega) (by omega) (by norm_num)) hac
  exact inj 4 0 (by omega) (by omega) (by norm_num) (e4.trans h0.symm)

theorem low_two {x y : Fin n} (h : x ≠ y) :
    (5 - T.deg x) + (5 - T.deg y) ≤ ∑ v, (5 - T.deg v) := by
  rw [← Finset.sum_pair (f := fun v => 5 - T.deg v) h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
theorem four_card : (Finset.univ.filter fun v => T.deg v = 4).card ≤ ∑ v, (5 - T.deg v) := by
  rw [Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun v hv => ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun v => 5 - T.deg v) (Finset.subset_univ _))
  rw [(Finset.mem_filter.1 hv).2]
theorem excess_two {a b : Fin n} (h : a ≠ b) (hl : ∀ x, x ≠ a → x ≠ b → T.deg x ≤ 5) :
    T.excess = (T.deg a - 5) + (T.deg b - 5) := by
  unfold excess
  refine Finset.sum_eq_add a b h (fun c _ hc => ?_) (by simp) (by simp)
  have := hl c hc.1 hc.2; omega

/-- removing a vertex of degree three from fourteen -/
theorem del {T : SphereTri 14} {t a b c : Fin 14} (h1 : T.F t a b) (h2 : T.F t b c) (h3 : T.F t c a)
    (ha : T.deg a ≠ 3) : ∃ T' : SphereTri 13,
      (∀ x y z, ({x, y, z} : Finset (Fin 13)) ∈ T'.faces ↔
        ({t.succAbove x, t.succAbove y, t.succAbove z} : Finset (Fin 14)) ∈ T.faces ∨
        ({t.succAbove x, t.succAbove y, t.succAbove z} : Finset (Fin 14)) = {a, b, c}) ∧
      (∀ x, T'.deg x + (if t.succAbove x = a ∨ t.succAbove x = b ∨ t.succAbove x = c then 1 else 0)
        = T.deg (t.succAbove x)) ∧
      (∀ x y, T'.Adj x y ↔ T.Adj (t.succAbove x) (t.succAbove y)) := by
  refine T.exists_delete (closes3 h1 h2 h3) h1.mem h2.mem h3.mem fun hf => ha ?_
  have hF : T.F a b c := of_mem hf
  exact closes3 hF (by fx h3 : T.F a c t) (by fx h1 : T.F a t b)

/-- the excess after removing a vertex of degree three -/
theorem del_excess {T : SphereTri 14} {T' : SphereTri 13} {t a b c : Fin 14} (ht : T.deg t = 3)
    (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hd : ∀ x, T'.deg x + (if t.succAbove x = a ∨ t.succAbove x = b ∨ t.succAbove x = c
      then 1 else 0) = T.deg (t.succAbove x)) :
    T'.excess + ((if 6 ≤ T.deg a then 1 else 0) + (if 6 ≤ T.deg b then 1 else 0) +
      if 6 ≤ T.deg c then 1 else 0) = T.excess := by
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hat
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hbt
  obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hct
  simp only [Fin.succAbove_right_injective.eq_iff] at hd
  have hab' : a ≠ b := fun h => hab (h ▸ rfl)
  have hbc' : b ≠ c := fun h => hbc (h ▸ rfl)
  have hac' : a ≠ c := fun h => hac (h ▸ rfl)
  have e : T.excess = ∑ x, (T.deg (t.succAbove x) - 5) := by
    unfold excess; rw [Fin.sum_univ_succAbove _ t, ht]; simp
  have g : ∀ d : Fin 13, (if 6 ≤ T.deg (t.succAbove d) then 1 else 0) =
      ∑ x, if x = d then (if 6 ≤ T.deg (t.succAbove d) then 1 else 0) else 0 := by
    intro d; simp
  rw [e, g a, g b, g c]
  unfold excess
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := hd x
  by_cases h1 : x = a
  · subst h1; simp only [true_or, ite_true, hab', hac', ite_false] at hx ⊢; split_ifs <;> omega
  by_cases h2 : x = b
  · subst h2; simp only [true_or, or_true, ite_true, h1, hbc', ite_false] at hx ⊢; split_ifs <;> omega
  by_cases h3 : x = c
  · subst h3; simp only [or_true, ite_true, h1, h2, ite_false] at hx ⊢; split_ifs <;> omega
  simp only [h1, h2, h3, or_false, ite_false] at hx ⊢; omega

/-- "They form a triangle by the three links": a face with three vertices of degree four on
thirteen vertices, all other degrees at least five. -/
theorem no_three_four (h7 : SevenDisk) {T : SphereTri 13} {a b c : Fin 13} (h : T.F a b c)
    (ha : T.deg a = 4) (hb : T.deg b = 4) (hc : T.deg c = 4)
    (ho : ∀ x, x ≠ a → x ≠ b → x ≠ c → 5 ≤ T.deg x) : False := by
  obtain ⟨P, Q, a1, a2, a3, a4, a5, aall⟩ := lk4 ha h
  obtain ⟨X, R, b1, b2, b3, b4, b5, ball⟩ := lk4 hb (by fx h : T.F b c a)
  obtain ⟨Y, Z, c1, c2, c3, c4, c5, call⟩ := lk4 hc (by fx h : T.F c b a)
  obtain rfl : X = Q := (by fx h : T.F b a c).uniq b1 (by fx a3) b4.symm a5.symm
  obtain rfl : Y = P := (by fx h : T.F c a b).uniq c1 (by fx a1) c4.symm a4.symm
  obtain rfl : Z = R := (by fx h : T.F c b a).uniq (by fx c3) (by fx b3) c5.symm b5.symm
  -- the outer triangle is `Y X Z`
  have n1 := a2.ne₃; have n2 := b2.ne₃; have n3 := c2.ne₃
  have aYX : T.Adj Y X := (by fx a2 : T.F Y X a).adj
  have aXZ : T.Adj X Z := (by fx b2 : T.F X Z b).adj
  have aYZ : T.Adj Y Z := (by fx c2 : T.F Y Z c).adj
  have hnf : ({Y, X, Z} : Finset (Fin 13)) ∉ T.faces := by
    intro hf
    have := closes4 (by fx a1 : T.F Y c a) (by fx a2 : T.F Y a X) (of_mem hf) (by fx c2) a5 b5
    have := ho Y a1.ne₂ a4.symm a1.ne₃.symm
    omega
  have hadj : ∀ x ∈ ({Y, X, Z} : Finset (Fin 13)), ∀ y ∈ ({Y, X, Z} : Finset (Fin 13)), x ≠ y →
      T.Adj x y := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | exact Adj.symm (by assumption)
  have hcard : ({Y, X, Z} : Finset (Fin 13)).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, n1, n3, n2, rfl⟩
  have hole : T.IsHole {Y, X, Z} := by
    refine ⟨fun v hv => ?_, ⟨⟨Y, by simp⟩, fun D hD ⟨d, hd⟩ hcl => ?_⟩, hnf⟩
    · classical
      rw [k_eq_card]
      have : (({Y, X, Z} : Finset (Fin 13)).filter fun a => T.Adj v a) = ({Y, X, Z} : Finset (Fin 13)).erase v := by
        ext x; rw [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.2.1.symm, h.1⟩, fun h => ⟨h.2, hadj v hv x h.2 h.1.symm⟩⟩
      rw [this, Finset.card_erase_of_mem hv, hcard]
    · refine Finset.Subset.antisymm hD fun x hx => ?_
      by_cases e : d = x
      · exact e ▸ hd
      · exact hcl d hd x hx (hadj d (hD hd) x hx e)
  obtain ⟨S, S', sS, sS', hdj, hU, hna, y1, y2, -⟩ := KeplerHand.holeSides 13 T _ hole
  have key : ∀ S S' : Finset (Fin 13), T.Side S → T.Side S' → Disjoint S S' →
      S ∪ S' = ({Y, X, Z} : Finset (Fin 13))ᶜ → (∀ a ∈ S, ∀ b ∈ S', ¬ T.Adj a b) →
      T.facesMeet S' 1 = 3 → a ∈ S → False := by
    intro S S' sS sS' hdj hU hna y2 haS
    have hin : ∀ x, x ∉ ({Y, X, Z} : Finset (Fin 13)) → T.Adj a x → x ∈ S := by
      intro x hx hax
      have : x ∈ S ∪ S' := by rw [hU]; exact Finset.mem_compl.2 hx
      exact (Finset.mem_union.1 this).resolve_right fun h => hna a haS x h hax
    have hbS : b ∈ S := hin b (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨a4, b1.ne₂.symm, b2.ne₂.symm⟩) h.adj
    have hcS : c ∈ S := hin c (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨a1.ne₃, a5, b3.ne₃.symm⟩) h.swap.adj
    have hCo : ∀ x ∈ S, x ≠ Y ∧ x ≠ X ∧ x ≠ Z := by
      intro x hx
      have : x ∈ S ∪ S' := Finset.mem_union_left _ hx
      rw [hU, Finset.mem_compl] at this
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using this
    have hSe : ({a, b, c} : Finset (Fin 13)) = S := by
      refine sS.1.2 _ ?_ ⟨a, by simp⟩ fun x hx y hy hxy => ?_
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · obtain ⟨g1, g2, g3⟩ := hCo y hy
        obtain ⟨w, hw⟩ := exF hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · have := aall _ _ hw; tauto
        · have := ball _ _ hw; tauto
        · have := call _ _ hw; tauto
    have hc1 : S.card = 3 := by
      rw [← hSe]; exact Finset.card_eq_three.2 ⟨_, _, _, h.ne₁.symm, h.ne₂.symm, h.ne₃, rfl⟩
    have hc2 : S'.card = 7 := by
      have := congrArg Finset.card hU
      rw [Finset.card_union_of_disjoint hdj, Finset.card_compl, hcard, Fintype.card_fin] at this
      omega
    refine (h7 13 T S' sS' hc2 fun x hx => ?_).1 y2
    have hx' : x ∉ S := Finset.disjoint_right.1 hdj hx
    rw [← hSe] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    exact ho x hx'.1 hx'.2.1 hx'.2.2
  have ha' : a ∈ S ∪ S' := by
    rw [hU, Finset.mem_compl]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨a2.ne₁.symm, a2.ne₂.symm, b5⟩
  rw [hcard] at y1 y2
  rcases Finset.mem_union.1 ha' with h | h
  · exact key S S' sS sS' hdj hU hna y2 h
  · exact key S' S sS' sS hdj.symm (by rw [Finset.union_comm, hU])
      (fun a ha b hb hab => hna b hb a ha hab.symm) y1 h

/-- two adjacent high vertices at excess two on thirteen vertices -/
theorem fin2 (h13 : AppA13) {T : SphereTri 13} {A B : Fin 13} (hAB : A ≠ B) (hA : T.deg A = 6)
    (hB : T.deg B = 6) (ho : ∀ x, x ≠ A → x ≠ B → T.deg x ≤ 5) (hadj : T.Adj A B) : False := by
  have he := excess_two hAB ho
  rw [hA, hB] at he
  obtain ⟨a, b, x, hab, ha, hb, hn, -⟩ := (h13 T).2 he
  have h1 : a = A ∨ a = B := by by_contra h; push Not at h; have := ho a h.1 h.2; omega
  have h2 : b = A ∨ b = B := by by_contra h; push Not at h; have := ho b h.1 h.2; omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  exacts [hab rfl, hn hadj, hn hadj.symm, hab rfl]

/-- at excess two, the vertex of degree four has no face without a high vertex -/
theorem fin4 (h13 : AppA13) {T : SphereTri 13} (he : T.excess = 2) {X q r : Fin 13} (h : T.F X q r)
    (hX : T.deg X = 4) (hq : T.deg q ≤ 5) (hr : T.deg r ≤ 5) : False := by
  obtain ⟨a, b, x, hab, ha, hb, -, -, hxa, hxb, ho, hnf⟩ := (h13 T).2 he
  obtain rfl : X = x := by
    by_contra hne
    have := ho X (by rintro rfl; omega) (by rintro rfl; omega) hne; omega
  obtain ⟨c, e, h1, h2, h3, -, -, hall⟩ := lk4 hX h
  obtain ⟨w, hw⟩ := exF hxa
  obtain ⟨w', hw'⟩ := exF hxb
  have aq : a ≠ q := by rintro rfl; omega
  have ar : a ≠ r := by rintro rfl; omega
  have bq : b ≠ q := by rintro rfl; omega
  have br : b ≠ r := by rintro rfl; omega
  have k1 : a = c ∨ a = e := by
    rcases hall _ _ hw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      first | exact absurd h aq | exact absurd h ar | exact .inl h | exact .inr h
  have k2 : b = c ∨ b = e := by
    rcases hall _ _ hw' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      first | exact absurd h bq | exact absurd h br | exact .inl h | exact .inr h
  rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
  exacts [hab rfl, hnf h2.mem, hnf h2.swap.mem, hab rfl]

/-- a face at `P` not containing `Q` survives the flip of `P Q` -/
theorem keep {T : SphereTri n} {P Q X Y : Fin n} (h : T.CanFlip P Q X Y) {x y : Fin n}
    (hf : T.F P x y) (hx : x ≠ Q) (hy : y ≠ Q) : h.flip.F P x y := by
  refine ⟨hf.ne₁, hf.ne₂, hf.ne₃, h.mem_flip.2 (.inl ⟨hf.mem, ?_, ?_⟩)⟩
  · intro e; rcases hf.set_eq (of_mem h.fx) e with h | h
    exacts [hx h.1, hy h.2]
  · intro e; rcases hf.set_eq (of_mem h.fy) e with h | h
    exacts [hx h.1, hy h.2]
theorem newF {T : SphereTri n} {P Q X Y : Fin n} (h : T.CanFlip P Q X Y) : h.flip.F P X Y := by
  have : h.flip.F X Y P := of_mem h.new1
  fx this

section fourteen
variable {T : SphereTri 14}

/-- a vertex of degree four with four high neighbors -/
theorem case4 (h13 : AppA13) (hflag : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c →
    ({a, b, c} : Finset (Fin 14)) ∈ T.faces) {v a b c e : Fin 14} 
    (h1 : T.F v a b) (h2 : T.F v b c) (h3 : T.F v c e) (h4 : T.F v e a) (hac : a ≠ c) (hbe : b ≠ e)
    (hall : ∀ x y, T.F v x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = b ∧ y = c) ∨
      (x = c ∧ y = b) ∨ (x = c ∧ y = e) ∨ (x = e ∧ y = c) ∨ (x = e ∧ y = a) ∨ (x = a ∧ y = e))
    (da : T.deg a = 6) (db : T.deg b = 6) (dc : T.deg c = 6) (de : T.deg e = 6)
    (ho : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ e → T.deg x ≤ 5) : False := by
  have nab := h1.ne₃; have nbc := h2.ne₃; have nce := h3.ne₃; have nea := h4.ne₃
  have hn : ¬ T.Adj a c := fun hac' => by
    have := hall a c (of_mem (hflag v a c h1.adj hac' h3.adj)); tauto
  let h : T.CanFlip v b a c := ⟨h1.ne₂.symm, hac, h1.swap.mem, h2.mem, hn⟩
  have f1 := newF h
  have f2 := keep h h3 nbc.symm hbe.symm
  have f3 := keep h h4 hbe.symm nab
  have dT : ∀ x, _ := h.deg_flip
  obtain ⟨T', hf, hd, hadj⟩ := del f1 f2 f3 (by have := dT a; simp [h1.ne₁, nab, hac] at this; omega)
  obtain ⟨A, rfl⟩ := Fin.exists_succAbove_eq h1.ne₁
  obtain ⟨C, rfl⟩ := Fin.exists_succAbove_eq h3.ne₁
  refine fin2 h13 (A := A) (B := C) (fun h => hac (h ▸ rfl)) ?_ ?_ ?_ ((hadj _ _).2 f1.adj')
  · have a1 := hd A; have a2 := dT (v.succAbove A)
    simp [h1.ne₁, nab, hac] at a1 a2; omega
  · have a1 := hd C; have a2 := dT (v.succAbove C)
    simp [h3.ne₁, nbc.symm, hac.symm] at a1 a2; omega
  · intro x hxA hxC
    have g1 : v.succAbove x ≠ v.succAbove A := fun h => hxA (Fin.succAbove_right_injective h)
    have g2 : v.succAbove x ≠ v.succAbove C := fun h => hxC (Fin.succAbove_right_injective h)
    have g3 := Fin.succAbove_ne v x
    have a1 := hd x; have a2 := dT (v.succAbove x)
    by_cases g4 : v.succAbove x = b
    · rw [g4] at a1 a2 g1 g2 g3; simp [g1, g2, g3, hbe] at a1 a2; omega
    by_cases g5 : v.succAbove x = e
    · rw [g5] at a1 a2 g1 g2 g3 g4; simp [g1, g2, g3, g4] at a1 a2; omega
    have := ho _ g1 g4 g2 g5
    simp [g1, g2, g3, g4, g5] at a1 a2; omega

/-- "two degree-four vertices cannot be adjacent", on thirteen vertices -/
def NoAdj4 : Prop := ∀ T : SphereTri 13, (∀ v, 4 ≤ T.deg v) →
  (Finset.univ.filter fun v => T.deg v = 4).card ≤ 2 →
  ∀ u v, T.deg u = 4 → T.deg v = 4 → ¬ T.Adj u v

/-- Excess four with a vertex of degree three: exactly... at least three of its neighbors cannot be
high, and the other counts are impossible when all high vertices have degree six. -/
theorem case3 (h13 : AppA13) (h7 : SevenDisk) (hN : NoAdj4) (hT : T.excess = 4) {t a b c : Fin 14}
    (h1 : T.F t a b) (h2 : T.F t b c) (h3 : T.F t c a) :
    ¬ (6 ≤ T.deg a ∧ 6 ≤ T.deg b ∧ 6 ≤ T.deg c) ∧ ¬ ∀ x, T.deg x ≤ 6 := by
  have ht := closes3 h1 h2 h3
  have hdef : ∑ v, (5 - T.deg v) = 2 := by have := T.excess_add; omega
  have h5 : ∀ x, x ≠ t → 5 ≤ T.deg x := by
    intro x hx; have := low_two (T := T) hx.symm; omega
  have pa := h5 a h1.ne₁; have pb := h5 b h1.ne₂; have pc := h5 c h2.ne₂
  obtain ⟨T', hf, hd, hadj⟩ := del h1 h2 h3 (by omega)
  have hE := del_excess ht h1.ne₁ h1.ne₂ h2.ne₂ h1.ne₃ h2.ne₃ h3.ne₃.symm hd
  have h2' := (h13 T').1
  have ea := T'.excess_add
  obtain ⟨A, rfl⟩ := Fin.exists_succAbove_eq h1.ne₁
  obtain ⟨B, rfl⟩ := Fin.exists_succAbove_eq h1.ne₂
  obtain ⟨C, rfl⟩ := Fin.exists_succAbove_eq h2.ne₂
  have nAB : A ≠ B := fun h => h1.ne₃ (h ▸ rfl)
  have nBC : B ≠ C := fun h => h2.ne₃ (h ▸ rfl)
  have nCA : C ≠ A := fun h => h3.ne₃ (h ▸ rfl)
  have dA := hd A; have dB := hd B; have dC := hd C
  simp at dA dB dC
  have dO : ∀ x, x ≠ A → x ≠ B → x ≠ C → 5 ≤ T'.deg x := by
    intro x g1 g2 g3
    have := hd x; have := h5 _ (Fin.succAbove_ne t x)
    simp only [Fin.succAbove_right_injective.eq_iff, g1, g2, g3, or_false, ite_false] at *; omega
  have d4 : ∀ x, 4 ≤ T'.deg x := by
    intro x
    by_cases g1 : x = A
    · subst g1; omega
    by_cases g2 : x = B
    · subst g2; omega
    by_cases g3 : x = C
    · subst g3; omega
    have := dO x g1 g2 g3; omega
  have fABC : T'.F A B C := of_mem ((hf _ _ _).2 (.inr rfl))
  refine ⟨fun ⟨g1, g2, g3⟩ => ?_, fun hle => ?_⟩
  · simp only [g1, g2, g3, ite_true] at hE; omega
  have la := hle (t.succAbove A); have lb := hle (t.succAbove B); have lc := hle (t.succAbove C)
  by_cases g1 : 6 ≤ T.deg (t.succAbove A) <;> by_cases g2 : 6 ≤ T.deg (t.succAbove B) <;>
    by_cases g3 : 6 ≤ T.deg (t.succAbove C) <;> simp only [g1, g2, g3, ite_true, ite_false] at hE
  · omega
  · exact fin4 h13 (by omega) (by fx fABC : T'.F C A B) (by omega) (by omega) (by omega)
  · exact fin4 h13 (by omega) (by fx fABC : T'.F B A C) (by omega) (by omega) (by omega)
  · exact hN T' d4 (four_card.trans (by omega)) B C (by omega) (by omega) fABC.adj'
  · exact fin4 h13 (by omega) fABC (by omega) (by omega) (by omega)
  · exact hN T' d4 (four_card.trans (by omega)) A C (by omega) (by omega) fABC.swap.adj
  · exact hN T' d4 (four_card.trans (by omega)) A B (by omega) (by omega) fABC.adj
  · exact no_three_four h7 fABC (by omega) (by omega) (by omega) dO

end fourteen
end Four14
end SphereTri

open SphereTri SphereTri.Four14

set_option maxHeartbeats 1000000 in
theorem appA14Four (h13 : AppA13) (h7 : SevenDisk) (hsep : NoSepTriangle)
    (hN : NoAdj4) : AppA14Four := by
  classical
  intro T hT v
  have hdef : ∑ v, (5 - T.deg v) = 2 := by have := T.excess_add; omega
  set HN : Finset (Fin 14) := Finset.univ.filter fun a => T.Adj v a ∧ 6 ≤ T.deg a with hHN
  have goal : (T.deg v ≤ 5 → HN.card ≤ 3) ∧ (T.deg v = 3 → HN.card ≤ 2) := by
    have mem : ∀ x, x ∈ HN ↔ T.Adj v x ∧ 6 ≤ T.deg x := fun x => by simp [hHN]
    obtain ⟨p, q, g1, g2, g3, g4⟩ := T.exists_face v
    have hpq : T.F v p q := ⟨g1, g2, g3, g4⟩
    have three : T.deg v = 3 → HN.card ≤ 2 := by
      intro hv
      obtain ⟨c, h1, h2, hall⟩ := lk3 hv hpq
      by_contra hcon
      have hsub : HN ⊆ {p, q, c} := fun x hx => by
        have := hall x ((mem x).1 hx).1; simpa using this
      have heq : HN = {p, q, c} := Finset.eq_of_subset_of_card_le hsub
        (Finset.card_le_three.trans (by omega))
      refine (case3 h13 h7 hN hT hpq h1 h2).1 ⟨?_, ?_, ?_⟩ <;>
        exact ((mem _).1 (by rw [heq]; simp)).2
    refine ⟨fun hv => ?_, three⟩
    by_contra hcon
    have h4 : 4 ≤ HN.card := by omega
    -- all high vertices are in `HN` and have degree six
    have hsum : ∑ x ∈ HN, (T.deg x - 5) + ∑ x ∈ HNᶜ, (T.deg x - 5) = 4 := by
      rw [Finset.sum_add_sum_compl]; exact hT
    have hge : ∀ x ∈ HN, 1 ≤ T.deg x - 5 := fun x hx => by have := ((mem x).1 hx).2; omega
    have hge' : HN.card ≤ ∑ x ∈ HN, (T.deg x - 5) := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum hge
    have hc4 : HN.card = 4 := by omega
    have h6 : ∀ x ∈ HN, T.deg x = 6 := by
      have : ∑ x ∈ HN, 1 = ∑ x ∈ HN, (T.deg x - 5) := by rw [← Finset.card_eq_sum_ones]; omega
      intro x hx
      have := (Finset.sum_eq_sum_iff_of_le hge).1 this x hx; omega
    have h50 : ∀ x, x ∉ HN → T.deg x ≤ 5 := by
      have : ∑ x ∈ HNᶜ, (T.deg x - 5) = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at this
      intro x hx; have := this x (Finset.mem_compl.2 hx); omega
    have hle6 : ∀ x, T.deg x ≤ 6 := fun x => by
      by_cases hx : x ∈ HN
      · exact (h6 x hx).le
      · have := h50 x hx; omega
    have hno3 : ∀ t, T.deg t = 3 → False := by
      intro t ht
      obtain ⟨a, b, k1, k2, k3, k4⟩ := T.exists_face t
      obtain ⟨c, h1, h2, -⟩ := lk3 ht ⟨k1, k2, k3, k4⟩
      exact (case3 h13 h7 hN hT ⟨k1, k2, k3, k4⟩ h1 h2).2 hle6
    have h4all : ∀ x, 4 ≤ T.deg x := fun x => by
      have h1 := T.three_le_deg x; by_contra h2; exact hno3 x (by omega)
    have hflag := hsep 14 T (.inr (.inr rfl)) h4all (four_card.trans hdef.le)
    have hcase : T.deg v = 4 ∨ T.deg v = 5 := by have := h4all v; omega
    rcases hcase with hv4 | hv5
    · obtain ⟨c, e, h1, h2, h3, n1, n2, hall⟩ := lk4 hv4 hpq
      have hsub : HN ⊆ {p, q, c, e} := fun x hx => by
        obtain ⟨w, hw⟩ := exF ((mem x).1 hx).1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hall x w hw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      have heq : HN = {p, q, c, e} := Finset.eq_of_subset_of_card_le hsub
        (Finset.card_le_four.trans (by omega))
      have hin : ∀ x, x = p ∨ x = q ∨ x = c ∨ x = e → T.deg x = 6 := fun x hx =>
        h6 x (by rw [heq]; simpa using hx)
      exact case4 h13 hflag hpq h1 h2 h3 n1 n2 hall (hin _ (by simp)) (hin _ (by simp))
        (hin _ (by simp)) (hin _ (by simp)) fun x a1 a2 a3 a4 =>
          h50 x (by rw [heq]; simp [a1, a2, a3, a4])
    · have hz : ∃ z, T.Adj v z ∧ z ∉ HN := by
        obtain ⟨c, d, e, h1, h2, h3, h4', n1, n2, n3, n4, n5, -⟩ := lk5 hv5 hpq
        by_contra hcon
        push Not at hcon
        have hsub : ({p, q, c, d, e} : Finset (Fin 14)) ⊆ HN := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          exacts [hcon _ hpq.adj, hcon _ h1.adj, hcon _ h2.adj, hcon _ h3.adj, hcon _ h4'.adj]
        have := Finset.card_le_card hsub
        have e1 := hpq.ne₃; have e2 := h1.ne₃; have e3 := h2.ne₃; have e4 := h3.ne₃
        have e5 := h4'.ne₃.symm
        rw [Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]),
          Finset.card_insert_of_notMem (by simp [*]), Finset.card_pair e4] at this
        omega
      obtain ⟨z, hvz, hzH⟩ := hz
      obtain ⟨a, h1⟩ := exF hvz
      obtain ⟨b, c, e, h2, h3, h4', h5, n1, n2, n3, n4, n5, hall⟩ := lk5 hv5 h1
      have hsub : HN ⊆ {a, b, c, e} := fun x hx => by
        have hxz : x ≠ z := fun h => hzH (h ▸ hx)
        obtain ⟨w, hw⟩ := exF ((mem x).1 hx).1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hall x w hw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
          first | exact absurd h hxz | simp [h]
      have heq : HN = {a, b, c, e} := Finset.eq_of_subset_of_card_le hsub
        (Finset.card_le_four.trans (by omega))
      have hin : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = e → T.deg x = 6 := fun x hx =>
        h6 x (by rw [heq]; simpa using hx)
      exact no_five_four_high hT h4all hv5 (hin _ (by simp)) (hin _ (by simp)) (hin _ (by simp))
        (hin _ (by simp)) h2.adj h3.adj h4'.adj h5.adj h2.ne₃ n3 n4 h3.ne₃ n5 h4'.ne₃
  convert goal using 3

end KeplerHand
