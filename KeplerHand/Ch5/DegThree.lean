module

public import KeplerHand.Ch5.DegThreeOne
public import KeplerHand.Ch5.DegThreeThree
public import KeplerHand.Ch5.Ico
public import KeplerHand.Ch5.Inputs
public import KeplerHand.Tri.Delete

/-! Chapter 5, "Suppose there is a degree-three vertex": delete it. The remaining twelve degrees
are at least five except for some members of its triangle, of degree four. One, two and three
exceptions are impossible, so the vertex was inserted in a triangle of the icosahedron. -/

@[expose] public section

namespace KeplerHand
open SphereTri

theorem link3 {n : ℕ} {T : SphereTri n} {v a b : Fin n} (hd : T.deg v = 3) (h : T.F v a b) :
    ∃ c, T.F v b c ∧ T.F v c a := by
  obtain ⟨s, h0, h1, hF, he, -, -⟩ := link_cycle h
  rw [hd] at he
  subst h0 h1
  exact ⟨s 2, hF 1, he ▸ hF 2⟩

theorem deg_le_three {n : ℕ} {T : SphereTri n} {p a b c : Fin n} (h1 : T.F p a b)
    (h2 : T.F p b c) (h3 : T.F p c a) : T.deg p ≤ 3 := by
  obtain ⟨s, h0, h1', hF, -, hi, -⟩ := link_cycle h1
  by_contra hcon
  have J : ∀ i < 4, ∀ j < 4, i ≠ j → s i ≠ s j := fun i hi' j hj hne e =>
    hne (hi (show i < T.deg p by omega) (show j < T.deg p by omega) e)
  have f1 := hF 1; have f2 := hF 2
  have e2 : s 2 = c := by
    rw [h1'] at f1
    exact h1.swap.uniq f1 h2 (h0 ▸ J 2 (by omega) 0 (by omega) (by omega)) h3.3
  have e3 : s 3 = a := by
    rw [e2] at f2
    exact h2.swap.uniq f2 h3 (h1' ▸ J 3 (by omega) 1 (by omega) (by omega)) h1.3
  exact J 3 (by omega) 0 (by omega) (by omega) (e3.trans h0.symm)

/-- the faces of the insertion: three at `T`, and those of the icosahedron without `P₁P₂P₃` -/
theorem insertion_mem (f) (hf : f ∈ insertionFaces) : f = {0, 1, 2} ∨ f = {0, 2, 3} ∨
    f = {0, 1, 3} ∨ ∃ h ∈ icoFaces, h ≠ {0, 1, 2} ∧ h.image Fin.succ = f := by
  simp only [insertionFaces, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr ⟨{0, 1, 5}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{0, 2, 4}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{0, 4, 6}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{0, 5, 6}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{1, 2, 3}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{1, 3, 7}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{1, 5, 7}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{2, 3, 8}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{2, 4, 8}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{3, 7, 9}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{3, 8, 9}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{4, 6, 10}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{4, 8, 10}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{5, 6, 11}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{5, 7, 11}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{6, 10, 11}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{7, 9, 11}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{8, 9, 10}, by decide, by decide, by decide⟩))
  · exact .inr (.inr (.inr ⟨{9, 10, 11}, by decide, by decide, by decide⟩))

theorem degThree (hN : NoSepTriangle) (hC : FourCycleTwo 12) (hR : RingCount 12) : DegThree := by
  intro T hT t ht
  -- all other degrees are at least five
  have hge : ∀ v, v ≠ t → 5 ≤ T.deg v := by
    intro v hv
    have e := T.excess_add
    have e1 := Finset.add_sum_erase Finset.univ (fun v => 5 - T.deg v) (Finset.mem_univ t)
    have e2 := Finset.single_le_sum (f := fun v => 5 - T.deg v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)
    have e1' : (5 - T.deg t) + ∑ x ∈ Finset.univ.erase t, (5 - T.deg x) = ∑ x, (5 - T.deg x) := e1
    have e2' : 5 - T.deg v ≤ ∑ x ∈ Finset.univ.erase t, (5 - T.deg x) := e2
    omega
  obtain ⟨a, b', ha0, hb0, hab0, hf0⟩ := T.exists_face t
  obtain ⟨b, rfl⟩ : ∃ b, b = b' := ⟨_, rfl⟩
  have A1 : T.F t a b := ⟨ha0, hb0, hab0, hf0⟩
  obtain ⟨c, A2, A3⟩ := link3 ht A1
  have hno : ({a, b, c} : Finset (Fin 13)) ∉ T.faces := fun h => by
    have : T.F a b c := ⟨A1.3.symm, A3.3, A2.3, h⟩
    have := deg_le_three A1.flip this A3.swap.flip.swap
    have := hge a A1.1
    omega
  obtain ⟨T', hface, hdeg, hadj⟩ := T.exists_delete ht A1.4 A2.4 A3.4 hno
  obtain ⟨a', ea⟩ := Fin.exists_succAbove_eq A1.1
  obtain ⟨b', eb⟩ := Fin.exists_succAbove_eq A2.1
  obtain ⟨c', ec⟩ := Fin.exists_succAbove_eq A3.1
  have inj := Fin.succAbove_right_injective (p := t)
  have F0 : T'.F a' b' c' := ⟨fun e => A1.3.symm (by rw [← ea, ← eb, e]),
    fun e => A3.3 (by rw [← ea, ← ec, e]), fun e => A2.3 (by rw [← eb, ← ec, e]),
    (hface _ _ _).2 (.inr (by rw [ea, eb, ec]))⟩
  have hdo : ∀ x, x ≠ a' → x ≠ b' → x ≠ c' → 5 ≤ T'.deg x := by
    intro x h1 h2 h3
    have := hdeg x
    rw [ite_eq_right (by
      rintro (h | h | h)
      exacts [h1 (inj (h.trans ea.symm)), h2 (inj (h.trans eb.symm)), h3 (inj (h.trans ec.symm))])]
      at this
    have := hge _ (Fin.succAbove_ne t x)
    omega
  have hd4 : ∀ x, 4 ≤ T'.deg x := by
    intro x
    have h1 := hdeg x
    have h2 := hge _ (Fin.succAbove_ne t x)
    split_ifs at h1 <;> omega
  -- the number of exceptions
  have hall : ∀ v, 5 ≤ T'.deg v := by
    -- a set of at most two exceptions is excluded
    have two : ∀ x y z : Fin 12, T'.F x y z → (∀ v, v ≠ x → v ≠ y → 5 ≤ T'.deg v) →
        ∀ v, 5 ≤ T'.deg v := by
      intro x y z hxyz hv
      have low : T'.FewLow := by
        refine ⟨hd4, le_trans (Finset.card_le_card (t := {x, y}) fun v h => ?_) Finset.card_le_two⟩
        by_contra hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        have := hv v hn.1 hn.2
        have := (Finset.mem_filter.1 h).2
        omega
      by_cases ex : T'.deg x = 4
      · have ey : T'.deg y ≠ 4 := fun ey => noAdjFour 12 (.inl rfl) hN hC T' low x y ex ey hxyz.adj
        refine (no_one_four hN hC hR ex fun v hvx => ?_).elim
        by_cases h : v = y
        · subst h; have := hd4 v; omega
        · exact hv v hvx h
      · by_cases ey : T'.deg y = 4
        · refine (no_one_four hN hC hR ey fun v hvy => ?_).elim
          by_cases h : v = x
          · subst h; have := hd4 v; omega
          · exact hv v h hvy
        · intro v
          by_cases h : v = x
          · subst h; have := hd4 v; omega
          by_cases h' : v = y
          · subst h'; have := hd4 v; omega
          exact hv v h h'
    by_cases da : T'.deg a' = 4
    · by_cases db : T'.deg b' = 4
      · by_cases dc : T'.deg c' = 4
        · exact (no_three_fours F0 da db dc hdo).elim
        · refine two a' b' c' F0 fun v h1 h2 => ?_
          by_cases h : v = c'
          · subst h; have := hd4 v; omega
          · exact hdo v h1 h2 h
      · refine two a' c' b' F0.swap fun v h1 h2 => ?_
        by_cases h : v = b'
        · subst h; have := hd4 v; omega
        · exact hdo v h1 h h2
    · refine two b' c' a' F0.rot fun v h1 h2 => ?_
      by_cases h : v = a'
      · subst h; have := hd4 v; omega
      · exact hdo v h h1 h2
  have h55 : ∀ v, T'.deg v = 5 := by
    intro v
    have e1 := T'.sum_deg
    have e2 := Finset.add_sum_erase Finset.univ T'.deg (Finset.mem_univ v)
    have e3 : (Finset.univ.erase v : Finset (Fin 12)).card • 5 ≤ ∑ u ∈ Finset.univ.erase v, T'.deg u :=
      Finset.card_nsmul_le_sum _ _ _ fun u _ => hall u
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at e3
    have := hall v
    omega
  -- put the vertex back
  obtain ⟨σ, hσ, s0, s1, s2⟩ := ico h55 F0
  let g : Fin 13 → Fin 13 := Fin.cons t (fun i => t.succAbove (σ i))
  have g0 : g 0 = t := rfl
  have gs : ∀ i, g (Fin.succ i) = t.succAbove (σ i) := fun i => rfl
  have ginj : Function.Injective g := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · rw [g0, gs]; exact fun h => absurd h.symm (Fin.succAbove_ne _ _)
    · rw [g0, gs]; exact fun h => absurd h (Fin.succAbove_ne _ _)
    · rw [gs, gs]; exact fun h => by rw [σ.injective (inj h)]
  have g1 : g 1 = a := by rw [← ea, ← s0]; rfl
  have g2 : g 2 = b := by rw [← eb, ← s1]; rfl
  have g3 : g 3 = c := by rw [← ec, ← s2]; rfl
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj), ?_⟩
  show T.faces = insertionFaces.image (·.image g)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨f, hfi, rfl⟩ := Finset.mem_image.1 hf
    have e3 : ∀ i j k, ({i, j, k} : Finset (Fin 13)).image g = {g i, g j, g k} := fun i j k => by
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    rcases insertion_mem f hfi with e | e | e | ⟨h, hh, hne, e⟩
    · show Finset.image g _ ∈ _; rw [e, e3, g0, g1, g2]; exact A1.4
    · show Finset.image g _ ∈ _; rw [e, e3, g0, g2, g3]; exact A2.4
    · show Finset.image g _ ∈ _; rw [e, e3, g0, g1, g3]; exact A3.swap.4
    · subst e
      have hm : h.image σ ∈ T'.faces := by rw [hσ]; exact Finset.mem_image_of_mem _ hh
      obtain ⟨x, y, z, -, -, -, rfl⟩ := Finset.card_eq_three.1
        ((Finset.card_image_of_injective h σ.injective).symm.trans (T'.card_face _ hm))
      have e4 : (({x, y, z} : Finset (Fin 12)).image Fin.succ).image g =
          {t.succAbove (σ x), t.succAbove (σ y), t.succAbove (σ z)} := by
        simp only [Finset.image_insert, Finset.image_singleton, gs]
      show Finset.image g (Finset.image Fin.succ _) ∈ _
      rw [e4]
      have hm' : ({σ x, σ y, σ z} : Finset (Fin 12)) ∈ T'.faces := by
        simpa only [Finset.image_insert, Finset.image_singleton] using hm
      refine ((hface _ _ _).1 hm').resolve_right fun e => hne ?_
      have i2 : Function.Injective fun i => t.succAbove (σ i) := inj.comp σ.injective
      apply Finset.image_injective i2
      show Finset.image (fun i => t.succAbove (σ i)) {x, y, z} = Finset.image (fun i => t.succAbove (σ i)) {0, 1, 2}
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, Finset.image_insert,
        Finset.image_insert, Finset.image_singleton]
      rw [e, s0, s1, s2, ea, eb, ec]
  · rw [Finset.card_image_of_injective _ (Finset.image_injective ginj)]
    have := T.card_faces
    have : insertionFaces.card = 22 := by decide +kernel
    omega

/-- The case of a degree-three vertex. -/
theorem degThree' : DegThree :=
  degThree noSepTriangle (fourCycleTwo (.inl rfl)) (ringCount (.inl rfl))

end KeplerHand
