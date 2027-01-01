module

public import KeplerHand.VolCells.Defs

/-! Chapter 23, section 1, "One turn around a bond": the combinatorial part.

The triangles at a bond cut out open arcs on a circle. No arc contains another, and no third centre
lies between the centres of two overlapping arcs. We prove `arcComb : ArcComb`: going once around
the circle, the centres have a cyclic order whose steps are positive and add up to `2π`; a step is
"full" when the two neighbouring arcs overlap; the overlapping pairs are exactly the full steps;
and the uncovered ends of the arcs are exactly the two inner ends at each step that is not full. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

lemma rot_apply {m : ℕ} (i : Fin (m + 1)) : finRotate (m + 1) i = i + 1 := by
  simp

lemma adist_exists (s t : ℝ) : ∃ k : ℤ, adist s t = |s - t + 2 * Real.pi * k| := by
  have h : ((((s - t : ℝ) : Real.Angle).toReal : ℝ) : Real.Angle) = ((s - t : ℝ) : Real.Angle) :=
    Real.Angle.coe_toReal _
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨k, by unfold adist; congr 1; linarith⟩

lemma adist_le_pi (s t : ℝ) : adist s t ≤ Real.pi := Real.Angle.abs_toReal_le_pi _

lemma two_pi_int {k : ℤ} (h : 0 < 2 * Real.pi * k) : 2 * Real.pi ≤ 2 * Real.pi * k := by
  have hp := Real.pi_pos
  have h1 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast h1 : (0 : ℤ) < k)
  nlinarith

lemma adist_le (s t : ℝ) (k : ℤ) : adist s t ≤ |s - t + 2 * Real.pi * k| := by
  obtain ⟨j, hj⟩ := adist_exists s t
  have h1 := adist_le_pi s t
  by_contra hc
  push Not at hc
  rw [hj] at h1 hc
  have a1 := abs_lt.1 (lt_of_lt_of_le hc h1)
  have a2 := abs_le.1 h1
  rcases lt_trichotomy (0 : ℝ) (2 * Real.pi * ((j - k : ℤ) : ℝ)) with h | h | h
  · have := two_pi_int h
    push_cast at this
    nlinarith
  · push_cast at h
    have : 2 * Real.pi * (j : ℝ) = 2 * Real.pi * k := by linarith
    rw [this] at hc
    exact lt_irrefl _ hc
  · have h' : 0 < 2 * Real.pi * ((k - j : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    have := two_pi_int h'
    push_cast at this
    nlinarith

lemma adist_eq (s t : ℝ) (k : ℤ) (h : |s - t + 2 * Real.pi * k| ≤ Real.pi) :
    adist s t = |s - t + 2 * Real.pi * k| := by
  refine le_antisymm (adist_le s t k) ?_
  obtain ⟨j, hj⟩ := adist_exists s t
  have h1 := adist_le_pi s t
  rw [hj] at h1 ⊢
  have a1 := abs_le.1 h
  have a2 := abs_le.1 h1
  rcases lt_trichotomy (0 : ℝ) (2 * Real.pi * ((j - k : ℤ) : ℝ)) with h | h | h
  · have := two_pi_int h
    push_cast at this
    rw [abs_le]
    constructor
    · have := neg_abs_le (s - t + 2 * Real.pi * j); have := le_abs_self (s - t + 2 * Real.pi * j)
      linarith
    · have := le_abs_self (s - t + 2 * Real.pi * j)
      linarith
  · push_cast at h
    have : 2 * Real.pi * (j : ℝ) = 2 * Real.pi * k := by linarith
    rw [this]
  · have h' : 0 < 2 * Real.pi * ((k - j : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    have := two_pi_int h'
    push_cast at this
    have := neg_abs_le (s - t + 2 * Real.pi * j)
    have := le_abs_self (s - t + 2 * Real.pi * j)
    rw [abs_le]
    constructor <;> linarith

lemma adist_comm (s t : ℝ) : adist s t = adist t s := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := adist_exists t s
    rw [hk, ← abs_neg]
    convert adist_le s t (-k) using 2
    push_cast; ring
  · obtain ⟨k, hk⟩ := adist_exists s t
    rw [hk, ← abs_neg]
    convert adist_le t s (-k) using 2
    push_cast; ring

/-- the centres, sorted by their representative in `[0, 2π)` -/
lemma arc_sort (L : Finset V3) (ar : V3 → ℝ) (hL : L.Nonempty)
    (hd : ∀ B ∈ L, ∀ D ∈ L, B ≠ D → 0 < adist (ar B) (ar D)) :
    ∃ (m : ℕ) (u : Fin (m + 1) → V3) (s : Fin (m + 1) → ℝ) (c : Fin (m + 1) → ℤ),
      StrictMono s ∧ (∀ i, 0 ≤ s i ∧ s i < 2 * Real.pi) ∧ (∀ B, B ∈ L ↔ ∃ i, u i = B) ∧
      ∀ i, ar (u i) = s i + 2 * Real.pi * c i := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  let r : V3 → ℝ := fun B => toIcoMod hp 0 (ar B)
  have hr : ∀ B, ar B = r B + 2 * Real.pi * (toIcoDiv hp 0 (ar B) : ℤ) := by
    intro B
    have := toIcoMod_add_toIcoDiv_zsmul hp 0 (ar B)
    rw [zsmul_eq_mul] at this
    simp only [r]; linarith
  have hinj : Set.InjOn r L := by
    intro B hB D hD h
    by_contra hne
    have h1 := hd B hB D hD hne
    have h2 := adist_le (ar B) (ar D) (toIcoDiv hp 0 (ar D) - toIcoDiv hp 0 (ar B))
    have h3 : ar B - ar D + 2 * Real.pi *
        ((toIcoDiv hp 0 (ar D) - toIcoDiv hp 0 (ar B) : ℤ) : ℝ) = 0 := by
      have a := hr B
      have b := hr D
      rw [h] at a
      push_cast
      linarith
    rw [h3, abs_zero] at h2
    linarith
  obtain ⟨m, hm⟩ : ∃ m, L.card = m + 1 := ⟨L.card - 1, by have := hL.card_pos; omega⟩
  have hc : (L.image r).card = m + 1 := by rw [Finset.card_image_of_injOn hinj, hm]
  let s := (L.image r).orderEmbOfFin hc
  have hs : ∀ i, ∃ B ∈ L, r B = s i := fun i =>
    Finset.mem_image.1 ((L.image r).orderEmbOfFin_mem hc i)
  choose u hu hus using hs
  refine ⟨m, u, s, fun i => toIcoDiv hp 0 (ar (u i)), s.strictMono, ?_, ?_, ?_⟩
  · intro i
    have := toIcoMod_mem_Ico hp 0 (ar (u i))
    rw [← hus i]
    simpa using this
  · intro B
    constructor
    · intro hB
      have : r B ∈ Set.range s := by
        rw [Finset.range_orderEmbOfFin]
        exact_mod_cast Finset.mem_image_of_mem r hB
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hinj (hu i) hB ((hus i).trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact hu i
  · intro i
    rw [← hus i]
    exact hr _

/-- the steps between cyclically consecutive sorted centres -/
lemma arc_steps (m : ℕ) (s : Fin (m + 1) → ℝ) (hs : StrictMono s)
    (hr : ∀ i, 0 ≤ s i ∧ s i < 2 * Real.pi) :
    ∃ φ : Fin (m + 1) → ℝ, (∀ i, 0 < φ i) ∧ ∑ i, φ i = 2 * Real.pi ∧
      (∀ i, ∃ k : ℤ, φ i = s (i + 1) - s i + 2 * Real.pi * k) ∧
      ∀ i j, ∀ k : ℤ, 0 < s j - s i + 2 * Real.pi * k →
        φ i ≤ s j - s i + 2 * Real.pi * k ∧ (φ i = s j - s i + 2 * Real.pi * k → j = i + 1) := by
  have hp := Real.pi_pos
  refine ⟨fun i => s (i + 1) - s i + if i = Fin.last m then 2 * Real.pi else 0, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = Fin.last m
    · subst h
      have := hr (Fin.last m); have := hr (Fin.last m + 1)
      simp only [ite_true]; linarith
    · have := hs (Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 h))
      simp only [h, ite_false]; linarith
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have : ∑ i, s (i + 1) = ∑ i, s i := Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) s
    rw [this]; simp
  · intro i
    by_cases h : i = Fin.last m
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  · intro i j k hk
    have a := hr i
    have b := hr j
    have hk0 : 0 ≤ k := by
      by_contra hc
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith
    by_cases h : i = Fin.last m
    · subst h
      have hj := hs.monotone (Fin.le_last j)
      have h0 := hs.monotone (Fin.zero_le j)
      have hk1 : (1 : ℝ) ≤ k := by
        have : k ≠ 0 := by rintro rfl; simp at hk; linarith
        exact_mod_cast (by omega : 1 ≤ k)
      have : 2 * Real.pi ≤ 2 * Real.pi * k := by nlinarith
      simp only [ite_true, Fin.last_add_one]
      refine ⟨by linarith, fun e => ?_⟩
      exact hs.injective (by linarith)
    · simp only [h, ite_false, add_zero]
      have c := hr (i + 1)
      rcases hk0.eq_or_lt with h0 | h0
      · subst h0
        simp only [Int.cast_zero, mul_zero, add_zero] at hk ⊢
        have hij : i < j := hs.lt_iff_lt.1 (by linarith)
        have := hs.monotone (Fin.add_one_le_of_lt hij)
        exact ⟨by linarith, fun e => hs.injective (by linarith)⟩
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
        have : 2 * Real.pi ≤ 2 * Real.pi * k := by nlinarith
        exact ⟨by linarith, fun e => by exfalso; linarith⟩

theorem arcComb : ArcComb := by
  intro L ar ψ H hL
  have hp := Real.pi_pos
  obtain ⟨m, u, s, c, hs, hr, hu, har⟩ := arc_sort L ar hL
    (fun B hB D hD h => (abs_nonneg _).trans_lt (H.nest B hB D hD h))
  obtain ⟨φ, φpos, φsum, φk, φmin⟩ := arc_steps m s hs hr
  have hmem : ∀ i, u i ∈ L := fun i => (hu _).2 ⟨i, rfl⟩
  have uinj : Function.Injective u := by
    intro i j h
    have a := har i
    rw [h, har j] at a
    have x := hr i
    have y := hr j
    by_contra hne
    have hne' : s i ≠ s j := fun e => hne (hs.injective e)
    rcases lt_or_gt_of_ne hne' with g | g
    · have : 0 < 2 * Real.pi * ((c i - c j : ℤ) : ℝ) := by push_cast; linarith
      have := two_pi_int this
      push_cast at this; linarith
    · have : 0 < 2 * Real.pi * ((c j - c i : ℤ) : ℝ) := by push_cast; linarith
      have := two_pi_int this
      push_cast at this; linarith
  have ψp := fun i => H.ψ_pos _ (hmem i)
  have ψl := fun i => H.ψ_lt _ (hmem i)
  -- distances through the sorted representatives
  have dle : ∀ i j (x : ℝ) (k : ℤ), adist (ar (u i) + x) (ar (u j)) ≤
      |s i - s j + x + 2 * Real.pi * k| := by
    intro i j x k
    convert adist_le (ar (u i) + x) (ar (u j)) (k + c j - c i) using 2
    rw [har i, har j]; push_cast; ring
  have dex : ∀ i j (x : ℝ), ∃ k : ℤ, adist (ar (u i) + x) (ar (u j)) =
      |s i - s j + x + 2 * Real.pi * k| := by
    intro i j x
    obtain ⟨k, hk⟩ := adist_exists (ar (u i) + x) (ar (u j))
    refine ⟨k + c i - c j, hk.trans ?_⟩
    congr 1
    rw [har i, har j]; push_cast; ring
  have deq : ∀ i j (k : ℤ), 0 ≤ s j - s i + 2 * Real.pi * k → s j - s i + 2 * Real.pi * k ≤ Real.pi →
      adist (ar (u i)) (ar (u j)) = s j - s i + 2 * Real.pi * k := by
    intro i j k h0 h1
    have e : ar (u j) - ar (u i) + 2 * Real.pi * ((k + c i - c j : ℤ) : ℝ) =
        s j - s i + 2 * Real.pi * k := by
      rw [har i, har j]; push_cast; ring
    rw [adist_comm, adist_eq _ _ (k + c i - c j) (by rw [e, abs_of_nonneg h0]; exact h1), e,
      abs_of_nonneg h0]
  -- an overlap going forward is a step
  have key : ∀ i j (k : ℤ), 0 < s j - s i + 2 * Real.pi * k →
      s j - s i + 2 * Real.pi * k < ψ (u i) + ψ (u j) →
      j = i + 1 ∧ φ i = s j - s i + 2 * Real.pi * k := by
    intro i j k h0 h1
    have a := ψl i
    have b := ψl j
    obtain ⟨g1, g2⟩ := φmin i j k h0
    have hd := deq i j k h0.le (by linarith)
    have hij : i ≠ j := by
      rintro rfl
      have : 0 < 2 * Real.pi * (k : ℝ) := by linarith
      have := two_pi_int this
      linarith
    rcases g1.eq_or_lt with e | g
    · exact ⟨g2 e, e⟩
    exfalso
    obtain ⟨k', hk'⟩ := φk i
    have p := φpos i
    have d1 := deq i (i + 1) k' (by linarith) (by linarith)
    have d2 := deq (i + 1) j (k - k') (by push_cast; linarith) (by push_cast; linarith)
    push_cast at d2
    refine H.btw _ (hmem i) _ (hmem j) (uinj.ne hij) (by rw [hd]; exact h1) _ (hmem (i + 1))
      ?_ ?_ (by rw [d1, d2, hd]; ring)
    · intro e
      rw [uinj e] at hk'
      have : 0 < 2 * Real.pi * (k' : ℝ) := by linarith
      have := two_pi_int this
      linarith
    · intro e
      have e := uinj e
      rw [e] at hk'
      have : 0 < 2 * Real.pi * ((k - k' : ℤ) : ℝ) := by push_cast; linarith
      have := two_pi_int this
      push_cast at this
      linarith
  let P : Fin (m + 1) → Prop := fun i => φ i < ψ (u i) + ψ (u (i + 1))
  have Pne : ∀ i, P i → i ≠ i + 1 := by
    intro i hi e
    obtain ⟨k, hk⟩ := φk i
    have a := ψl i
    have b := ψl (i + 1)
    have p := φpos i
    rw [← e] at hk
    have : 0 < 2 * Real.pi * (k : ℝ) := by linarith
    have := two_pi_int this
    simp only [P] at hi
    linarith
  have Pd : ∀ i, P i → φ i = adist (ar (u i)) (ar (u (i + 1))) := by
    intro i hi
    obtain ⟨k, hk⟩ := φk i
    have a := ψl i
    have b := ψl (i + 1)
    have p := φpos i
    simp only [P] at hi
    rw [deq i (i + 1) k (by linarith) (by linarith), hk]
  have ov : ∀ i j, (u i ≠ u j ∧ adist (ar (u i)) (ar (u j)) < ψ (u i) + ψ (u j)) ↔
      ((P i ∧ j = i + 1) ∨ (P j ∧ i = j + 1)) := by
    intro i j
    constructor
    · rintro ⟨hne, h⟩
      obtain ⟨k, hk⟩ := dex i j 0
      rw [add_zero, add_zero] at hk
      have hpos : 0 < adist (ar (u i)) (ar (u j)) :=
        (abs_nonneg _).trans_lt (H.nest _ (hmem i) _ (hmem j) hne)
      rcases abs_cases (s i - s j + 2 * Real.pi * k) with ⟨e, _⟩ | ⟨e, _⟩
      · right
        obtain ⟨q1, q2⟩ := key j i k (by linarith) (by linarith)
        refine ⟨?_, q1⟩
        simp only [P]
        rw [← q1]; linarith
      · left
        obtain ⟨q1, q2⟩ := key i j (-k) (by push_cast; linarith) (by push_cast; linarith)
        refine ⟨?_, q1⟩
        push_cast at q2
        simp only [P]
        rw [← q1]; linarith
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨uinj.ne (Pne i h), by rw [← Pd i h]; exact h⟩
      · refine ⟨(uinj.ne (Pne j h)).symm, ?_⟩
        rw [adist_comm, ← Pd j h, add_comm]; exact h
  have excl : ∀ i j, ¬ ((P i ∧ j = i + 1) ∧ (P j ∧ i = j + 1)) := by
    rintro i j ⟨⟨h1, e1⟩, h2, e2⟩
    obtain ⟨k, hk⟩ := φk i
    obtain ⟨k', hk'⟩ := φk j
    simp only [P] at h1 h2
    rw [← e1] at hk h1
    rw [← e2] at hk' h2
    have a := ψl i
    have b := ψl j
    have p := φpos i
    have q := φpos j
    have : 0 < 2 * Real.pi * ((k + k' : ℤ) : ℝ) := by push_cast; linarith
    have := two_pi_int this
    push_cast at this
    linarith
  have nest' : ∀ i j (k : ℤ), ψ (u i) + |s i - s j + 2 * Real.pi * k| < ψ (u j) → False := by
    intro i j k h
    have hne : u i ≠ u j := by
      intro e
      rw [e] at h
      have := abs_nonneg (s i - s j + 2 * Real.pi * k)
      linarith
    have h1 := H.nest _ (hmem i) _ (hmem j) hne
    have h2 := dle i j 0 k
    rw [add_zero, add_zero] at h2
    have h3 := neg_abs_le (ψ (u i) - ψ (u j))
    linarith
  have hplus : ∀ i, (∀ E ∈ L, ψ E ≤ adist (ar (u i) + ψ (u i)) (ar E)) ↔ ¬ P i := by
    intro i
    constructor
    · intro h hP
      have h1 := h _ (hmem (i + 1))
      obtain ⟨k, hk⟩ := φk i
      have h2 := dle i (i + 1) (ψ (u i)) (-k)
      have h3 := H.nest _ (hmem i) _ (hmem (i + 1)) (uinj.ne (Pne i hP))
      rw [← Pd i hP] at h3
      have h4 := le_abs_self (ψ (u i) - ψ (u (i + 1)))
      have h5 : |s i - s (i + 1) + ψ (u i) + 2 * Real.pi * ((-k : ℤ) : ℝ)| < ψ (u (i + 1)) := by
        simp only [P] at hP
        push_cast
        rw [abs_lt]; constructor <;> linarith
      linarith
    · intro hP E hE
      obtain ⟨j, rfl⟩ := (hu E).1 hE
      by_contra hc
      push Not at hc
      obtain ⟨k, hk⟩ := dex i j (ψ (u i))
      rw [hk] at hc
      have h1 := abs_lt.1 hc
      by_cases h0 : 0 < s j - s i + 2 * Real.pi * ((-k : ℤ) : ℝ)
      · obtain ⟨q1, q2⟩ := key i j (-k) h0 (by push_cast; linarith)
        apply hP
        simp only [P]
        rw [← q1, q2]; push_cast; linarith
      · push_cast at h0
        refine nest' i j k ?_
        rw [abs_of_nonneg (by linarith)]
        linarith
  have hminus : ∀ i, (∀ E ∈ L, ψ E ≤ adist (ar (u (i + 1)) - ψ (u (i + 1))) (ar E)) ↔ ¬ P i := by
    intro i
    constructor
    · intro h hP
      have h1 := h _ (hmem i)
      obtain ⟨k, hk⟩ := φk i
      have h2 := dle (i + 1) i (-ψ (u (i + 1))) k
      rw [← sub_eq_add_neg] at h2
      have h3 := H.nest _ (hmem i) _ (hmem (i + 1)) (uinj.ne (Pne i hP))
      rw [← Pd i hP] at h3
      have h4 := neg_abs_le (ψ (u i) - ψ (u (i + 1)))
      have h5 : |s (i + 1) - s i + -ψ (u (i + 1)) + 2 * Real.pi * k| < ψ (u i) := by
        simp only [P] at hP
        rw [abs_lt]; constructor <;> linarith
      linarith
    · intro hP E hE
      obtain ⟨j, rfl⟩ := (hu E).1 hE
      by_contra hc
      push Not at hc
      obtain ⟨k, hk⟩ := dex (i + 1) j (-ψ (u (i + 1)))
      rw [sub_eq_add_neg, hk] at hc
      have h1 := abs_lt.1 hc
      by_cases h0 : 0 < s (i + 1) - s j + 2 * Real.pi * k
      · obtain ⟨q1, q2⟩ := key j (i + 1) k h0 (by linarith)
        have q1 := add_right_cancel q1
        subst q1
        apply hP
        simp only [P]
        linarith
      · refine nest' (i + 1) j k ?_
        rw [abs_of_nonpos (by linarith)]
        linarith
  have sumL : ∀ G : V3 → ℝ, ∑ B ∈ L, G B = ∑ i, G (u i) := by
    intro G
    have : L = Finset.univ.image u := by
      ext B; rw [hu B]; simp
    rw [this, Finset.sum_image (fun _ _ _ _ h => uinj h)]
  have shift : ∀ G : Fin (m + 1) → ℝ, ∑ i, G (i + 1) = ∑ i, G i := fun G =>
    Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) G
  refine ⟨m + 1, u, φ, fun i => decide (P i), Nat.succ_ne_zero _, uinj, hu, φpos, φsum, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i
    rw [rot_apply]
    obtain ⟨k, hk⟩ := φk i
    rw [← Real.cos_add_int_mul_two_pi _ (c (i + 1) - c i - k), hk, har, har]
    congr 1
    push_cast; ring
  · intro i hi
    rw [rot_apply]
    have hi : P i := by simpa using hi
    exact ⟨uinj.ne (Pne i hi), Pd i hi, hi⟩
  · intro i hi
    rw [rot_apply]
    have hi : ¬ P i := by simpa using hi
    exact not_lt.1 hi
  · intro F hF
    simp only [rot_apply, decide_eq_true_eq]
    rw [sumL]
    simp only [sumL]
    have h1 : ∀ i j, (if u i ≠ u j ∧ adist (ar (u i)) (ar (u j)) < ψ (u i) + ψ (u j)
        then F (u i) (u j) else 0) =
        (if j = i + 1 then (if P i then F (u i) (u (i + 1)) else 0) else 0) +
        (if i = j + 1 then (if P j then F (u j) (u (j + 1)) else 0) else 0) := by
      intro i j
      have hx := excl i j
      rw [if_congr (ov i j) rfl rfl]
      by_cases a : P i ∧ j = i + 1
      · have b : ¬ (P j ∧ i = j + 1) := fun b => hx ⟨a, b⟩
        have hb : (if i = j + 1 then (if P j then F (u j) (u (j + 1)) else 0) else 0) = 0 := by
          rw [← ite_and, ite_eq_right (fun h => b h.symm)]
        rw [hb, ite_eq_left (Or.inl a), ite_eq_left a.2, ite_eq_left a.1, a.2, add_zero]
      · have ha : (if j = i + 1 then (if P i then F (u i) (u (i + 1)) else 0) else 0) = 0 := by
          rw [← ite_and, ite_eq_right (fun h => a h.symm)]
        rw [ha, zero_add]
        by_cases b : P j ∧ i = j + 1
        · rw [ite_eq_left (Or.inr b), ite_eq_left b.2, ite_eq_left b.1, ← b.2, hF]
        · rw [ite_eq_right (not_or.2 ⟨a, b⟩), ← ite_and, ite_eq_right (fun h => b h.symm)]
    simp only [h1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j =>
      if i = j + 1 then (if P j then F (u j) (u (j + 1)) else 0) else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · intro F
    simp only [rot_apply, decide_eq_true_eq]
    rw [sumL]
    have h1 : ∀ i, (endCnt L ar ψ (u i) : ℝ) * F (u i) =
        (if ∀ E ∈ L, ψ E ≤ adist (ar (u i) + ψ (u i)) (ar E) then F (u i) else 0) +
        (if ∀ E ∈ L, ψ E ≤ adist (ar (u i) - ψ (u i)) (ar E) then F (u i) else 0) := by
      intro i
      unfold endCnt
      push_cast
      rw [add_mul, ite_mul, ite_mul, one_mul, zero_mul]
    simp only [h1, Finset.sum_add_distrib]
    rw [← shift (fun i => if ∀ E ∈ L, ψ E ≤ adist (ar (u i) - ψ (u i)) (ar E)
      then F (u i) else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_congr (hplus i) rfl rfl, if_congr (hminus i) rfl rfl]
    by_cases h : P i <;> simp [h]

end
end KeplerHand.Vol
