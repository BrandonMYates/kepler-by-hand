module

public import KeplerHand.Contracts.ShellRegions

/-! Section 24, proof of Theorem 24.1, "Seven long edges: the count".

At the point `v` there are `t v` triangles and `(q v).card` quadrilaterals. Their angles leave few
possibilities. Counting corners gives just two points with one triangle and more than one
quadrilateral (`x₁ = 2` in the paper), and a point with three quadrilaterals and no triangle, all
of whose three neighbors are of that kind. -/

@[expose] public section

open Finset
namespace KeplerHand.Shell

variable {C : Fin 12 → Fin 12 → Prop} {P : Finset (Fin 12)} {t : Fin 12 → ℕ}
  {q : Fin 12 → Multiset ℝ} {w : Fin 12 → ℝ} {v u : Fin 12}

/-- quadrilateral angles at a point lie between `1.62` and `2.17` -/
theorem sum_range (m : Multiset ℝ) (h : ∀ θ ∈ m, 1.62 < θ ∧ θ < 2.17) :
    1.62 * (Multiset.card m : ℝ) ≤ m.sum ∧ m.sum ≤ 2.17 * (Multiset.card m : ℝ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    obtain ⟨h1, h2⟩ := ih fun θ hθ => h θ (Multiset.mem_cons_of_mem hθ)
    obtain ⟨h3, h4⟩ := h a (Multiset.mem_cons_self a m)
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    constructor <;> linarith

theorem pi_range : 6.2831 < 2 * Real.pi ∧ 2 * Real.pi < 6.2832 := by
  have := Real.pi_gt_d6; have := Real.pi_lt_d6
  constructor <;> linarith

/-- **Possible numbers** of triangles `m` and quadrilaterals `n` around an angle `r` that is left. -/
theorem fit (h : Consts) {m n : ℕ} {s r : ℝ} (hs : m * Astar + s = r)
    (h1 : 1.62 * (n : ℝ) ≤ s) (hr : r < 6.2832) :
    m ≤ 5 ∧ n ≤ 3 := by
  obtain ⟨a1, a2, -⟩ := h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · by_contra hc
    have : (6 : ℝ) ≤ m := by exact_mod_cast not_le.1 hc
    nlinarith
  · by_contra hc
    have : (4 : ℝ) ≤ n := by exact_mod_cast not_le.1 hc
    nlinarith

/-- the angles left at a point: `m` triangles and the quadrilaterals fill `r` -/
theorem Regions.fits (h : Consts) (R : Regions C P t q w) (v : Fin 12) (hv : v ∉ P ∨ 0 ≤ w v) :
    t v ≤ 5 ∧ Multiset.card (q v) ≤ 3 ∧
      1.62 * (Multiset.card (q v) : ℝ) ≤ (q v).sum ∧ (q v).sum ≤ 2.17 * (Multiset.card (q v) : ℝ) := by
  obtain ⟨h1, h2⟩ := sum_range (q v) (R.range v)
  have hp := pi_range
  have hs := R.sum v
  have := fit h (m := t v) (n := Multiset.card (q v)) (s := (q v).sum) rfl h1 (by
    split_ifs at hs with hvP
    · have := hv.resolve_left (not_not.2 hvP); linarith
    · linarith)
  exact ⟨this.1, this.2, h1, h2⟩

/-- Off the pentagon: three quadrilaterals, one triangle and three quadrilaterals, or two of each. -/
theorem Regions.off (h : Consts) (R : Regions C P t q w) (hv : v ∉ P) :
    (t v = 0 ∧ Multiset.card (q v) = 3) ∨ (t v = 1 ∧ Multiset.card (q v) = 3) ∨
      (t v = 2 ∧ Multiset.card (q v) = 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := R.fits h v (.inl hv)
  have hp := pi_range
  have hs := R.sum v
  rw [ite_eq_right hv] at hs
  obtain ⟨a1, a2, -⟩ := h
  generalize t v = m at *
  generalize Multiset.card (q v) = n at *
  interval_cases m <;> interval_cases n <;> first
    | (simp; done)
    | (exfalso; push_cast at hs h3 h4; linarith)

/-- At `o`: one triangle and one quadrilateral. -/
theorem Regions.at_o (h : Consts) (R : Regions C P t q w) (hv : v ∈ P) (h' : 3.10 < w v ∧ w v < 3.26) :
    t v = 1 ∧ Multiset.card (q v) = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := R.fits h v (.inr (by linarith))
  have hp := pi_range
  have hs := R.sum v
  rw [ite_eq_left hv] at hs
  obtain ⟨a1, a2, -⟩ := h
  generalize t v = m at *
  generalize Multiset.card (q v) = n at *
  interval_cases m <;> interval_cases n <;> first
    | (simp; done)
    | (exfalso; push_cast at hs h3 h4; linarith)

/-- At `b` and `c`: three triangles or two quadrilaterals. -/
theorem Regions.at_b (h : Consts) (R : Regions C P t q w) (hv : v ∈ P) (h' : 2.42 < w v ∧ w v < 2.65) :
    (t v = 3 ∧ Multiset.card (q v) = 0) ∨ (t v = 0 ∧ Multiset.card (q v) = 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := R.fits h v (.inr (by linarith))
  have hp := pi_range
  have hs := R.sum v
  rw [ite_eq_left hv] at hs
  obtain ⟨a1, a2, -⟩ := h
  generalize t v = m at *
  generalize Multiset.card (q v) = n at *
  interval_cases m <;> interval_cases n <;> first
    | (simp; done)
    | (exfalso; push_cast at hs h3 h4; linarith)

/-- At `a` and `d`: four contacts, and one or two triangles. -/
theorem Regions.at_a (h : Consts) (R : Regions C P t q w) (hv : v ∈ P) (h' : 1.62 < w v ∧ w v < 1.76) :
    (t v = 1 ∧ Multiset.card (q v) = 2) ∨ (t v = 2 ∧ Multiset.card (q v) = 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := R.fits h v (.inr (by linarith))
  have hp := pi_range
  have hs := R.sum v
  rw [ite_eq_left hv] at hs
  obtain ⟨a1, a2, -⟩ := h
  generalize t v = m at *
  generalize Multiset.card (q v) = n at *
  interval_cases m <;> interval_cases n <;> first
    | (simp; done)
    | (exfalso; push_cast at hs h3 h4; linarith)

/-- At a point with three quadrilaterals and no triangle each angle exceeds `2π - 2(2.17) > B + .03`. -/
theorem Regions.big (h : Consts) (R : Regions C P t q w) (hv : v ∉ P) (h0 : t v = 0)
    (h3 : Multiset.card (q v) = 3) {θ : ℝ} (hθ : θ ∈ q v) : Bs + 0.03 < θ := by
  have hs := R.sum v
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hθ
  have hc : Multiset.card m = 2 := by rw [hm, Multiset.card_cons] at h3; omega
  have := (sum_range m fun θ h => R.range v θ (by rw [hm]; exact Multiset.mem_cons_of_mem h)).2
  rw [ite_eq_right hv, h0, hm, Multiset.sum_cons] at hs
  rw [hc] at this
  have hp := pi_range
  obtain ⟨-, -, -, b2, -⟩ := h
  norm_num at hs this ⊢
  linarith

/-- Such a point has three neighbors, each with two quadrilateral angles below `B - .03`; off the
pentagon a neighbor has one triangle and three quadrilaterals. -/
theorem Regions.neighbors (h : Consts) (R : Regions C P t q w) (hv : v ∉ P) (h0 : t v = 0)
    (h3 : Multiset.card (q v) = 3) : ∃ S : Finset (Fin 12), S.card = 3 ∧ ∀ u ∈ S,
      2 ≤ Multiset.card (q u) ∧ (u ∉ P → t u = 1 ∧ Multiset.card (q u) = 3) := by
  obtain ⟨S, hS, hc⟩ := R.contacts v
  rw [h0, h3, ite_eq_right hv] at hc
  refine ⟨S, hc, fun u hu => ?_⟩
  obtain ⟨θ₁, θ₂, ψ₁, ψ₂, hq, m1, m2, a1, a2⟩ := R.adj v u ((hS u).1 hu) hv h0
  have b1 := R.big h hv h0 h3 m1
  have b2 := R.big h hv h0 h3 m2
  obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.1 hq
  have hc2 : Multiset.card (q u) = 2 + Multiset.card m := by
    rw [hm, Multiset.card_add]; rfl
  refine ⟨by omega, fun huP => ?_⟩
  have hr := (sum_range m fun θ h => R.range u θ (by
    rw [hm]; exact Multiset.mem_add.2 (.inr h))).2
  have hs := R.sum u
  have hsum : (q u).sum = ψ₁ + (ψ₂ + m.sum) := by rw [hm]; simp
  rw [ite_eq_right huP, hsum] at hs
  have hp := pi_range
  have hB : Bs = Real.pi - Astar := rfl
  rcases R.off h huP with ⟨ht, hk⟩ | hgood | ⟨ht, hk⟩
  · exfalso
    have : Multiset.card m = 1 := by omega
    rw [this] at hr
    rw [ht] at hs
    obtain ⟨-, -, -, b4, -⟩ := h
    norm_num at hs hr b1 b2 b4
    linarith
  · exact hgood
  · exfalso
    have : Multiset.card m = 0 := by omega
    rw [this] at hr
    rw [ht] at hs
    norm_num at hs hr b1 b2
    linarith

/-- the points counted by `x₁` -/
def X₁ (t : Fin 12 → ℕ) (q : Fin 12 → Multiset ℝ) : Finset (Fin 12) :=
  univ.filter fun v => t v = 1 ∧ 2 ≤ Multiset.card (q v)

/-- **Seven quadrilaterals.** -/
theorem countQuads (h : Consts) : CountQuads := by
  intro C t q w R ht
  have hT := R.total
  simp only [notMem_empty, ite_false, add_zero, sum_add_distrib] at hT
  -- `x₁ = 2`
  have e1 : (X₁ t q).card = 2 := by
    have : ∑ v, ((if t v = 1 ∧ 2 ≤ Multiset.card (q v) then 1 else 0) + 6)
        = ∑ v, (t v + 2 * Multiset.card (q v)) := sum_congr rfl fun v _ => by
      rcases R.off h (notMem_empty v) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter] at this
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    change (univ.filter _).card = 2
    omega
  -- two points with three contacts
  have e0 : (univ.filter fun v => t v = 0).card = 2 := by
    have : ∑ v, ((if t v = 0 then 1 else 0) + (t v + Multiset.card (q v))) = ∑ _v : Fin 12, 4 :=
      sum_congr rfl fun v _ => by
        rcases R.off h (notMem_empty v) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
    rw [sum_add_distrib, sum_add_distrib, ← card_filter] at this
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < (univ.filter fun v => t v = 0).card)
  have h0 := (mem_filter.1 hv).2
  have h3 : Multiset.card (q v) = 3 := by
    rcases R.off h (notMem_empty v) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  obtain ⟨S, hS, hN⟩ := R.neighbors h (notMem_empty v) h0 h3
  have : S ⊆ X₁ t q := fun u hu => mem_filter.2 ⟨mem_univ _, ((hN u hu).2 (notMem_empty u)).1, (hN u hu).1⟩
  have := card_le_card this
  omega

/-- **Five quadrilaterals and a pentagon.** -/
theorem countPent (h : Consts) : CountPent := by
  intro C t q w o a b c d nd R ht wa wd wb wc wo hbc hcb
  have hmem : ∀ v, v ∈ ({o, a, b, c, d} : Finset (Fin 12)) ↔ v = o ∨ v = a ∨ v = b ∨ v = c ∨ v = d :=
    fun v => by simp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nd
  obtain ⟨⟨oa, ob, oc, od⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := nd
  obtain ⟨t_o, qo⟩ := R.at_o h ((hmem o).2 (by simp)) wo
  have pa := R.at_a h ((hmem a).2 (by simp)) wa
  have pd := R.at_a h ((hmem d).2 (by simp)) wd
  have pb := R.at_b h ((hmem b).2 (by simp)) wb
  have pc := R.at_b h ((hmem c).2 (by simp)) wc
  -- `∑ v` splits into the pentagon and the seven other points
  have split : ∀ f : Fin 12 → ℕ, ∑ v, f v = (f o + (f a + (f b + (f c + f d)))) +
      ∑ v ∈ ({o, a, b, c, d} : Finset (Fin 12))ᶜ, f v := fun f => by
    rw [← sum_add_sum_compl ({o, a, b, c, d} : Finset (Fin 12)), sum_insert (by simp [*]),
      sum_insert (by simp [*]), sum_insert (by simp [*]), sum_insert (by simp [*]), sum_singleton]
  have hcard : ({o, a, b, c, d} : Finset (Fin 12))ᶜ.card = 7 := by
    rw [card_compl, card_insert_of_notMem (by simp [*]), card_insert_of_notMem (by simp [*]),
      card_insert_of_notMem (by simp [*]), card_insert_of_notMem (by simp [*]), card_singleton,
      Fintype.card_fin]
  have hq : ∑ v, Multiset.card (q v) = 20 := by
    have hT := R.total
    have h5 : ∑ v, (if v ∈ ({o, a, b, c, d} : Finset (Fin 12)) then 1 else 0) = 5 := by
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
      have := card_add_card_compl ({o, a, b, c, d} : Finset (Fin 12))
      rw [hcard, Fintype.card_fin] at this; omega
    rw [sum_add_distrib, sum_add_distrib, h5, ht] at hT
    omega
  have st := split t
  have sq := split fun v => Multiset.card (q v)
  rw [ht] at st
  rw [hq] at sq
  -- the seven other points
  have off : ∀ v ∈ ({o, a, b, c, d} : Finset (Fin 12))ᶜ, _ := fun v hv => R.off h (mem_compl.1 hv)
  have s0 : (({o, a, b, c, d} : Finset (Fin 12))ᶜ.filter fun v => t v = 0).card
      + (∑ v ∈ ({o, a, b, c, d} : Finset (Fin 12))ᶜ, t v
        + ∑ v ∈ ({o, a, b, c, d} : Finset (Fin 12))ᶜ, Multiset.card (q v)) = 28 := by
    rw [card_filter, ← sum_add_distrib, ← sum_add_distrib, ← Nat.mul_right_cancel_iff (m := 1)
      (by norm_num)]
    rw [sum_congr rfl (g := fun _ => 4) fun v hv => by
      rcases off v hv with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]]
    rw [sum_const, hcard]; rfl
  -- `b` and `c` make the same choice, and two quadrilaterals give too many points with three contacts
  obtain ⟨⟨tb, qb⟩, tc, qc⟩ : (t b = 3 ∧ Multiset.card (q b) = 0) ∧
      (t c = 3 ∧ Multiset.card (q c) = 0) := by
    rcases pb with pb | pb <;> rcases pc with pc | pc
    · exact ⟨pb, pc⟩
    · have := hbc (Multiset.card_eq_zero.1 pb.2); omega
    · have := hcb (Multiset.card_eq_zero.1 pc.2); omega
    · omega
  -- `x₁ = 2`
  have e1 : (X₁ t q).card = 2 := by
    have s1 : ∑ v ∈ ({o, a, b, c, d} : Finset (Fin 12))ᶜ,
          (if t v = 1 ∧ 2 ≤ Multiset.card (q v) then 1 else 0) + 7 * 6
        = ∑ v ∈ ({o, a, b, c, d} : Finset (Fin 12))ᶜ, t v
          + 2 * ∑ v ∈ ({o, a, b, c, d} : Finset (Fin 12))ᶜ, Multiset.card (q v) := by
      rw [← hcard, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v hv => by
        rcases off v hv with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have s2 := split fun v => if t v = 1 ∧ 2 ≤ Multiset.card (q v) then 1 else 0
    rw [← card_filter] at s2
    change (univ.filter _).card = 2
    rw [s2]
    have io : (if t o = 1 ∧ 2 ≤ Multiset.card (q o) then 1 else 0) = 0 := by simp [qo]
    have ib : (if t b = 1 ∧ 2 ≤ Multiset.card (q b) then 1 else 0) = 0 := by simp [qb]
    have ic : (if t c = 1 ∧ 2 ≤ Multiset.card (q c) then 1 else 0) = 0 := by simp [qc]
    -- `a` and `d` count when they have one triangle
    have ad : ∀ v, ((t v = 1 ∧ Multiset.card (q v) = 2) ∨ (t v = 2 ∧ Multiset.card (q v) = 1)) →
        (if t v = 1 ∧ 2 ≤ Multiset.card (q v) then 1 else 0) + 4 = t v + 2 * Multiset.card (q v) := by
      rintro v (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]
    have ia := ad a pa
    have id := ad d pd
    rw [io, ib, ic]
    omega
  -- a point off the pentagon with three quadrilaterals and no triangle
  obtain ⟨v, hv⟩ := card_pos.1 (by omega :
    0 < (({o, a, b, c, d} : Finset (Fin 12))ᶜ.filter fun v => t v = 0).card)
  obtain ⟨hvP, h0⟩ := mem_filter.1 hv
  have h3 : Multiset.card (q v) = 3 := by
    rcases off v hvP with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  obtain ⟨S, hS, hN⟩ := R.neighbors h (mem_compl.1 hvP) h0 h3
  have : S ⊆ X₁ t q := fun u hu => by
    obtain ⟨n1, n2⟩ := hN u hu
    refine mem_filter.2 ⟨mem_univ _, ?_, n1⟩
    by_cases huP : u ∈ ({o, a, b, c, d} : Finset (Fin 12))
    · rcases (hmem u).1 huP with rfl | rfl | rfl | rfl | rfl <;> omega
    · exact (n2 huP).1
  have := card_le_card this
  omega

end KeplerHand.Shell
