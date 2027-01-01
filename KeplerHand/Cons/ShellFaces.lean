module

public import KeplerHand.Contracts.ShellRegions
public import KeplerHand.Tri.Small

/-! Theorem 24.1, "Seven long edges": long sides of a face, and the angles of a triangle whose sides
are contacts except for one. -/

@[expose] public section

open Finset
open scoped RealInnerProductSpace
namespace KeplerHand
namespace Shell

/-! ### Scalar identities -/

theorem angX_swap12 (x y z : ℝ) : angX x y z = angX y x z := by
  unfold angX; rw [mul_comm x y, mul_comm (1 - x ^ 2)]

theorem angX_contact : angX (1 / 2) (1 / 2) (1 / 2) = Astar := by
  unfold angX Astar
  congr 1
  rw [show (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2) ^ 2) = (3 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

theorem F_contact : F (1 / 2) (1 / 2) (1 / 2) = 0 := by
  unfold F sig; rw [angX_contact]; ring

theorem F_cyc (x y z : ℝ) : F x y z = F y z x := by unfold F; ring
theorem F_swap12 (x y z : ℝ) : F x y z = F y x z := by
  unfold F; rw [angX_swap12 x y, angX_swap12 y z, angX_swap12 z x]; ring

/-- "The angles at the corners are `g(y), g(x), g(y), g(x)`": the two angles at an end of the diagonal
`x ≥ 0` add to `g(y)`, where `(1+x)(1+y) = 1`. -/
theorem two_ends {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    2 * angX x (1 / 2) (1 / 2) = g (1 / (1 + x) - 1) := by
  have hs : 0 < Real.sqrt (3 * (1 + x) * (1 - x)) := Real.sqrt_pos.2 (by nlinarith)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 3 * (1 + x) * (1 - x) by nlinarith)
  set s := Real.sqrt (3 * (1 + x) * (1 - x)) with hsd
  set c : ℝ := (1 - x) / s with hc
  have e1 : angX x (1 / 2) (1 / 2) = Real.arccos c := by
    unfold angX
    congr 1
    have : Real.sqrt ((1 - x ^ 2) * (1 - (1 / 2) ^ 2)) = s / 2 := by
      rw [show (1 - x ^ 2) * (1 - (1 / 2 : ℝ) ^ 2) = (s / 2) ^ 2 by rw [div_pow s, hs2]; ring,
        Real.sqrt_sq (by positivity)]
    rw [this, hc]; field_simp
    try ring
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hs.le
  have hcs : c ^ 2 = (1 - x) / (3 * (1 + x)) := by
    rw [hc, div_pow, hs2]
    have : (1 - x) ≠ 0 := by linarith
    have : (1 + x) ≠ 0 := by linarith
    field_simp
  have hc1 : c ^ 2 ≤ 1 / 3 := by
    rw [hcs, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hc1' : c ≤ 1 := by nlinarith
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) hc1'
  have hle : Real.arccos c ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 hc0
  rw [e1]
  have e2 : g (1 / (1 + x) - 1) = Real.arccos (2 * c ^ 2 - 1) := by
    unfold g angX
    congr 1
    rw [show (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2) ^ 2) = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), hcs]
    have : (1 + x) ≠ 0 := by linarith
    field_simp; ring
  rw [e2, ← Real.arccos_cos (x := 2 * Real.arccos c) (by linarith [Real.arccos_nonneg c]) (by linarith),
    Real.cos_two_mul, hcos]

/-! ### Long sides -/
variable {v : Fin 12 → V3} {T : SphereTri 12}

theorem Contact.symm {a b : Fin 12} (h : Contact v a b) : Contact v b a :=
  ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩

theorem mem_longSides {f e : Finset (Fin 12)} : e ∈ longSides v f ↔
    ∃ a b, e = {a, b} ∧ a ≠ b ∧ a ∈ f ∧ b ∈ f ∧ ¬ Contact v a b := by
  classical
  unfold longSides
  rw [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨h1, -⟩, a, b, rfl, h2, h3⟩
    exact ⟨a, b, rfl, h2, h1 (by simp), h1 (by simp), h3⟩
  · rintro ⟨a, b, rfl, h2, ha, hb, h3⟩
    exact ⟨⟨by simp [insert_subset_iff, ha, hb], card_pair h2⟩, a, b, rfl, h2, h3⟩

theorem pair_long {f : Finset (Fin 12)} {a b : Fin 12} (h : a ≠ b) (ha : a ∈ f) (hb : b ∈ f) :
    ({a, b} : Finset (Fin 12)) ∈ longSides v f ↔ ¬ Contact v a b := by
  rw [mem_longSides]
  constructor
  · rintro ⟨c, d, e, h1, -, -, h2⟩ hc
    have hc' : c ∈ ({a, b} : Finset (Fin 12)) := e ▸ by simp
    have hd' : d ∈ ({a, b} : Finset (Fin 12)) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at hc' hd'
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
    exacts [h1 rfl, h2 hc, h2 hc.symm, h1 rfl]
  · exact fun h' => ⟨a, b, rfl, h, ha, hb, h'⟩

theorem mem_longEdges {e : Finset (Fin 12)} : e ∈ longEdges v T ↔ ∃ f ∈ T.faces, e ∈ longSides v f := by
  classical exact mem_biUnion

theorem long_sub {f e : Finset (Fin 12)} (h : e ∈ longSides v f) : e ⊆ f ∧ e.card = 2 := by
  classical exact mem_powersetCard.1 (mem_filter.1 h).1

/-- A long edge is a long side of every face through it. -/
theorem long_of_sub {f f' e : Finset (Fin 12)} (h : e ∈ longSides v f) (h' : e ⊆ f') :
    e ∈ longSides v f' := by
  obtain ⟨a, b, rfl, h1, -, -, h2⟩ := mem_longSides.1 h
  exact mem_longSides.2 ⟨a, b, rfl, h1, h' (by simp), h' (by simp), h2⟩

/-- the corners of a face, starting from a given one -/
theorem face_from {f : Finset (Fin 12)} (hf : f ∈ T.faces) {x : Fin 12} (hx : x ∈ f) :
    ∃ a b, f = {x, a, b} ∧ x ≠ a ∧ a ≠ b ∧ x ≠ b := by
  have h := T.card_face f hf
  obtain ⟨a, b, hab, e⟩ := card_eq_two.1 (show (f.erase x).card = 2 by rw [card_erase_of_mem hx, h])
  have ha : a ∈ f.erase x := e ▸ by simp
  have hb : b ∈ f.erase x := e ▸ by simp
  exact ⟨a, b, by rw [← e, insert_erase hx], (ne_of_mem_erase ha).symm, hab, (ne_of_mem_erase hb).symm⟩

theorem angFace_corner {x a b : Fin 12} (h1 : x ≠ a) (h2 : a ≠ b) (h3 : x ≠ b) :
    angFace v x {x, a, b} = angX ⟪v x, v a⟫ ⟪v x, v b⟫ ⟪v a, v b⟫ := by
  unfold angFace
  have e : ({x, a, b} : Finset (Fin 12)).erase x = {a, b} :=
    erase_insert (by simp [h1, h3])
  have ea : ({a, b} : Finset (Fin 12)).erase a = {b} := erase_insert (by simp [h2])
  have eb : ({a, b} : Finset (Fin 12)).erase b = {a} := by
    rw [pair_comm]; exact erase_insert (by simp [h2.symm])
  rw [e, sum_pair h2, ea, eb, sum_singleton, sum_singleton, angX_swap12 ⟪v x, v b⟫,
    real_inner_comm (v a) (v b)]
  ring

/-- a face without long sides -/
theorem contacts_of_empty {f : Finset (Fin 12)} (h : longSides v f = ∅) {a b : Fin 12} (hab : a ≠ b)
    (ha : a ∈ f) (hb : b ∈ f) : Contact v a b := by
  by_contra hc
  have := (pair_long (v := v) hab ha hb).2 hc
  rw [h] at this; exact absurd this (notMem_empty _)

theorem angFace_empty {f : Finset (Fin 12)} (hf : f ∈ T.faces) (h : longSides v f = ∅) {x : Fin 12}
    (hx : x ∈ f) : angFace v x f = Astar := by
  obtain ⟨a, b, rfl, h1, h2, h3⟩ := face_from hf hx
  rw [angFace_corner h1 h2 h3, (contacts_of_empty h h1 (by simp) (by simp)).2,
    (contacts_of_empty h h3 (by simp) (by simp)).2, (contacts_of_empty h h2 (by simp) (by simp)).2, angX_contact]

/-- a face with exactly one long side `ab` -/
theorem face_one {f e : Finset (Fin 12)} (hf : f ∈ T.faces) (h : longSides v f = {e}) :
    ∃ a b c, f = {a, b, c} ∧ e = {a, b} ∧ a ≠ b ∧ Contact v a c ∧ Contact v b c := by
  have he : e ∈ longSides v f := h ▸ mem_singleton_self e
  obtain ⟨a, b, rfl, hab, ha, hb, hn⟩ := mem_longSides.1 he
  obtain ⟨c, hc⟩ : (f \ {a, b}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (long_sub he).1, T.card_face f hf, card_pair hab]; norm_num
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
  obtain ⟨hc, hca, hcb⟩ := hc
  have hfe : f = {a, b, c} := by
    symm
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb, hc]) ?_
    rw [T.card_face f hf, card_eq_three.2 ⟨a, b, c, hab, Ne.symm hca, Ne.symm hcb, rfl⟩]
  have key : ∀ x, x ∈ f → x ≠ c → (∃ y ∈ ({a, b} : Finset (Fin 12)), y ≠ x) → Contact v x c := by
    intro x hx hxc _
    by_contra hcon
    have := (pair_long (v := v) hxc hx hc).2 hcon
    rw [h, mem_singleton] at this
    have : c ∈ ({a, b} : Finset (Fin 12)) := this ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    tauto
  exact ⟨a, b, c, hfe, rfl, hab, key a ha (Ne.symm hca) ⟨b, by simp, hab.symm⟩,
    key b hb (Ne.symm hcb) ⟨a, by simp, hab⟩⟩

/-- the two faces through a long edge -/
theorem two_faces {e : Finset (Fin 12)} (h : e ∈ longEdges v T) :
    (T.faces.filter (e ⊆ ·)).card = 2 := by
  obtain ⟨f, hf, he⟩ := mem_longEdges.1 h
  exact T.edge_two f hf e (long_sub he).1 (long_sub he).2

end Shell
end KeplerHand
