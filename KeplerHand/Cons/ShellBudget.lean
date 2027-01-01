module

public import KeplerHand.Cons.ShellAreaF

/-! Theorem 24.1, "The area budget": the areas of the twenty triangles add to `4π`; each triangle
with `j ≥ 1` long sides uses at least `jp + q(j-1)`, except that a triangle `NNV` may lack `p`, which
the triangle across its side `V` pays; hence `2pk + q(N₂ + 2N₃) ≤ 4π - 20σ < 1.541`, and `k = 6`, or
`k = 7` and `N₂ + 2N₃ ≤ 1`. -/

@[expose] public section

open Finset
open scoped RealInnerProductSpace
namespace KeplerHand.Shell

/-! ### One triangle -/

/-- `ε` is `1` for a long side, `ω` is `1` for a side `V` -/
def Kind (x ε ω : ℝ) : Prop := (x = 1 / 2 ∧ ε = 0 ∧ ω = 0) ∨
  ((-0.125 ≤ x ∧ x ≤ 0.207) ∧ ε = 1 ∧ ω = 0) ∨ ((-(1 / 2) < x ∧ x < -0.125) ∧ ε = 1 ∧ ω = 1)

/-- the amount assigned to a triangle with `j` long sides, `v` of them of type `V` -/
noncomputable def pay (j v : ℝ) : ℝ :=
  0.1025 * j + (if 2 ≤ j then 0.054 * (j - 1) + 0.1025 * v else -(0.1025 * v))

theorem pay_le {x y z e₁ e₂ e₃ w₁ w₂ w₃ : ℝ} (hx : Kind x e₁ w₁) (hy : Kind y e₂ w₂)
    (hz : Kind z e₃ w₃) (hs : -(3 / 8) < x + y + z)
    (tx : y = 1 / 2 → z = 1 / 2 → -(1 / 3) < x) (ty : x = 1 / 2 → z = 1 / 2 → -(1 / 3) < y)
    (tz : x = 1 / 2 → y = 1 / 2 → -(1 / 3) < z) :
    pay (e₁ + e₂ + e₃) (w₁ + w₂ + w₃) ≤ F x y z := by
  -- the six orders of the sides
  have r1 : F y z x = F x y z := F_rot x y z
  have r2 : F z x y = F x y z := (F_rot z x y).symm
  have s1 : F y x z = F x y z := F_swap x y z
  have s2 : F x z y = F x y z := by rw [← F_rot, F_swap, r1]
  have s3 : F z y x = F x y z := by rw [F_swap, r1]
  rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩ <;>
  rcases hy with ⟨rfl, rfl, rfl⟩ | ⟨hy, rfl, rfl⟩ | ⟨hy, rfl, rfl⟩ <;>
  rcases hz with ⟨rfl, rfl, rfl⟩ | ⟨hz, rfl, rfl⟩ | ⟨hz, rfl, rfl⟩
  · have k := F_NNN.ge
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNNS hz.1 hz.2).2
    rw [r2] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNNV (tz rfl rfl).le hz.2.le).2
    rw [r2] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNNS hy.1 hy.2).2
    rw [s1] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNSS hy.1 hy.2 hz.1 hz.2).2
    rw [r1] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNSV hy.1 hy.2 hz.1.le hz.2.le).2
    rw [r1] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNNV (ty rfl rfl).le hy.2.le).2
    rw [s1] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNSV hz.1 hz.2 hy.1.le hy.2.le).2
    rw [s3] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNVV hy.1.le hy.2.le hz.1.le hz.2.le).2
    rw [r1] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNNS hx.1 hx.2).2
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNSS hx.1 hx.2 hz.1 hz.2).2
    rw [s2] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNSV hx.1 hx.2 hz.1.le hz.2.le).2
    rw [s2] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNSS hx.1 hx.2 hy.1 hy.2).2
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tSSS hx hy hz).2
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tSSV hx hy ⟨hz.1.le, hz.2.le⟩).2
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNSV hx.1 hx.2 hy.1.le hy.2.le).2
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tSSV hx hz ⟨hy.1.le, hy.2.le⟩).2
    rw [s2] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tSVV hx ⟨hy.1.le, hy.2.le⟩ ⟨hz.1.le, hz.2.le⟩).2
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNNV (tx rfl rfl).le hx.2.le).2
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNSV hz.1 hz.2 hx.1.le hx.2.le).2
    rw [r2] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNVV hx.1.le hx.2.le hz.1.le hz.2.le).2
    rw [s2] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNSV hy.1 hy.2 hx.1.le hx.2.le).2
    rw [s1] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tSSV hy hz ⟨hx.1.le, hx.2.le⟩).2
    rw [r1] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tSVV hy ⟨hx.1.le, hx.2.le⟩ ⟨hz.1.le, hz.2.le⟩).2
    rw [s1] at k
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tNVV hx.1.le hx.2.le hy.1.le hy.2.le).2
    refine le_trans ?_ k; norm_num [pay]
  · have k := (tSVV hz ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩).2
    rw [r2] at k
    refine le_trans ?_ k; norm_num [pay]
  · exact absurd hs (by linarith [hx.2, hy.2, hz.2])

/-! ### The faces -/

variable {v : Fin 12 → V3} {T : SphereTri 12}

open Classical in
lemma inner_kind (hv : IsShell v) (hT : IsShellTri v T) {a b : Fin 12} (h : T.Adj a b) : ∃ ε ω : ℝ,
    Kind ⟪v a, v b⟫ ε ω ∧ (ε = if Contact v a b then 0 else 1) ∧
      (ω = if ⟪v a, v b⟫ < -0.125 then 1 else 0) := by
  have h1 := hT.dot_gt a b h
  rcases hv.gap a b h.1 with h2 | h2
  · refine ⟨0, 0, .inl ⟨h2, rfl, rfl⟩, ?_, ?_⟩
    · rw [if_pos (show Contact v a b from ⟨h.1, h2⟩)]
    · rw [if_neg]; rw [h2]; norm_num
  · have hc : ¬ Contact v a b := by rintro ⟨_, h3⟩; rw [h3] at h2; norm_num at h2
    rcases lt_or_ge ⟪v a, v b⟫ (-0.125) with h3 | h3
    · exact ⟨1, 1, .inr (.inr ⟨⟨h1, h3⟩, rfl, rfl⟩), by rw [if_neg hc], by rw [if_pos h3]⟩
    · exact ⟨1, 0, .inr (.inl ⟨⟨h3, h2⟩, rfl, rfl⟩), by rw [if_neg hc], by rw [if_neg h3.not_gt]⟩

/-- a pair of type `V` -/
def VPair (v : Fin 12 → V3) (e : Finset (Fin 12)) : Prop := ∃ a b, e = {a, b} ∧ a ≠ b ∧ ⟪v a, v b⟫ < -0.125
/-- a long pair -/
def LPair (v : Fin 12 → V3) (e : Finset (Fin 12)) : Prop := ∃ a b, e = {a, b} ∧ a ≠ b ∧ ¬ Contact v a b

lemma contact_symm {a b : Fin 12} : Contact v a b ↔ Contact v b a := by
  unfold Contact; rw [real_inner_comm, ne_comm]

lemma pair_eq {a b c d : Fin 12} (h : ({a, b} : Finset (Fin 12)) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  revert h; revert a b c d; decide

lemma vpair_iff {a b : Fin 12} (hab : a ≠ b) : VPair v {a, b} ↔ ⟪v a, v b⟫ < -0.125 := by
  constructor
  · rintro ⟨c, d, h, _, h1⟩
    rcases pair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · rwa [real_inner_comm]
  · exact fun h => ⟨a, b, rfl, hab, h⟩
lemma lpair_iff {a b : Fin 12} (hab : a ≠ b) : LPair v {a, b} ↔ ¬ Contact v a b := by
  constructor
  · rintro ⟨c, d, h, _, h1⟩
    rcases pair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · rwa [contact_symm]
  · exact fun h => ⟨a, b, rfl, hab, h⟩

lemma sum_pairs {a b c : Fin 12} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (φ : Finset (Fin 12) → ℝ) :
    ∑ e ∈ ({a, b, c} : Finset (Fin 12)).powersetCard 2, φ e = φ {a, b} + φ {b, c} + φ {c, a} := by
  have h : ({a, b, c} : Finset (Fin 12)).powersetCard 2 = {{a, b}, {b, c}, {c, a}} := by
    revert a b c; decide
  have n1 : ({a, b} : Finset (Fin 12)) ∉ ({{b, c}, {c, a}} : Finset (Finset (Fin 12))) := by
    revert a b c; decide
  have n2 : ({b, c} : Finset (Fin 12)) ∉ ({{c, a}} : Finset (Finset (Fin 12))) := by
    revert a b c; decide
  rw [h, sum_insert n1, sum_insert n2, sum_singleton]; ring

lemma face_three {f : Finset (Fin 12)} (hf : f ∈ T.faces) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ f = {a, b, c} := by
  obtain ⟨a, b, c, h1, h2, h3, h⟩ := card_eq_three.1 (T.card_face f hf)
  exact ⟨a, b, c, h1, h3, h2, h⟩

/-- the area excess of a face -/
noncomputable def exc (v : Fin 12 → V3) (f : Finset (Fin 12)) : ℝ :=
  ∑ x ∈ f, angFace v x f - Real.pi - sig

lemma angFace_eq {x a b : Fin 12} (h1 : x ≠ a) (h2 : x ≠ b) (h3 : a ≠ b) :
    angFace v x {x, a, b} = angX ⟪v x, v a⟫ ⟪v x, v b⟫ ⟪v a, v b⟫ := by
  unfold angFace
  have e : ({x, a, b} : Finset (Fin 12)).erase x = {a, b} := by
    rw [erase_insert]; simp [h1, h2]
  have ea : ({a, b} : Finset (Fin 12)).erase a = {b} := by rw [erase_insert]; simpa using h3
  have eb : ({a, b} : Finset (Fin 12)).erase b = {a} := by rw [pair_comm, erase_insert]; simpa using h3.symm
  rw [e, sum_pair h3, ea, eb, sum_singleton, sum_singleton, angX_swap ⟪v x, v b⟫,
    real_inner_comm (v a) (v b)]; ring

lemma exc_eq {a b c : Fin 12} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    exc v {a, b, c} = F ⟪v a, v b⟫ ⟪v b, v c⟫ ⟪v c, v a⟫ := by
  unfold exc F
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc, angFace_eq hab hac hbc,
    show ({a, b, c} : Finset (Fin 12)) = {b, c, a} by rw [insert_comm, pair_comm a c],
    angFace_eq hbc hab.symm hac.symm,
    show ({b, c, a} : Finset (Fin 12)) = {c, a, b} by rw [insert_comm, pair_comm b a],
    angFace_eq hac.symm hbc.symm hab,
    real_inner_comm (v c) (v a), real_inner_comm (v b) (v a), real_inner_comm (v c) (v b)]
  rw [angX_swap ⟪v b, v a⟫ ⟪v c, v a⟫, angX_swap ⟪v c, v b⟫ ⟪v b, v a⟫, angX_swap ⟪v c, v a⟫ ⟪v c, v b⟫]
  ring

lemma card20 (T : SphereTri 12) : T.faces.card = 20 := by have := T.card_faces; omega

/-- "The areas of the twenty triangles add to `4π`." -/
theorem exc_sum (hT : IsShellTri v T) : ∑ f ∈ T.faces, exc v f = 4 * Real.pi - 20 * sig := by
  have h : ∑ f ∈ T.faces, ∑ x ∈ f, angFace v x f = 24 * Real.pi := by
    have : ∑ f ∈ T.faces, ∑ x ∈ f, angFace v x f = ∑ x, ∑ f ∈ T.faces.filter (x ∈ ·), angFace v x f :=
      sum_comm' (by intro f x; simp)
    rw [this, sum_congr rfl fun x _ => hT.angle_sum x]; simp; ring
  unfold exc
  rw [sum_sub_distrib, sum_sub_distrib, h]; simp only [sum_const, card20, nsmul_eq_mul]; push_cast; ring

theorem areaSum : AreaSum := fun v _ _ hT =>
  ⟨exc v, fun _ _ _ h1 h2 h3 _ => exc_eq h1 h2 h3, exc_sum hT⟩

open Classical in
/-- the number of long sides and of sides `V` of a face -/
lemma longSides_card (f : Finset (Fin 12)) :
    ((longSides v f).card : ℝ) = ∑ e ∈ f.powersetCard 2, if LPair v e then (1 : ℝ) else 0 := by
  unfold longSides LPair; rw [card_filter]; push_cast; exact sum_congr rfl fun e _ => by congr

open Classical in
noncomputable def nV (v : Fin 12 → V3) (f : Finset (Fin 12)) : ℝ :=
  ∑ e ∈ f.powersetCard 2, if VPair v e then (1 : ℝ) else 0

theorem face_pay (hv : IsShell v) (hT : IsShellTri v T) {f : Finset (Fin 12)} (hf : f ∈ T.faces) :
    pay (longSides v f).card (nV v f) ≤ exc v f := by
  classical
  obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := face_three hf
  have A : ∀ x y, x ≠ y → x ∈ ({a, b, c} : Finset (Fin 12)) → y ∈ ({a, b, c} : Finset (Fin 12)) → T.Adj x y :=
    fun x y h hx hy => ⟨h, _, hf, hx, hy⟩
  obtain ⟨e₁, w₁, k₁, p₁, q₁⟩ := inner_kind hv hT (A a b hab (by simp) (by simp))
  obtain ⟨e₂, w₂, k₂, p₂, q₂⟩ := inner_kind hv hT (A b c hbc (by simp) (by simp))
  obtain ⟨e₃, w₃, k₃, p₃, q₃⟩ := inner_kind hv hT (A c a hac.symm (by simp) (by simp))
  have hf2 : ({b, c, a} : Finset (Fin 12)) ∈ T.faces := by
    rwa [show ({b, c, a} : Finset (Fin 12)) = {a, b, c} by rw [insert_comm a b, pair_comm a c]]
  have hf3 : ({c, a, b} : Finset (Fin 12)) ∈ T.faces := by
    rwa [show ({c, a, b} : Finset (Fin 12)) = {a, b, c} by rw [insert_comm c a, pair_comm c b]]
  have key := pay_le k₁ k₂ k₃ (hT.sum_gt a b c hf) (fun h1 h2 => hT.third_gt a b c hf h2 h1)
    (fun h1 h2 => hT.third_gt b c a hf2 h1 h2) (fun h1 h2 => hT.third_gt c a b hf3 h2 h1)
  rw [exc_eq hab hbc hac, longSides_card, nV, sum_pairs hab hbc hac, sum_pairs hab hbc hac]
  simp only [lpair_iff hab, lpair_iff hbc, lpair_iff hac.symm, vpair_iff hab, vpair_iff hbc, vpair_iff hac.symm,
    ite_not]
  rwa [← p₁, ← p₂, ← p₃, ← q₁, ← q₂, ← q₃]

/-! ### Edges and faces -/

/-- the edges of the triangulation -/
def Ed (T : SphereTri 12) : Finset (Finset (Fin 12)) := T.faces.biUnion (·.powersetCard 2)

lemma mem_Ed {e : Finset (Fin 12)} : e ∈ Ed T ↔ e.card = 2 ∧ ∃ f ∈ T.faces, e ⊆ f := by
  simp only [Ed, mem_biUnion, mem_powersetCard]; constructor
  · rintro ⟨f, hf, h1, h2⟩; exact ⟨h2, f, hf, h1⟩
  · rintro ⟨h2, f, hf, h1⟩; exact ⟨f, hf, h1, h2⟩

lemma Ed_two {e : Finset (Fin 12)} (he : e ∈ Ed T) : (T.faces.filter (e ⊆ ·)).card = 2 := by
  obtain ⟨h2, f, hf, h⟩ := mem_Ed.1 he; exact T.edge_two f hf e h h2

lemma sum_flip (φ : Finset (Fin 12) → Finset (Fin 12) → ℝ) :
    ∑ f ∈ T.faces, ∑ e ∈ f.powersetCard 2, φ e f = ∑ e ∈ Ed T, ∑ f ∈ T.faces.filter (e ⊆ ·), φ e f := by
  refine sum_comm' ?_
  intro f e
  simp only [mem_powersetCard, mem_filter, mem_Ed]
  constructor
  · rintro ⟨hf, h, h2⟩; exact ⟨⟨hf, h⟩, h2, f, hf, h⟩
  · rintro ⟨⟨hf, h⟩, h2, _⟩; exact ⟨hf, h, h2⟩

/-- there are `30` edges -/
theorem Ed_card (T : SphereTri 12) : (Ed T).card = 30 := by
  have h := sum_flip (T := T) (fun _ _ => 1)
  rw [sum_congr rfl (g := fun _ => (3 : ℝ)) (fun f hf => by
      rw [sum_const, card_powersetCard, T.card_face f hf]; norm_num [Nat.choose]),
    sum_congr rfl (g := fun _ => (2 : ℝ)) (s₂ := Ed T) (fun e he => by
      rw [sum_const, Ed_two he]; norm_num)] at h
  simp only [sum_const, card20, nsmul_eq_mul] at h
  have : ((Ed T).card : ℝ) = 30 := by push_cast at h; linarith
  exact_mod_cast this

open Classical in
lemma longEdges_eq : longEdges v T = (Ed T).filter (LPair v) := by
  ext e
  simp only [longEdges, longSides, Ed, mem_biUnion, mem_filter, LPair]
  constructor
  · rintro ⟨f, hf, h1, h2⟩; exact ⟨⟨f, hf, h1⟩, h2⟩
  · rintro ⟨⟨f, hf, h1⟩, h2⟩; exact ⟨f, hf, h1, h2⟩

/-- `∑ j = 2k` -/
theorem sum_long : ∑ f ∈ T.faces, ((longSides v f).card : ℝ) = 2 * (longEdges v T).card := by
  classical
  rw [sum_congr rfl fun f _ => longSides_card f, sum_flip (fun e _ => if LPair v e then 1 else 0),
    sum_congr rfl (g := fun e => 2 * if LPair v e then (1 : ℝ) else 0) (fun e he => by
      rw [sum_const, Ed_two he]; simp), ← mul_sum, longEdges_eq, card_filter]
  push_cast; rfl

/-- "There are at most `24` contacts, so `k ≥ 6`." -/
theorem six_le (h4 : ShellFour) (hv : IsShell v) : 6 ≤ (longEdges v T).card := by
  classical
  have h30 := Ed_card T
  have hsplit := card_filter_add_card_filter_not (s := Ed T) (LPair v)
  rw [← longEdges_eq, h30] at hsplit
  -- contacts, counted twice as ordered pairs
  set P : Finset (Fin 12 × Fin 12) := univ.filter fun p => p.2 ≠ p.1 ∧ ⟪v p.1, v p.2⟫ = 1 / 2 with hP
  have hP48 : P.card ≤ 48 := by
    have : P.card = ∑ i, (univ.filter fun j => j ≠ i ∧ ⟪v i, v j⟫ = 1 / 2).card := by
      simp only [hP, card_filter, ← univ_product_univ, sum_product]
    rw [this]
    exact (sum_le_sum fun i _ => h4 v hv i).trans (by simp)
  have hfib : ((Ed T).filter fun e => ¬ LPair v e).card * 2 ≤ P.card := by
    set E := (Ed T).filter fun e => ¬ LPair v e with hE
    suffices h : ∀ e ∈ E, 2 ≤ (P.filter fun p => ({p.1, p.2} : Finset (Fin 12)) = e).card by
      calc E.card * 2 = ∑ _e ∈ E, 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ e ∈ E, (P.filter fun p => ({p.1, p.2} : Finset (Fin 12)) = e).card := sum_le_sum h
        _ = (E.biUnion fun e => P.filter fun p => ({p.1, p.2} : Finset (Fin 12)) = e).card := by
          rw [card_biUnion]
          intro x _ y _ hxy
          rw [Function.onFun, disjoint_left]
          intro p h1 h2
          exact hxy ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
        _ ≤ P.card := card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
    intro e he
    rw [hE, mem_filter, mem_Ed] at he
    obtain ⟨⟨h2, _⟩, hn⟩ := he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
    rw [lpair_iff hab, not_not] at hn
    have : ({(a, b), (b, a)} : Finset (Fin 12 × Fin 12)) ⊆ P.filter fun p => ({p.1, p.2} : Finset (Fin 12)) = {a, b} := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp only [hP, mem_filter, mem_univ, true_and, and_true]; exact ⟨hab.symm, hn.2⟩
      · simp only [hP, mem_filter, mem_univ, true_and]; exact ⟨⟨hab, (contact_symm.1 hn).2⟩, pair_comm _ _⟩
    refine le_trans ?_ (card_le_card this)
    rw [card_pair]; simp [hab]
  omega

/-- the loss at a triangle `NNV` is covered by the triangle across its side `V` -/
theorem v_pays (hd : Diag) (hv : IsShell v) (hT : IsShellTri v T) :
    0 ≤ ∑ f ∈ T.faces, (if 2 ≤ (longSides v f).card then nV v f else -nV v f) := by
  classical
  have e : ∀ f ∈ T.faces, (if 2 ≤ (longSides v f).card then nV v f else -nV v f) =
      ∑ e ∈ f.powersetCard 2, (if VPair v e then (1 : ℝ) else 0) * (if 2 ≤ (longSides v f).card then 1 else -1) := by
    intro f _; rw [← sum_mul]; unfold nV; split_ifs <;> ring
  rw [sum_congr rfl e, sum_flip (fun e f => (if VPair v e then (1 : ℝ) else 0) * (if 2 ≤ (longSides v f).card then 1 else -1))]
  refine sum_nonneg fun e he => ?_
  rw [← mul_sum]
  by_cases hV : VPair v e
  swap
  · simp [hV]
  rw [if_pos hV, one_mul]
  obtain ⟨f, g, hfg, hs⟩ := card_eq_two.1 (Ed_two he)
  rw [hs, sum_pair hfg]
  -- not both triangles on `e` have only one long side
  have key : 2 ≤ (longSides v f).card ∨ 2 ≤ (longSides v g).card := by
    by_contra hc
    push Not at hc
    obtain ⟨a, b, rfl, hab, hlt⟩ := hV
    have thd : ∀ f ∈ T.faces, ({a, b} : Finset (Fin 12)) ⊆ f → (longSides v f).card < 2 →
        ∃ c, f = {a, b, c} ∧ Contact v a c ∧ Contact v b c := by
      intro f hf hsub hl
      obtain ⟨c, hc⟩ : ∃ c, f \ {a, b} = {c} := card_eq_one.1 (by
        rw [card_sdiff_of_subset hsub, T.card_face f hf, card_pair hab])
      have hfe : f = {a, b, c} := by
        rw [← union_sdiff_of_subset hsub, hc]; ext x; simp
      have hcn : c ∉ ({a, b} : Finset (Fin 12)) := by
        have : c ∈ f \ {a, b} := by rw [hc]; simp
        exact (mem_sdiff.1 this).2
      simp only [mem_insert, mem_singleton, not_or] at hcn
      have hL : ((longSides v f).card : ℝ) < 2 := by exact_mod_cast hl
      rw [longSides_card, hfe, sum_pairs hab (Ne.symm hcn.2) (Ne.symm hcn.1)] at hL
      have hnc : ¬ Contact v a b := by rintro ⟨_, h⟩; rw [h] at hlt; norm_num at hlt
      rw [if_pos ((lpair_iff hab).2 hnc)] at hL
      refine ⟨c, hfe, ?_, ?_⟩
      · by_contra h
        have h' : ¬ Contact v c a := by rwa [contact_symm]
        rw [if_pos ((lpair_iff hcn.1).2 h')] at hL
        split_ifs at hL <;> norm_num at hL
      · by_contra h
        rw [if_pos ((lpair_iff (Ne.symm hcn.2)).2 h)] at hL
        split_ifs at hL <;> norm_num at hL
    have mf : f ∈ T.faces.filter (({a, b} : Finset (Fin 12)) ⊆ ·) := by rw [hs]; simp
    have mg : g ∈ T.faces.filter (({a, b} : Finset (Fin 12)) ⊆ ·) := by rw [hs]; simp
    rw [mem_filter] at mf mg
    obtain ⟨c, rfl, c1, c2⟩ := thd f mf.1 mf.2 hc.1
    obtain ⟨d, rfl, d1, d2⟩ := thd g mg.1 mg.2 hc.2
    have hcd : c ≠ d := by rintro rfl; exact hfg rfl
    have := hd v T hv hT a b c d hab hcd mf.1 mg.1 c1 c2 d1 d2
    linarith
  rcases key with h | h <;> rw [if_pos h] <;> split_ifs <;> norm_num

lemma long_le (f : Finset (Fin 12)) (hf : f ∈ T.faces) : (longSides v f).card ≤ 3 := by
  classical
  unfold longSides
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard, T.card_face f hf]; decide

/-- the displayed inequality, `p = .1025`, `q = .054` -/
theorem budget_ineq (hd : Diag) (hv : IsShell v) (hT : IsShellTri v T) :
    2 * 0.1025 * ((longEdges v T).card : ℝ) + 0.054 * ((N v T 2 : ℝ) + 2 * N v T 3) ≤ 4 * Real.pi - 20 * sig := by
  classical
  rw [← exc_sum hT]
  refine le_trans ?_ (sum_le_sum fun f hf => face_pay hv hT hf)
  have hN : ∀ j, (N v T j : ℝ) = ∑ f ∈ T.faces, if (longSides v f).card = j then (1 : ℝ) else 0 := by
    intro j; unfold N; rw [card_filter]; push_cast; exact sum_congr rfl fun e _ => by congr
  have e : ∀ f ∈ T.faces, pay (longSides v f).card (nV v f) = 0.1025 * ((longSides v f).card : ℝ)
      + 0.054 * ((if (longSides v f).card = 2 then (1 : ℝ) else 0) + 2 * if (longSides v f).card = 3 then (1 : ℝ) else 0)
      + 0.1025 * (if 2 ≤ (longSides v f).card then nV v f else -nV v f) := by
    intro f hf
    have := long_le (v := v) f hf
    unfold pay
    interval_cases h : (longSides v f).card <;> norm_num <;> ring
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib,
    ← mul_sum, sum_long, ← hN, ← hN]
  linarith [v_pays hd hv hT]

/-- **"It follows that `k = 6`, or `k = 7` and `N₂ + 2N₃ ≤ 1`."** -/
theorem budget (h4 : ShellFour) (hd : Diag) : Budget := by
  intro v T hv hT
  have h1 := budget_ineq hd hv hT
  have h2 := consts.2.2.2.2.2.2.2
  have h3 := six_le (T := T) h4 hv
  have h5 : (longEdges v T).card < 8 := by
    by_contra h
    have : (8 : ℝ) ≤ (longEdges v T).card := by exact_mod_cast not_lt.1 h
    have : (0 : ℝ) ≤ (N v T 2 : ℝ) + 2 * N v T 3 := by positivity
    linarith
  rcases Nat.lt_or_ge (longEdges v T).card 7 with h | h
  · left; omega
  · right
    have h7 : (longEdges v T).card = 7 := by omega
    refine ⟨h7, ?_⟩
    rw [h7] at h1
    by_contra hc
    have : (2 : ℝ) ≤ (N v T 2 : ℝ) + 2 * N v T 3 := by exact_mod_cast not_le.1 hc
    push_cast at h1; linarith

end KeplerHand.Shell
