module

public import KeplerHand.Ch2Sum.Links

/-! Chapter 2, section 2: the coefficients `M*` through the counts `k`, `q`. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Ch2
open Lab
variable {n : ℕ}

theorem adj_of_face (T : SphereTri n) {i j k : Fin n} (hij : i ≠ j)
    (hf : ({i, j, k} : Finset (Fin n)) ∈ T.faces) : T.Adj i j :=
  ⟨hij, _, hf, by simp, by simp⟩
theorem adj_symm (T : SphereTri n) {i j : Fin n} (h : T.Adj i j) : T.Adj j i :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩

/-- A labelling is good as soon as every neighbor of an `F` is an `L`. -/
theorem good_of (T : SphereTri n) (l : Fin n → Lab)
    (h : ∀ i j, T.Adj i j → l i = F → l j = L) : GoodLab T l := by
  intro i j k hij hjk hik hf
  have a1 := adj_of_face T hij hf
  have hf' := hf
  rw [rot1] at hf'
  have a2 := adj_of_face T hjk hf'
  rw [rot1] at hf'
  have a3 := adj_of_face T hik.symm hf'
  have h1 := h _ _ a1
  have h2 := h _ _ a2
  have h3 := h _ _ a3
  have h1' := h _ _ (adj_symm T a1)
  have h2' := h _ _ (adj_symm T a2)
  have h3' := h _ _ (adj_symm T a3)
  generalize l i = x at *
  generalize l j = y at *
  generalize l k = z at *
  cases x <;> cases y <;> cases z <;> simp_all [Allowed]

theorem allowed_face {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v f}
    (hf : f ∈ T.faces) (hv : v ∈ f) :
    ∃ a b, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ f = {v, a, b} ∧ Allowed (l v) (l a) (l b) ∧
      facePrice l v f = price (l v) (l a) (l b) := by
  obtain ⟨a, b, h1, h2, h3, rfl⟩ := face_form T hf hv
  exact ⟨a, b, h1, h2, h3, rfl, hl v a b h1 h3 h2 hf, facePrice_eq l h1 h2 h3⟩

open Classical in
noncomputable def mixI (S : Fin n → Prop) (v : Fin n) (f : Finset (Fin n)) : ℝ :=
  if (∃ a ∈ f, a ≠ v ∧ S a) ∧ ∃ a ∈ f, a ≠ v ∧ ¬ S a then 1 else 0
open Classical in
noncomputable def allI (S : Fin n → Prop) (v : Fin n) (f : Finset (Fin n)) : ℝ :=
  if ∀ a ∈ f, a ≠ v → S a then 1 else 0

theorem allI_sum (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) :
    ∑ f ∈ T.faces.filter (v ∈ ·), allI S v f = pairs T S v := by
  classical
  unfold allI pairs
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, Finset.filter_filter]

theorem mixI_sum (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) :
    ∑ f ∈ T.faces.filter (v ∈ ·), mixI S v f = 2 * nbrs T S v - 2 * pairs T S v := by
  classical
  have h := count_split T S v
  have h' : ∑ f ∈ T.faces.filter (v ∈ ·), mixI S v f + 2 * (pairs T S v : ℝ)
      = 2 * nbrs T S v := by
    rw [← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_mul, ← h]
    unfold mixI
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, Finset.filter_filter]
    push_cast; rfl
  linarith

theorem mixI_val (S : Fin n → Prop) {v a b : Fin n} (hva : v ≠ a) (hvb : v ≠ b) :
    mixI S v {v, a, b} = by classical exact if (S a ∨ S b) ∧ (¬ S a ∨ ¬ S b) then 1 else 0 := by
  classical
  unfold mixI
  congr 1
  simp [hva.symm, hvb.symm]
theorem allI_val (S : Fin n → Prop) {v a b : Fin n} (hva : v ≠ a) (hvb : v ≠ b) :
    allI S v {v, a, b} = by classical exact if S a ∧ S b then 1 else 0 := by
  classical
  unfold allI
  congr 1
  simp [hva.symm, hvb.symm]

theorem price_low {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v} (hv : l v = L) :
    ∑ f ∈ T.faces.filter (v ∈ ·), facePrice l v f = 0.48 * T.deg v
      + 0.202 * nbrs T (l · = H) v + 0.0375 * pairs T (l · = H) v
      + 0.566 * nbrs T (l · = F) v := by
  have : ∀ f ∈ T.faces.filter (v ∈ ·), facePrice l v f = 0.48
      + (0.101 * mixI (l · = H) v f + 0.2395 * allI (l · = H) v f)
      + (0.283 * mixI (l · = F) v f + 0.566 * allI (l · = F) v f) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨a, b, h1, h2, h3, rfl, h4, h5⟩ := allowed_face hl hf.1 hf.2
    rw [h5, mixI_val _ h1 h2, mixI_val _ h1 h2, allI_val _ h1 h2, allI_val _ h1 h2]
    rw [hv] at h4 ⊢
    revert h4
    cases l a <;> cases l b <;> simp [Allowed, price] <;> norm_num
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, allI_sum, mixI_sum, Finset.sum_const,
    nsmul_eq_mul]
  unfold SphereTri.deg
  ring

theorem price_high {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v} (hv : l v = H) :
    ∑ f ∈ T.faces.filter (v ∈ ·), facePrice l v f = 0.38 * T.deg v
      + 0.330 * nbrs T (l · = H) v - 0.090 * pairs T (l · = H) v := by
  have : ∀ f ∈ T.faces.filter (v ∈ ·), facePrice l v f = 0.38
      + (0.165 * mixI (l · = H) v f + 0.24 * allI (l · = H) v f) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨a, b, h1, h2, h3, rfl, h4, h5⟩ := allowed_face hl hf.1 hf.2
    rw [h5, mixI_val _ h1 h2, allI_val _ h1 h2]
    rw [hv] at h4 ⊢
    revert h4
    cases l a <;> cases l b <;> simp [Allowed, price] <;> norm_num
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, allI_sum, mixI_sum, Finset.sum_const,
    nsmul_eq_mul]
  unfold SphereTri.deg
  ring

theorem price_F {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v} (hv : l v = F) :
    ∑ f ∈ T.faces.filter (v ∈ ·), facePrice l v f = 0.536 * T.deg v := by
  have : ∀ f ∈ T.faces.filter (v ∈ ·), facePrice l v f = 0.536 := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨a, b, h1, h2, h3, rfl, h4, h5⟩ := allowed_face hl hf.1 hf.2
    rw [h5]
    rw [hv] at h4 ⊢
    revert h4
    cases l a <;> cases l b <;> simp [Allowed, price]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  unfold SphereTri.deg; ring

/-- every price at a low corner is at most `.763` -/
theorem price_low_le {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v}
    (hv : l v = L) : ∑ f ∈ T.faces.filter (v ∈ ·), facePrice l v f ≤ 0.763 * T.deg v := by
  have : ∀ f ∈ T.faces.filter (v ∈ ·), facePrice l v f ≤ 0.763 := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨a, b, h1, h2, h3, rfl, h4, h5⟩ := allowed_face hl hf.1 hf.2
    rw [h5, hv]
    cases l a <;> cases l b <;> simp only [price] <;> norm_num
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold SphereTri.deg; linarith

/-- without `F` every price at a low corner is at most `.7195` -/
theorem price_low_le' {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l)
    (hF : ∀ v, l v ≠ F) {v}
    (hv : l v = L) : ∑ f ∈ T.faces.filter (v ∈ ·), facePrice l v f ≤ 0.7195 * T.deg v := by
  have : ∀ f ∈ T.faces.filter (v ∈ ·), facePrice l v f ≤ 0.7195 := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨a, b, h1, h2, h3, rfl, h4, h5⟩ := allowed_face hl hf.1 hf.2
    rw [h5, hv]
    have ha := hF a
    have hb := hF b
    revert ha hb
    cases l a <;> cases l b <;> simp [price] <;> norm_num
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold SphereTri.deg; linarith

theorem nbrs_le_card (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) (s : Finset (Fin n))
    (h : ∀ x, T.Adj v x → S x → x ∈ s) : nbrs T S v ≤ s.card := by
  classical
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact h x hx.1 hx.2

/-- (5) with a uniform bound on the coefficients -/
theorem sum5_absurd (h5 : Sum5) {p : Fin n → V3} {T : SphereTri n} {l : Fin n → Lab}
    (hp : IsLocal p) (hT : IsHullTri p T) {u : ℝ} (hu : U p ≤ u) (hu' : u ≤ 0.52)
    (hl : GoodLab T l) (m c : ℝ) (hm0 : 0 ≤ m) (hm : ∀ v, Mstar T l v ≤ m)
    (hc : c ≤ ∑ v, (wt (l v) - 1) * Y (T.deg v)) (hlt : m * u < B n + c) : False := by
  have h := h5 n p T l hp hT (hu.trans hu') hl
  have h1 : ∑ v, Mstar T l v * lift p v ≤ m * U p := by
    unfold U; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hm v) (lift_nonneg hp v)
  have h2 := mul_le_mul_of_nonneg_left hu hm0
  linarith

end KeplerHand.Ch2
