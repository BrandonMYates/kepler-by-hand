module

public import KeplerHand.Ch6.Sum

/-! Chapter 6, Section 2: the formulas for the prices at an isolated, a marked and an
unmarked vertex, for any marked list of faces in which every edge is on two faces. -/

@[expose] public section

open Finset
namespace KeplerHand.Ch6
open Ch2 (Lab)
open Ch2.Lab

/-- the degree `d` -/
def dF (F : Finset (Finset (Fin 13))) (i : Fin 13) : ℕ := (F.filter (i ∈ ·)).card
/-- `k`: the marked neighbors, including the isolated one -/
def kF (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (i : Fin 13) : ℕ :=
  (univ.filter fun a => a ≠ i ∧ l a ≠ L ∧ ∃ f ∈ F, i ∈ f ∧ a ∈ f).card
/-- `r`: the consecutive marked pairs in the link, that is the faces at `i` whose other two
vertices are marked -/
def rF (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (i : Fin 13) : ℕ :=
  ((F.filter (i ∈ ·)).filter fun f => ∀ a ∈ f, a ≠ i → l a ≠ L).card

/-- Every face has three vertices and every edge is on two faces. -/
def Closed (F : Finset (Finset (Fin 13))) : Prop := (∀ f ∈ F, f.card = 3) ∧
  ∀ i a, a ≠ i → (∃ f ∈ F, i ∈ f ∧ a ∈ f) → ((F.filter (i ∈ ·)).filter (a ∈ ·)).card = 2

/-- The face list of a triangulation of the sphere has this property. -/
lemma closed_of_iso (T : SphereTri 13) {F : Finset (Finset (Fin 13))} (σ : Equiv.Perm (Fin 13))
    (hσ : T.faces = F.image (·.image σ)) : Closed F := by
  have hinj : Function.Injective (fun f : Finset (Fin 13) => f.image σ) :=
    image_injective σ.injective
  have hm : ∀ f ∈ F, f.image σ ∈ T.faces := fun f hf => hσ ▸ mem_image_of_mem _ hf
  refine ⟨fun f hf => ?_, fun i a hai => ?_⟩
  · have := T.card_face _ (hm f hf)
    rwa [card_image_of_injective _ σ.injective] at this
  · rintro ⟨f, hf, hi, ha⟩
    have h := T.edge_two _ (hm f hf) {σ i, σ a} (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_image_of_mem _ (by assumption))
      (card_pair (σ.injective.ne hai.symm))
    have e : T.faces.filter (({σ i, σ a} : Finset (Fin 13)) ⊆ ·) =
        ((F.filter (i ∈ ·)).filter (a ∈ ·)).image (·.image σ) := by
      rw [hσ, filter_image, filter_filter]; congr 1
      ext f; simp [insert_subset_iff]
    rwa [e, card_image_of_injective _ hinj] at h

/-- the number of marked other vertices in a face -/
def nF (l : Fin 13 → Lab) (i : Fin 13) (f : Finset (Fin 13)) : ℕ :=
  ((f.erase i).filter fun a => l a ≠ L).card

/-- "there are `r` faces with two marked neighbors and `2(k-r)` with just one": both together say
that the marked neighbors, counted by faces, are `2k`. -/
lemma sum_nF (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (hF : Closed F) (i : Fin 13) :
    ∑ f ∈ F.filter (i ∈ ·), nF l i f = 2 * kF l F i := by
  have h1 : ∀ f, nF l i f = ∑ a, if a ≠ i ∧ l a ≠ L ∧ a ∈ f then 1 else 0 := by
    intro f
    rw [nF, card_eq_sum_ones, sum_filter, ← sum_filter_add_sum_filter_not univ (· ∈ f.erase i)]
    rw [sum_eq_zero (s := univ.filter (¬ · ∈ f.erase i)), add_zero]
    · rw [filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun a ha => ?_
      have := mem_erase.1 ha
      by_cases h : l a = L <;> simp [h, this.1, this.2]
    · intro a ha
      have := (mem_filter.1 ha).2
      rw [mem_erase] at this
      rw [ite_eq_right]; tauto
  simp_rw [h1]
  rw [sum_comm, kF, card_eq_sum_ones, sum_filter, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ≠ i ∧ l a ≠ L
  · by_cases he : ∃ f ∈ F, i ∈ f ∧ a ∈ f
    · have := hF.2 i a ha.1 he
      rw [ite_eq_left ⟨ha.1, ha.2, he⟩, ← this, card_eq_sum_ones, sum_filter (a ∈ ·)]
      simp [ha.1, ha.2]
    · rw [ite_eq_right (fun h => he h.2.2)]
      refine (sum_eq_zero fun f hf => ?_).trans (mul_zero 2).symm
      rw [mem_filter] at hf
      rw [ite_eq_right (fun h => he ⟨f, hf.1, hf.2, h.2.2⟩)]
  · rw [ite_eq_right (fun h => ha ⟨h.1, h.2.1⟩)]
    exact (sum_eq_zero fun f _ => ite_eq_right (fun h => ha ⟨h.1, h.2.1⟩)).trans (mul_zero 2).symm

/-- the last two vertices of a face at `i` -/
lemma face_cases {F : Finset (Finset (Fin 13))} (hF : Closed F) {i : Fin 13}
    {f : Finset (Fin 13)} (hf : f ∈ F.filter (i ∈ ·)) :
    ∃ a b, a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ f = {i, a, b} ∧ f.erase i = {a, b} := by
  rw [mem_filter] at hf
  have h3 : (f.erase i).card = 2 := by rw [card_erase_of_mem hf.2, hF.1 f hf.1]
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 h3
  have ha : a ∈ f.erase i := by rw [he]; simp
  have hb : b ∈ f.erase i := by rw [he]; simp
  exact ⟨a, b, (mem_erase.1 ha).1, (mem_erase.1 hb).1, hab,
    by rw [← insert_erase hf.2, he], he⟩

lemma facePair {a b : Fin 13} (hab : a ≠ b) (g : Fin 13 → Fin 13 → ℕ) :
    ∑ x ∈ ({a, b} : Finset (Fin 13)), ∑ y ∈ ({a, b} : Finset (Fin 13)).erase x, g x y
      = g a b + g b a := by
  have h2 : ({a, b} : Finset (Fin 13)).erase a = {b} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have h3 : ({a, b} : Finset (Fin 13)).erase b = {a} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  rw [sum_pair hab, h2, h3, sum_singleton, sum_singleton]

lemma nF_pair {l : Fin 13 → Lab} {i a b : Fin 13} {f : Finset (Fin 13)} (hab : a ≠ b)
    (he : f.erase i = {a, b}) :
    nF l i f = (if l a ≠ L then 1 else 0) + (if l b ≠ L then 1 else 0) := by
  rw [nF, he, card_eq_sum_ones, sum_filter, sum_pair hab]

lemma r_iff {l : Fin 13 → Lab} {i a b : Fin 13} {f : Finset (Fin 13)}
    (he : f.erase i = {a, b}) :
    (∀ x ∈ f, x ≠ i → l x ≠ L) ↔ l a ≠ L ∧ l b ≠ L := by
  have : ∀ x, (x ∈ f ∧ x ≠ i) ↔ (x = a ∨ x = b) := fun x => by
    have : x ∈ f.erase i ↔ x ∈ ({a, b} : Finset (Fin 13)) := by rw [he]
    simpa [and_comm] using this
  constructor
  · intro h
    exact ⟨h a ((this a).2 (.inl rfl)).1 ((this a).2 (.inl rfl)).2,
      h b ((this b).2 (.inr rfl)).1 ((this b).2 (.inr rfl)).2⟩
  · rintro ⟨h1, h2⟩ x hx hxi
    rcases (this x).1 ⟨hx, hxi⟩ with rfl | rfl <;> assumption

lemma rF_sum (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (i : Fin 13) :
    rF l F i = ∑ f ∈ F.filter (i ∈ ·), if ∀ a ∈ f, a ≠ i → l a ≠ L then 1 else 0 := by
  rw [rF, card_eq_sum_ones, sum_filter]

/-- An unmarked vertex: `.48 d + .566 k + .130 r`. (`pr` is twice the price in units of `.001`.) -/
theorem price_unmarked (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (hF : Closed F)
    (hl : AllAllowed l F) (i : Fin 13) (hi : l i = L) :
    pr l F i = 2 * (480 * dF F i + 566 * kF l F i + 130 * rF l F i) := by
  have h : ∀ f ∈ F.filter (i ∈ ·), (∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a,
      priceN (l i) (l a) (l b)) = 960 + 566 * nF l i f +
        260 * (if ∀ a ∈ f, a ≠ i → l a ≠ L then 1 else 0) := by
    intro f hf
    obtain ⟨a, b, hai, hbi, hab, hfe, he⟩ := face_cases hF hf
    have hA := hl i a b hai.symm hab hbi.symm (hfe ▸ (mem_filter.1 hf).1)
    rw [nF_pair hab he, he, facePair hab]
    simp only [r_iff he]
    rw [hi] at hA ⊢
    revert hA
    generalize l a = x; generalize l b = y
    cases x <;> cases y <;> decide
  rw [pr, sum_congr rfl h, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_nF l F hF, ← rF_sum, sum_const, dF, smul_eq_mul]
  ring

/-- A marked triangle vertex (two marked neighbors, forming one marked face with it):
`.716 (d-3) + 2 (.798) + .875`. -/
theorem price_marked (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (hF : Closed F)
    (hl : AllAllowed l F) (i : Fin 13) (hi : l i = H) (hk : kF l F i = 2) (hr : rF l F i = 1)
    (hd : 3 ≤ dF F i) :
    pr l F i = 2 * (716 * (dF F i - 3) + 2 * 798 + 875) := by
  have h : ∀ f ∈ F.filter (i ∈ ·), (∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a,
      priceN (l i) (l a) (l b)) + 10 * (if ∀ a ∈ f, a ≠ i → l a ≠ L then 1 else 0)
        = 1432 + 164 * nF l i f := by
    intro f hf
    obtain ⟨a, b, hai, hbi, hab, hfe, he⟩ := face_cases hF hf
    have hA := hl i a b hai.symm hab hbi.symm (hfe ▸ (mem_filter.1 hf).1)
    rw [nF_pair hab he, he, facePair hab]
    simp only [r_iff he]
    rw [hi] at hA ⊢
    revert hA
    generalize l a = x; generalize l b = y
    cases x <;> cases y <;> decide
  have h2 := sum_congr rfl h
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_nF l F hF, ← rF_sum, hk, hr,
    sum_const, smul_eq_mul] at h2
  change pr l F i + _ = dF F i * _ + _ at h2
  omega

/-- The isolated vertex: `.536 d`. -/
theorem price_isolated (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (hF : Closed F)
    (hl : AllAllowed l F) (i : Fin 13) (hi : l i = Lab.F) :
    pr l F i = 2 * (536 * dF F i) := by
  have h : ∀ f ∈ F.filter (i ∈ ·), (∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a,
      priceN (l i) (l a) (l b)) = 1072 := by
    intro f hf
    obtain ⟨a, b, hai, hbi, hab, hfe, he⟩ := face_cases hF hf
    have hA := hl i a b hai.symm hab hbi.symm (hfe ▸ (mem_filter.1 hf).1)
    rw [he, facePair hab]
    rw [hi] at hA ⊢
    revert hA
    generalize l a = x; generalize l b = y
    cases x <;> cases y <;> decide
  rw [pr, sum_congr rfl h, sum_const, dF, smul_eq_mul]
  ring

end KeplerHand.Ch6
