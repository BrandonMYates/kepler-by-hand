module

public import KeplerHand.VolCells.Defs

/-! Bookkeeping for Chapter 23, Section 1: a sum over sets of `k` sites is `1/k!` times the sum
over ordered `k`-tuples of distinct sites. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

/-- Choose a set of `k+1` sites together with one of its elements. -/
lemma sum_pc_succ (R : Finset V3) (k : ℕ) (f : Finset V3 → ℝ) :
    ∑ A ∈ R, ∑ T ∈ (R.erase A).powersetCard k, f (insert A T) =
      (k + 1) * ∑ T ∈ R.powersetCard (k + 1), f T := by
  have h1 : ∀ T ∈ R.powersetCard (k + 1), ((k : ℝ) + 1) * f T = ∑ _A ∈ T, f T := by
    intro T hT
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 hT).2, nsmul_eq_mul]; push_cast; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.1 x.2, x.1⟩) (fun x _ => ⟨x.2, x.1.erase x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, T⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h ⊢
    obtain ⟨hA, hT, hc⟩ := h
    refine ⟨⟨Finset.insert_subset hA (hT.trans (Finset.erase_subset _ _)), ?_⟩,
      Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem (fun h => Finset.notMem_erase A R (hT h)), hc]
  · rintro ⟨T, A⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h ⊢
    obtain ⟨⟨hT, hc⟩, hA⟩ := h
    refine ⟨hT hA, Finset.erase_subset_erase _ hT, ?_⟩
    rw [Finset.card_erase_of_mem hA, hc]; rfl
  · rintro ⟨A, T⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h
    have : A ∉ T := fun h' => Finset.notMem_erase A R (h.2.1 h')
    simp [Finset.erase_insert this]
  · rintro ⟨T, A⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨A, T⟩ _
    rfl

lemma tup1 (R : Finset V3) (f : Finset V3 → ℝ) (g : V3 → ℝ) (h : ∀ A ∈ R, g A = f {A}) :
    ∑ A ∈ R, g A = ∑ T ∈ R.powersetCard 1, f T := by
  rw [Finset.powersetCard_one, Finset.sum_map]; exact Finset.sum_congr rfl h

lemma sum_erase_of (R : Finset V3) (A : V3) (g : V3 → ℝ) (h : g A = 0) :
    ∑ B ∈ R, g B = ∑ B ∈ R.erase A, g B := (Finset.sum_erase _ h).symm

lemma tup2 (R : Finset V3) (f : Finset V3 → ℝ) (g : V3 → V3 → ℝ)
    (h : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → g A B = f {A, B}) (h0 : ∀ A, g A A = 0) :
    ∑ A ∈ R, ∑ B ∈ R, g A B = 2 * ∑ T ∈ R.powersetCard 2, f T := by
  have e := sum_pc_succ R 1 f
  norm_num at e
  rw [← e]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [sum_erase_of R A _ (h0 A)]
  exact tup1 _ (fun T => f (insert A T)) _ fun B hB =>
    h A hA B (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm

lemma tup3 (R : Finset V3) (f : Finset V3 → ℝ) (g : V3 → V3 → V3 → ℝ)
    (h : ∀ A ∈ R, ∀ B ∈ R, ∀ C ∈ R, A ≠ B → A ≠ C → B ≠ C → g A B C = f {A, B, C})
    (h0 : ∀ A B, g A A B = 0) (h1 : ∀ A B, g A B A = 0) (h2 : ∀ A B, g A B B = 0) :
    ∑ A ∈ R, ∑ B ∈ R, ∑ C ∈ R, g A B C = 6 * ∑ T ∈ R.powersetCard 3, f T := by
  have e := sum_pc_succ R 2 f
  norm_num at e
  rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_assoc, ← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [sum_erase_of R A _ (Finset.sum_eq_zero fun B _ => h0 A B)]
  rw [← tup2 (R.erase A) (fun T => f (insert A T)) (g A) ?_ (h2 A)]
  · exact Finset.sum_congr rfl fun B _ => sum_erase_of R A _ (h1 A B)
  · intro B hB C hC hBC
    exact h A hA B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC)
      (Finset.ne_of_mem_erase hB).symm (Finset.ne_of_mem_erase hC).symm hBC

lemma tup4 (R : Finset V3) (f : Finset V3 → ℝ) (g : V3 → V3 → V3 → V3 → ℝ)
    (h : ∀ A ∈ R, ∀ B ∈ R, ∀ C ∈ R, ∀ D ∈ R, A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      g A B C D = f {A, B, C, D})
    (h01 : ∀ A C D, g A A C D = 0) (h02 : ∀ A B D, g A B A D = 0) (h03 : ∀ A B C, g A B C A = 0)
    (h12 : ∀ A B D, g A B B D = 0) (h13 : ∀ A B C, g A B C B = 0) (h23 : ∀ A B C, g A B C C = 0) :
    ∑ A ∈ R, ∑ B ∈ R, ∑ C ∈ R, ∑ D ∈ R, g A B C D = 24 * ∑ T ∈ R.powersetCard 4, f T := by
  have e := sum_pc_succ R 3 f
  norm_num at e
  rw [show (24 : ℝ) = 6 * 4 by norm_num, mul_assoc, ← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [sum_erase_of R A _ (Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun C _ => h01 A B C)]
  rw [← tup3 (R.erase A) (fun T => f (insert A T)) (g A) ?_ (h12 A) (h13 A) (h23 A)]
  · refine Finset.sum_congr rfl fun B _ => ?_
    rw [sum_erase_of R A _ (Finset.sum_eq_zero fun C _ => h02 A B C)]
    exact Finset.sum_congr rfl fun C _ => sum_erase_of R A _ (h03 A B C)
  · intro B hB C hC D hD hBC hBD hCD
    exact h A hA B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC) D
      (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hB).symm (Finset.ne_of_mem_erase hC).symm
      (Finset.ne_of_mem_erase hD).symm hBC hBD hCD

/-- Split a sum over all subsets by the number of elements. -/
lemma sum_powerset_lt (R : Finset V3) (m : ℕ) (f : Finset V3 → ℝ)
    (h : ∀ T ⊆ R, m ≤ T.card → f T = 0) :
    ∑ T ∈ R.powerset, f T = ∑ k ∈ Finset.range m, ∑ T ∈ R.powersetCard k, f T := by
  have e : ∑ T ∈ R.powerset, f T = ∑ T ∈ R.powerset with T.card ∈ Finset.range m, f T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    split_ifs with h'
    · rfl
    · exact h T (Finset.mem_powerset.1 hT) (by simpa using h')
  rw [e, ← Finset.sum_fiberwise_of_maps_to (s := R.powerset.filter _) (t := Finset.range m)
    (g := Finset.card) (fun T hT => (Finset.mem_filter.1 hT).2)]
  refine Finset.sum_congr rfl fun k hk => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩; exact ⟨⟨a, b ▸ hk⟩, b⟩

/-- Only the sets containing `v` matter. -/
lemma sum_powerset_erase {S : Finset V3} {v : V3} (hv : v ∈ S) (f : Finset V3 → ℝ)
    (h : ∀ T ⊆ S, v ∉ T → f T = 0) :
    ∑ T ∈ S.powerset, f T = ∑ T ∈ (S.erase v).powerset, f (insert v T) := by
  conv_lhs => rw [← Finset.insert_erase hv]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase v S), Finset.sum_eq_zero, zero_add]
  intro T hT
  have hT := Finset.mem_powerset.1 hT
  exact h T (hT.trans (Finset.erase_subset _ _)) fun h' => Finset.notMem_erase v S (hT h')

end
end KeplerHand.Vol
