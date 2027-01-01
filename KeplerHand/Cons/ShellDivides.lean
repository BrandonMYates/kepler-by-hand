module

public import KeplerHand.Contracts.Cons
public import KeplerHand.Cons.ShellBudget
public import KeplerHand.Cons.ShellTri

/-! Theorem 24.1, last step: if the four gaps at every point are `A, B, A, B` or `A, A, B, B` and every
right angle closes to a square, the contact arcs divide the sphere into eight equilateral triangles
and six squares, two of each at every point. -/

@[expose] public section

open Finset
open scoped RealInnerProductSpace
namespace KeplerHand.Shell
open Cons

variable {v : Fin 12 → V3}

lemma nn (hv : IsShell v) (i : Fin 12) : ⟪v i, v i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hv.unit]; norm_num
lemma cs (i j : Fin 12) : ⟪v i, v j⟫ = ⟪v j, v i⟫ := real_inner_comm _ _
lemma ne_of_dot (hv : IsShell v) {i j : Fin 12} {t : ℝ} (h : ⟪v i, v j⟫ = t) (ht : t ≠ 1) : i ≠ j := by
  rintro rfl; exact ht (h.symm.trans (nn hv i))
lemma dot_le (hv : IsShell v) {i j : Fin 12} (h : i ≠ j) : ⟪v i, v j⟫ ≤ 1 / 2 := by
  rcases hv.gap i j h with h | h
  · exact h.le
  · linarith
lemma inj_v (hv : IsShell v) {i j : Fin 12} (h : v i = v j) : i = j := by
  by_contra hne
  have := dot_le hv hne
  rw [← h, nn hv] at this; norm_num at this

/-- a square seen from one of its corners -/
def SqAt (v : Fin 12 → V3) (i a c d : Fin 12) : Prop := ⟪v i, v a⟫ = 1 / 2 ∧ ⟪v i, v c⟫ = 1 / 2 ∧
  ⟪v a, v c⟫ = 0 ∧ ⟪v a, v d⟫ = 1 / 2 ∧ ⟪v c, v d⟫ = 1 / 2 ∧ ⟪v i, v d⟫ = 0

lemma SqAt.nodup (hv : IsShell v) {i a c d : Fin 12} (h : SqAt v i a c d) :
    i ≠ a ∧ i ≠ c ∧ i ≠ d ∧ a ≠ c ∧ a ≠ d ∧ c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨ne_of_dot hv h1 (by norm_num), ne_of_dot hv h2 (by norm_num), ne_of_dot hv h6 (by norm_num),
    ne_of_dot hv h3 (by norm_num), ne_of_dot hv h4 (by norm_num), ne_of_dot hv h5 (by norm_num)⟩

/-- the fourth corner is `a + c - i` -/
lemma SqAt.sum (hv : IsShell v) {i a c d : Fin 12} (h : SqAt v i a c d) : v i + v d = v a + v c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have : ⟪v i + v d - (v a + v c), v i + v d - (v a + v c)⟫ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, nn hv]
    rw [cs d i, cs a i, cs c i, cs d a, cs d c, cs c a, h1, h2, h3, h4, h5, h6]; norm_num
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
lemma SqAt.unique (hv : IsShell v) {i a c d d' : Fin 12} (h : SqAt v i a c d) (h' : SqAt v i a c d') : d = d' := by
  have := (h.sum hv).trans (h'.sum hv).symm
  exact inj_v hv (add_left_cancel this)
lemma SqAt.swap {i a c d : Fin 12} (h : SqAt v i a c d) : SqAt v i c a d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨h2, h1, by rw [cs]; exact h3, h5, h4, h6⟩

lemma SqAt.isSq (hv : IsShell v) {i a c d : Fin 12} (h : SqAt v i a c d) : IsSq v {i, a, c, d} := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.nodup hv
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨i, a, d, c, by ext x; simp; tauto, ?_, h1, h4, by rw [cs]; exact h5, by rw [cs]; exact h2, h6, h3⟩
  rw [card_insert_of_notMem (by simp [n1, n2, n3]), card_insert_of_notMem (by simp [n4, n5]), card_pair n6]
lemma sqAt_of {f : Finset (Fin 12)} (hq : IsSq v f) {i : Fin 12} (hi : i ∈ f) : ∃ a c d, SqAt v i a c d ∧ f = {i, a, c, d} := by
  obtain ⟨a, c, b, d, rfl, _, h1, h2, h3, h4, h5, h6⟩ := hq
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨c, d, b, ⟨h1, by rw [cs]; exact h4, h6, h2, by rw [cs]; exact h3, h5⟩, by ext x; simp; tauto⟩
  · exact ⟨a, b, d, ⟨by rw [cs]; exact h1, h2, h5, by rw [cs]; exact h4, h3, h6⟩, by ext x; simp; tauto⟩
  · exact ⟨c, d, a, ⟨by rw [cs]; exact h2, h3, h6, by rw [cs]; exact h1, h4, by rw [cs]; exact h5⟩, by ext x; simp; tauto⟩
  · exact ⟨a, b, c, ⟨h4, by rw [cs]; exact h3, h5, h1, by rw [cs]; exact h2, by rw [cs]; exact h6⟩, by ext x; simp; tauto⟩

lemma isTri_iff_at {i a c : Fin 12} (hv : IsShell v) (h1 : ⟪v i, v a⟫ = 1 / 2) (h2 : ⟪v i, v c⟫ = 1 / 2)
    (h3 : ⟪v a, v c⟫ = 1 / 2) : IsTri v {i, a, c} := by
  have n1 := ne_of_dot hv h1 (by norm_num)
  have n2 := ne_of_dot hv h2 (by norm_num)
  have n3 := ne_of_dot hv h3 (by norm_num)
  refine ⟨by rw [card_insert_of_notMem (by simp [n1, n2]), card_pair n3], ?_⟩
  intro x hx y hy hxy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | assumption | (rw [cs]; assumption)
lemma tri_at {f : Finset (Fin 12)} (h : IsTri v f) {i : Fin 12} (hi : i ∈ f) :
    ∃ a c, f = {i, a, c} ∧ ⟪v i, v a⟫ = 1 / 2 ∧ ⟪v i, v c⟫ = 1 / 2 ∧ ⟪v a, v c⟫ = 1 / 2 := by
  have h2 : (f.erase i).card = 2 := by rw [card_erase_of_mem hi, h.1]
  obtain ⟨a, c, hac, he⟩ := card_eq_two.1 h2
  have ha : a ∈ f.erase i := by rw [he]; simp
  have hc : c ∈ f.erase i := by rw [he]; simp
  rw [mem_erase] at ha hc
  exact ⟨a, c, by rw [← he, insert_erase hi], h.2 _ hi _ ha.2 ha.1.symm, h.2 _ hi _ hc.2 hc.1.symm, h.2 _ ha.2 _ hc.2 hac⟩

/-! ### The regions at a point -/

/-- a region: a triangle or a square -/
def Reg (v : Fin 12 → V3) (f : Finset (Fin 12)) : Prop := IsTri v f ∨ IsSq v f

/-- the four regions at `i`: two triangles, two squares, each contact in exactly two of them -/
lemma four_regions (hv : IsShell v) (hG : ∀ i, GapsAt v i)
    (h4 : ∀ i a c, ⟪v i, v a⟫ = 1 / 2 → ⟪v i, v c⟫ = 1 / 2 → ⟪v a, v c⟫ = 0 →
      ∃ d, ⟪v a, v d⟫ = 1 / 2 ∧ ⟪v c, v d⟫ = 1 / 2 ∧ ⟪v i, v d⟫ = 0) (i : Fin 12) :
    ∃ (q : Fin 4 → Fin 12) (d e : Fin 12) (t₁ t₂ s₁ s₂ : Finset (Fin 12)), Function.Injective q ∧
      (∀ j, ⟪v i, v j⟫ = 1 / 2 ↔ ∃ k, q k = j) ∧ (∀ k, q k ≠ i ∧ q k ≠ d ∧ q k ≠ e) ∧
      (∀ f, IsTri v f ∧ i ∈ f ↔ f = t₁ ∨ f = t₂) ∧ (∀ f, IsSq v f ∧ i ∈ f ↔ f = s₁ ∨ f = s₂) ∧
      ((t₁ = {i, q 0, q 1} ∧ t₂ = {i, q 2, q 3} ∧ s₁ = {i, q 1, q 2, d} ∧ s₂ = {i, q 3, q 0, e}) ∨
       (t₁ = {i, q 0, q 1} ∧ t₂ = {i, q 1, q 2} ∧ s₁ = {i, q 2, q 3, d} ∧ s₂ = {i, q 3, q 0, e})) := by
  obtain ⟨q, hq, hc, hg⟩ := hG i
  have hi : ∀ k, ⟪v i, v (q k)⟫ = 1 / 2 := fun k => (hc _).2 ⟨k, rfl⟩
  have ni : ∀ k, q k ≠ i := fun k => (ne_of_dot hv (hi k) (by norm_num)).symm
  have nd : ∀ {d}, ⟪v i, v d⟫ = 0 → ∀ k, q k ≠ d := by
    rintro d h k rfl; rw [hi k] at h; norm_num at h
  rcases hg with ⟨g1, g2, g3, g4, g5, g6⟩ | ⟨g1, g2, g3, g4, g5, g6⟩
  · obtain ⟨d, d1, d2, d3⟩ := h4 i _ _ (hi 1) (hi 2) g2
    obtain ⟨e, e1, e2, e3⟩ := h4 i _ _ (hi 3) (hi 0) g4
    have S1 : SqAt v i (q 1) (q 2) d := ⟨hi 1, hi 2, g2, d1, d2, d3⟩
    have S2 : SqAt v i (q 3) (q 0) e := ⟨hi 3, hi 0, g4, e1, e2, e3⟩
    refine ⟨q, d, e, _, _, _, _, hq, hc, fun k => ⟨ni k, nd d3 k, nd e3 k⟩, ?_, ?_, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · intro f; constructor
      · rintro ⟨hf, hif⟩
        obtain ⟨a, c, rfl, h1, h2, h3⟩ := tri_at hf hif
        obtain ⟨k, rfl⟩ := (hc _).1 h1
        obtain ⟨l, rfl⟩ := (hc _).1 h2
        fin_cases k <;> fin_cases l
        · exfalso; change ⟪v (q 0), v (q 0)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · left; rfl
        · exfalso; change ⟪v (q 0), v (q 2)⟫ = _ at h3; rw [g5] at h3; norm_num at h3
        · exfalso; change ⟪v (q 0), v (q 3)⟫ = _ at h3; rw [cs] at h3; rw [g4] at h3; norm_num at h3
        · left; exact congrArg (insert i) (pair_comm _ _)
        · exfalso; change ⟪v (q 1), v (q 1)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · exfalso; change ⟪v (q 1), v (q 2)⟫ = _ at h3; rw [g2] at h3; norm_num at h3
        · exfalso; change ⟪v (q 1), v (q 3)⟫ = _ at h3; rw [g6] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 0)⟫ = _ at h3; rw [cs] at h3; rw [g5] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 1)⟫ = _ at h3; rw [cs] at h3; rw [g2] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 2)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · right; rfl
        · exfalso; change ⟪v (q 3), v (q 0)⟫ = _ at h3; rw [g4] at h3; norm_num at h3
        · exfalso; change ⟪v (q 3), v (q 1)⟫ = _ at h3; rw [cs] at h3; rw [g6] at h3; norm_num at h3
        · right; exact congrArg (insert i) (pair_comm _ _)
        · exfalso; change ⟪v (q 3), v (q 3)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
      · rintro (rfl | rfl)
        · exact ⟨isTri_iff_at hv (hi 0) (hi 1) g1, by simp⟩
        · exact ⟨isTri_iff_at hv (hi 2) (hi 3) g3, by simp⟩
    · intro f; constructor
      · rintro ⟨hf, hif⟩
        obtain ⟨a, c, b, hs, rfl⟩ := sqAt_of hf hif
        obtain ⟨k, rfl⟩ := (hc _).1 hs.1
        obtain ⟨l, rfl⟩ := (hc _).1 hs.2.1
        have h3 := hs.2.2.1
        fin_cases k <;> fin_cases l
        · exfalso; change ⟪v (q 0), v (q 0)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · exfalso; change ⟪v (q 0), v (q 1)⟫ = _ at h3; rw [g1] at h3; norm_num at h3
        · exfalso; change ⟪v (q 0), v (q 2)⟫ = _ at h3; rw [g5] at h3; norm_num at h3
        · right; have := S2.unique hv hs.swap; subst this; ext x; simp; tauto
        · exfalso; change ⟪v (q 1), v (q 0)⟫ = _ at h3; rw [cs] at h3; rw [g1] at h3; norm_num at h3
        · exfalso; change ⟪v (q 1), v (q 1)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · left; have := S1.unique hv hs; subst this; rfl
        · exfalso; change ⟪v (q 1), v (q 3)⟫ = _ at h3; rw [g6] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 0)⟫ = _ at h3; rw [cs] at h3; rw [g5] at h3; norm_num at h3
        · left; have := S1.unique hv hs.swap; subst this; ext x; simp; tauto
        · exfalso; change ⟪v (q 2), v (q 2)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 3)⟫ = _ at h3; rw [g3] at h3; norm_num at h3
        · right; have := S2.unique hv hs; subst this; rfl
        · exfalso; change ⟪v (q 3), v (q 1)⟫ = _ at h3; rw [cs] at h3; rw [g6] at h3; norm_num at h3
        · exfalso; change ⟪v (q 3), v (q 2)⟫ = _ at h3; rw [cs] at h3; rw [g3] at h3; norm_num at h3
        · exfalso; change ⟪v (q 3), v (q 3)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
      · rintro (rfl | rfl)
        · exact ⟨S1.isSq hv, by simp⟩
        · exact ⟨S2.isSq hv, by simp⟩
  · obtain ⟨d, d1, d2, d3⟩ := h4 i _ _ (hi 2) (hi 3) g3
    obtain ⟨e, e1, e2, e3⟩ := h4 i _ _ (hi 3) (hi 0) g4
    have S1 : SqAt v i (q 2) (q 3) d := ⟨hi 2, hi 3, g3, d1, d2, d3⟩
    have S2 : SqAt v i (q 3) (q 0) e := ⟨hi 3, hi 0, g4, e1, e2, e3⟩
    refine ⟨q, d, e, _, _, _, _, hq, hc, fun k => ⟨ni k, nd d3 k, nd e3 k⟩, ?_, ?_, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · intro f; constructor
      · rintro ⟨hf, hif⟩
        obtain ⟨a, c, rfl, h1, h2, h3⟩ := tri_at hf hif
        obtain ⟨k, rfl⟩ := (hc _).1 h1
        obtain ⟨l, rfl⟩ := (hc _).1 h2
        fin_cases k <;> fin_cases l
        · exfalso; change ⟪v (q 0), v (q 0)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · left; rfl
        · exfalso; change ⟪v (q 0), v (q 2)⟫ = _ at h3; rw [g5] at h3; norm_num at h3
        · exfalso; change ⟪v (q 0), v (q 3)⟫ = _ at h3; rw [cs] at h3; rw [g4] at h3; norm_num at h3
        · left; exact congrArg (insert i) (pair_comm _ _)
        · exfalso; change ⟪v (q 1), v (q 1)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · right; rfl
        · exfalso; change ⟪v (q 1), v (q 3)⟫ = _ at h3; rw [g6] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 0)⟫ = _ at h3; rw [cs] at h3; rw [g5] at h3; norm_num at h3
        · right; exact congrArg (insert i) (pair_comm _ _)
        · exfalso; change ⟪v (q 2), v (q 2)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 3)⟫ = _ at h3; rw [g3] at h3; norm_num at h3
        · exfalso; change ⟪v (q 3), v (q 0)⟫ = _ at h3; rw [g4] at h3; norm_num at h3
        · exfalso; change ⟪v (q 3), v (q 1)⟫ = _ at h3; rw [cs] at h3; rw [g6] at h3; norm_num at h3
        · exfalso; change ⟪v (q 3), v (q 2)⟫ = _ at h3; rw [cs] at h3; rw [g3] at h3; norm_num at h3
        · exfalso; change ⟪v (q 3), v (q 3)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
      · rintro (rfl | rfl)
        · exact ⟨isTri_iff_at hv (hi 0) (hi 1) g1, by simp⟩
        · exact ⟨isTri_iff_at hv (hi 1) (hi 2) g2, by simp⟩
    · intro f; constructor
      · rintro ⟨hf, hif⟩
        obtain ⟨a, c, b, hs, rfl⟩ := sqAt_of hf hif
        obtain ⟨k, rfl⟩ := (hc _).1 hs.1
        obtain ⟨l, rfl⟩ := (hc _).1 hs.2.1
        have h3 := hs.2.2.1
        fin_cases k <;> fin_cases l
        · exfalso; change ⟪v (q 0), v (q 0)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · exfalso; change ⟪v (q 0), v (q 1)⟫ = _ at h3; rw [g1] at h3; norm_num at h3
        · exfalso; change ⟪v (q 0), v (q 2)⟫ = _ at h3; rw [g5] at h3; norm_num at h3
        · right; have := S2.unique hv hs.swap; subst this; ext x; simp; tauto
        · exfalso; change ⟪v (q 1), v (q 0)⟫ = _ at h3; rw [cs] at h3; rw [g1] at h3; norm_num at h3
        · exfalso; change ⟪v (q 1), v (q 1)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · exfalso; change ⟪v (q 1), v (q 2)⟫ = _ at h3; rw [g2] at h3; norm_num at h3
        · exfalso; change ⟪v (q 1), v (q 3)⟫ = _ at h3; rw [g6] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 0)⟫ = _ at h3; rw [cs] at h3; rw [g5] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 1)⟫ = _ at h3; rw [cs] at h3; rw [g2] at h3; norm_num at h3
        · exfalso; change ⟪v (q 2), v (q 2)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
        · left; have := S1.unique hv hs; subst this; rfl
        · right; have := S2.unique hv hs; subst this; rfl
        · exfalso; change ⟪v (q 3), v (q 1)⟫ = _ at h3; rw [cs] at h3; rw [g6] at h3; norm_num at h3
        · left; have := S1.unique hv hs.swap; subst this; ext x; simp; tauto
        · exfalso; change ⟪v (q 3), v (q 3)⟫ = _ at h3; rw [nn hv] at h3; norm_num at h3
      · rintro (rfl | rfl)
        · exact ⟨S1.isSq hv, by simp⟩
        · exact ⟨S2.isSq hv, by simp⟩

/-! ### Counting -/

open Classical in
lemma counts_at (hv : IsShell v) (hG : ∀ i, GapsAt v i)
    (h4 : ∀ i a c, ⟪v i, v a⟫ = 1 / 2 → ⟪v i, v c⟫ = 1 / 2 → ⟪v a, v c⟫ = 0 →
      ∃ d, ⟪v a, v d⟫ = 1 / 2 ∧ ⟪v c, v d⟫ = 1 / 2 ∧ ⟪v i, v d⟫ = 0) (i : Fin 12) :
    ((univ.filter (IsTri v)).filter (i ∈ ·)).card = 2 ∧ ((univ.filter (IsSq v)).filter (i ∈ ·)).card = 2 ∧
    ∀ j, ⟪v i, v j⟫ = 1 / 2 → (univ.filter fun f => Reg v f ∧ i ∈ f ∧ j ∈ f).card = 2 := by
  obtain ⟨q, d, e, t₁, t₂, s₁, s₂, hq, hc, hn, hT, hS, hcase⟩ := four_regions hv hG h4 i
  have ni := fun k => (hn k).1
  have nd := fun k => (hn k).2.1
  have ne := fun k => (hn k).2.2
  have ET : (univ.filter (IsTri v)).filter (i ∈ ·) = {t₁, t₂} := by
    ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; exact hT f
  have EQ : (univ.filter (IsSq v)).filter (i ∈ ·) = {s₁, s₂} := by
    ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; exact hS f
  have hR : ∀ f, Reg v f ∧ i ∈ f ↔ f = t₁ ∨ f = t₂ ∨ f = s₁ ∨ f = s₂ := by
    intro f; unfold Reg; rw [or_and_right, hT, hS]; tauto
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [ET, card_pair (fun h => by have m : q 0 ∈ ({i, q 0, q 1} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 0, nd 0, ne 0] at m)]
    · rw [EQ, card_pair (fun h => by have m : q 1 ∈ ({i, q 1, q 2, d} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 1, nd 1, ne 1] at m)]
    · intro j hj
      obtain ⟨k, rfl⟩ := (hc j).1 hj
      fin_cases k
      · have E : (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 0 ∈ f) = {{i, q 0, q 1}, {i, q 3, q 0, e}} := by
          ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hf, hi, hk⟩
            rcases (hR f).1 ⟨hf, hi⟩ with rfl | rfl | rfl | rfl <;>
              first | exact .inl rfl | exact .inr rfl | (exfalso; simp [hq.eq_iff, ni 0, nd 0, ne 0] at hk)
          · rintro (rfl | rfl)
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
        change (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 0 ∈ f).card = 2
        rw [E, card_pair (fun h => by have m : q 1 ∈ ({i, q 0, q 1} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 1, nd 1, ne 1] at m)]
      · have E : (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 1 ∈ f) = {{i, q 0, q 1}, {i, q 1, q 2, d}} := by
          ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hf, hi, hk⟩
            rcases (hR f).1 ⟨hf, hi⟩ with rfl | rfl | rfl | rfl <;>
              first | exact .inl rfl | exact .inr rfl | (exfalso; simp [hq.eq_iff, ni 1, nd 1, ne 1] at hk)
          · rintro (rfl | rfl)
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
        change (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 1 ∈ f).card = 2
        rw [E, card_pair (fun h => by have m : q 0 ∈ ({i, q 0, q 1} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 0, nd 0, ne 0] at m)]
      · have E : (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 2 ∈ f) = {{i, q 2, q 3}, {i, q 1, q 2, d}} := by
          ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hf, hi, hk⟩
            rcases (hR f).1 ⟨hf, hi⟩ with rfl | rfl | rfl | rfl <;>
              first | exact .inl rfl | exact .inr rfl | (exfalso; simp [hq.eq_iff, ni 2, nd 2, ne 2] at hk)
          · rintro (rfl | rfl)
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
        change (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 2 ∈ f).card = 2
        rw [E, card_pair (fun h => by have m : q 3 ∈ ({i, q 2, q 3} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 3, nd 3, ne 3] at m)]
      · have E : (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 3 ∈ f) = {{i, q 2, q 3}, {i, q 3, q 0, e}} := by
          ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hf, hi, hk⟩
            rcases (hR f).1 ⟨hf, hi⟩ with rfl | rfl | rfl | rfl <;>
              first | exact .inl rfl | exact .inr rfl | (exfalso; simp [hq.eq_iff, ni 3, nd 3, ne 3] at hk)
          · rintro (rfl | rfl)
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
        change (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 3 ∈ f).card = 2
        rw [E, card_pair (fun h => by have m : q 2 ∈ ({i, q 2, q 3} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 2, nd 2, ne 2] at m)]
  · refine ⟨?_, ?_, ?_⟩
    · rw [ET, card_pair (fun h => by have m : q 0 ∈ ({i, q 0, q 1} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 0, nd 0, ne 0] at m)]
    · rw [EQ, card_pair (fun h => by have m : q 2 ∈ ({i, q 2, q 3, d} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 2, nd 2, ne 2] at m)]
    · intro j hj
      obtain ⟨k, rfl⟩ := (hc j).1 hj
      fin_cases k
      · have E : (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 0 ∈ f) = {{i, q 0, q 1}, {i, q 3, q 0, e}} := by
          ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hf, hi, hk⟩
            rcases (hR f).1 ⟨hf, hi⟩ with rfl | rfl | rfl | rfl <;>
              first | exact .inl rfl | exact .inr rfl | (exfalso; simp [hq.eq_iff, ni 0, nd 0, ne 0] at hk)
          · rintro (rfl | rfl)
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
        change (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 0 ∈ f).card = 2
        rw [E, card_pair (fun h => by have m : q 1 ∈ ({i, q 0, q 1} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 1, nd 1, ne 1] at m)]
      · have E : (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 1 ∈ f) = {{i, q 0, q 1}, {i, q 1, q 2}} := by
          ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hf, hi, hk⟩
            rcases (hR f).1 ⟨hf, hi⟩ with rfl | rfl | rfl | rfl <;>
              first | exact .inl rfl | exact .inr rfl | (exfalso; simp [hq.eq_iff, ni 1, nd 1, ne 1] at hk)
          · rintro (rfl | rfl)
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
        change (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 1 ∈ f).card = 2
        rw [E, card_pair (fun h => by have m : q 0 ∈ ({i, q 0, q 1} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 0, nd 0, ne 0] at m)]
      · have E : (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 2 ∈ f) = {{i, q 1, q 2}, {i, q 2, q 3, d}} := by
          ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hf, hi, hk⟩
            rcases (hR f).1 ⟨hf, hi⟩ with rfl | rfl | rfl | rfl <;>
              first | exact .inl rfl | exact .inr rfl | (exfalso; simp [hq.eq_iff, ni 2, nd 2, ne 2] at hk)
          · rintro (rfl | rfl)
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
        change (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 2 ∈ f).card = 2
        rw [E, card_pair (fun h => by have m : q 1 ∈ ({i, q 1, q 2} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 1, nd 1, ne 1] at m)]
      · have E : (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 3 ∈ f) = {{i, q 2, q 3, d}, {i, q 3, q 0, e}} := by
          ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hf, hi, hk⟩
            rcases (hR f).1 ⟨hf, hi⟩ with rfl | rfl | rfl | rfl <;>
              first | exact .inl rfl | exact .inr rfl | (exfalso; simp [hq.eq_iff, ni 3, nd 3, ne 3] at hk)
          · rintro (rfl | rfl)
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
            · exact ⟨((hR _).2 (by simp)).1, by simp, by simp⟩
        change (univ.filter fun f => Reg v f ∧ i ∈ f ∧ q 3 ∈ f).card = 2
        rw [E, card_pair (fun h => by have m : q 2 ∈ ({i, q 2, q 3, d} : Finset (Fin 12)) := (by simp); rw [h] at m; simp [hq.eq_iff, ni 2, nd 2, ne 2] at m)]

open Classical in
/-- eight triangles and six squares -/
lemma count_regions (hc : ∀ i, ((univ.filter (IsTri v)).filter (i ∈ ·)).card = 2 ∧
    ((univ.filter (IsSq v)).filter (i ∈ ·)).card = 2) :
    (univ.filter (IsTri v)).card = 8 ∧ (univ.filter (IsSq v)).card = 6 := by
  have key : ∀ (A : Finset (Finset (Fin 12))) (n : ℕ), (∀ f ∈ A, f.card = n) →
      (∀ i, (A.filter (i ∈ ·)).card = 2) → A.card * n = 24 := by
    intro A n h1 h2
    have e : ∑ f ∈ A, f.card = ∑ i : Fin 12, (A.filter (i ∈ ·)).card := by
      simp only [card_eq_sum_ones]
      exact sum_comm' (by intro f x; simp)
    rw [sum_congr rfl h1, sum_congr rfl fun i _ => h2 i] at e
    simpa using e
  have h1 := key _ 3 (fun f hf => (mem_filter.1 hf).2.1) fun i => (hc i).1
  have h2 := key _ 4 (fun f hf => by obtain ⟨_, _, _, _, _, h, _⟩ := (mem_filter.1 hf).2; exact h) fun i => (hc i).2
  omega

/-! ### The supporting planes of the regions -/

/-- a vector orthogonal to three points with positive Gram determinant vanishes -/
lemma orth3 {a b c u : V3} (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hc : ⟪c, c⟫ = 1)
    (hD : 0 < gramD ⟪a, b⟫ ⟪a, c⟫ ⟪b, c⟫) (h1 : ⟪u, a⟫ = 0) (h2 : ⟪u, b⟫ = 0) (h3 : ⟪u, c⟫ = 0) : u = 0 := by
  have li : LinearIndependent ℝ ![a, b, c] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have k : ∀ x : V3, g 0 * ⟪x, a⟫ + g 1 * ⟪x, b⟫ + g 2 * ⟪x, c⟫ = 0 := by
      intro x
      have := congrArg (fun y => ⟪x, y⟫) hg
      simpa [inner_add_right, inner_smul_right] using this
    have e1 := k a; have e2 := k b; have e3 := k c
    rw [ha] at e1; rw [hb, real_inner_comm a b] at e2; rw [hc, real_inner_comm a c, real_inner_comm b c] at e3
    unfold gramD at hD
    generalize ⟪a, b⟫ = x at *; generalize ⟪a, c⟫ = y at *; generalize ⟪b, c⟫ = z at *
    intro i
    refine (mul_eq_zero.1 (?_ : (1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2) * g i = 0)).resolve_left hD.ne'
    fin_cases i
    · change _ * g 0 = 0
      linear_combination (1 - z ^ 2) * e1 + (y * z - x) * e2 + (x * z - y) * e3
    · change _ * g 1 = 0
      linear_combination (y * z - x) * e1 + (1 - y ^ 2) * e2 + (x * y - z) * e3
    · change _ * g 2 = 0
      linear_combination (x * z - y) * e1 + (x * y - z) * e2 + (1 - x ^ 2) * e3
  have top := li.span_eq_top_of_card_eq_finrank' (by simp)
  have hu : u ∈ Submodule.span ℝ (Set.range ![a, b, c]) := by rw [top]; trivial
  have : ∀ x ∈ Submodule.span ℝ (Set.range ![a, b, c]), ⟪u, x⟫ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
    | zero => simp
    | add x y _ _ h h' => rw [inner_add_right, h, h', add_zero]
    | smul t x _ h => rw [inner_smul_right, h, mul_zero]
  exact inner_self_eq_zero.1 (this u hu)

/-- the supporting plane of a region touches the twelve points exactly at its corners -/
lemma normal (hv : IsShell v) {f : Finset (Fin 12)} (hf : Reg v f) :
    ∃ n : V3, ∀ j, ⟪n, v j⟫ ≤ 1 ∧ (⟪n, v j⟫ = 1 ↔ j ∈ f) := by
  have hne : f.Nonempty := by
    rcases hf with h | ⟨a, c, b, d, rfl, _⟩
    · exact card_pos.1 (by rw [h.1]; norm_num)
    · exact ⟨a, by simp⟩
  obtain ⟨i, hi⟩ := hne
  rcases hf with hf | hf
  · obtain ⟨a, c, rfl, h1, h2, h3⟩ := tri_at hf hi
    refine ⟨(1 / 2 : ℝ) • (v i + v a + v c), fun j => ?_⟩
    have e : ⟪(1 / 2 : ℝ) • (v i + v a + v c), v j⟫ = (⟪v i, v j⟫ + ⟪v a, v j⟫ + ⟪v c, v j⟫) / 2 := by
      rw [inner_smul_left, inner_add_left, inner_add_left]; simp; ring
    rw [e]
    by_cases hj : j ∈ ({i, a, c} : Finset (Fin 12))
    · have : (⟪v i, v j⟫ + ⟪v a, v j⟫ + ⟪v c, v j⟫) / 2 = 1 := by
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · rw [nn hv, cs a j, cs c j, h1, h2]; norm_num
        · rw [nn hv, cs c j, h1, h3]; norm_num
        · rw [nn hv, h2, h3]; norm_num
      exact ⟨this.le, by simp only [this, hj]⟩
    · have hj' := hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      have a1 := dot_le hv (Ne.symm hj.1); have a2 := dot_le hv (Ne.symm hj.2.1); have a3 := dot_le hv (Ne.symm hj.2.2)
      exact ⟨by linarith, fun h => by linarith, fun h => absurd h hj'⟩
  · obtain ⟨a, c, d, hs, rfl⟩ := sqAt_of hf hi
    have hsum := hs.sum hv
    have hs' := hs
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
    refine ⟨v i + v d, fun j => ?_⟩
    rw [inner_add_left]
    by_cases hj : j ∈ ({i, a, c, d} : Finset (Fin 12))
    · have : ⟪v i, v j⟫ + ⟪v d, v j⟫ = 1 := by
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · rw [nn hv, cs d j, h6]; norm_num
        · rw [cs d j, h1, h4]; norm_num
        · rw [cs d j, h2, h5]; norm_num
        · rw [nn hv, h6]; norm_num
      exact ⟨this.le, by simp only [this, hj]⟩
    · have hj' := hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      have a1 := dot_le hv (Ne.symm hj.1); have a2 := dot_le hv (Ne.symm hj.2.2.2)
      have a3 := dot_le hv (Ne.symm hj.2.1); have a4 := dot_le hv (Ne.symm hj.2.2.1)
      refine ⟨by linarith, fun h => ?_, fun h => absurd h hj'⟩
      exfalso
      have b1 : ⟪v i, v j⟫ = 1 / 2 := by linarith
      have b2 : ⟪v d, v j⟫ = 1 / 2 := by linarith
      have b3 : ⟪v a, v j⟫ + ⟪v c, v j⟫ = 1 := by rw [← inner_add_left, ← hsum, inner_add_left]; linarith
      have b4 : ⟪v a, v j⟫ = 1 / 2 := by linarith
      have z : v j - (1 / 2 : ℝ) • (v i + v d) = 0 := by
        have cp : ∀ x : V3, ⟪v j - (1 / 2 : ℝ) • (v i + v d), x⟫ = ⟪x, v j⟫ - (⟪v i, x⟫ + ⟪v d, x⟫) / 2 := by
          intro x; rw [inner_sub_left, inner_smul_left, inner_add_left, real_inner_comm]; simp; ring
        refine orth3 (nn hv i) (nn hv d) (nn hv a) (by rw [h6, h1, cs d a, h4]; norm_num [gramD]) ?_ ?_ ?_
        · rw [cp, b1, nn hv, cs d i, h6]; norm_num
        · rw [cp, b2, nn hv, h6]; norm_num
        · rw [cp, b4, h1, cs d a, h4]; norm_num
      have := congrArg (fun x => ⟪x, v j⟫) z
      simp only [inner_sub_left, inner_smul_left, inner_add_left, nn hv, b1, b2, inner_zero_left] at this
      norm_num at this

/-- three corners of a region are independent -/
lemma orth_reg (hv : IsShell v) {f : Finset (Fin 12)} (hf : Reg v f) {i j k : Fin 12} (hi : i ∈ f) (hj : j ∈ f)
    (hk : k ∈ f) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {u : V3} (h1 : ⟪u, v i⟫ = 0) (h2 : ⟪u, v j⟫ = 0)
    (h3 : ⟪u, v k⟫ = 0) : u = 0 := by
  refine orth3 (nn hv i) (nn hv j) (nn hv k) ?_ h1 h2 h3
  rcases hf with hf | hf
  · rw [hf.2 i hi j hj hij, hf.2 i hi k hk hik, hf.2 j hj k hk hjk]; norm_num [gramD]
  · obtain ⟨a, c, d, ⟨g1, g2, g3, g4, g5, g6⟩, rfl⟩ := sqAt_of hf hi
    have g3' := (cs c a).trans g3; have g4' := (cs d a).trans g4; have g5' := (cs d c).trans g5
    simp only [mem_insert, mem_singleton] at hj hk
    rcases hj with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | (simp only [g1, g2, g3, g4, g5, g6, g3', g4', g5']; norm_num [gramD])

/-- two regions with three common corners are equal -/
lemma reg_eq (hv : IsShell v) {f g : Finset (Fin 12)} (hf : Reg v f) (hg : Reg v g) {i j k : Fin 12}
    (hi : i ∈ f ∧ i ∈ g) (hj : j ∈ f ∧ j ∈ g) (hk : k ∈ f ∧ k ∈ g) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    f = g := by
  obtain ⟨n, hn⟩ := normal hv hf
  obtain ⟨m, hm⟩ := normal hv hg
  have z : ∀ x, x ∈ f ∧ x ∈ g → ⟪n - m, v x⟫ = 0 := by
    intro x hx; rw [inner_sub_left, (hn x).2.2 hx.1, (hm x).2.2 hx.2, sub_self]
  have := sub_eq_zero.1 (orth_reg hv hf hi.1 hj.1 hk.1 hij hik hjk (z i hi) (z j hj) (z k hk))
  ext x; rw [← (hn x).2, ← (hm x).2, this]

lemma reg_third {f : Finset (Fin 12)} (hf : Reg v f) (i j : Fin 12) : ∃ w ∈ f, w ≠ i ∧ w ≠ j := by
  have : 3 ≤ f.card := by
    rcases hf with h | ⟨_, _, _, _, _, h, _⟩
    · exact h.1.ge
    · omega
  by_contra hc
  push Not at hc
  have : f ⊆ {i, j} := fun w hw => by
    by_cases h : w = i
    · simp [h]
    · simp [hc w hw h]
  have := (card_le_card this).trans (card_le_two)
  omega

/-- **A face of the triangulation with a contact as a side lies in a region.** -/
lemma face_in (hv : IsShell v) {T : SphereTri 12} (hT : IsShellTri v T) {a c x : Fin 12}
    (hf : {a, c, x} ∈ T.faces) (hac : a ≠ c) (hax : a ≠ x) (hcx : c ≠ x) {R₁ R₂ : Finset (Fin 12)}
    (h1 : Reg v R₁) (h2 : Reg v R₂) (hne : R₁ ≠ R₂) (a1 : a ∈ R₁) (c1 : c ∈ R₁) (a2 : a ∈ R₂) (c2 : c ∈ R₂) :
    ({a, c, x} : Finset (Fin 12)) ⊆ R₁ ∨ ({a, c, x} : Finset (Fin 12)) ⊆ R₂ := by
  obtain ⟨n₁, hn₁⟩ := normal hv h1
  obtain ⟨n₂, hn₂⟩ := normal hv h2
  obtain ⟨m', h, _, hh, hm1, hm2⟩ := hT.support _ hf
  have h0 : 0 < h := by linarith
  set m := h⁻¹ • m' with hm
  have me : ∀ j, ⟪m, v j⟫ = h⁻¹ * ⟪m', v j⟫ := fun j => by rw [hm, inner_smul_left]; simp
  have mle : ∀ j, ⟪m, v j⟫ ≤ 1 := fun j => by
    rw [me, inv_mul_le_iff₀ h0, mul_one]; exact hm2 j
  clear_value m
  have meq : ∀ j ∈ ({a, c, x} : Finset (Fin 12)), ⟪m, v j⟫ = 1 := fun j hj => by
    rw [me, hm1 j hj, inv_mul_cancel₀ h0.ne']
  obtain ⟨w, w1, wa, wc⟩ := reg_third h1 a c
  obtain ⟨y, y2, ya, yc⟩ := reg_third h2 a c
  have ov : ∀ z, z ≠ a → z ≠ c → z ∈ R₁ → z ∉ R₂ := fun z za zc z1 z2 =>
    hne (reg_eq hv h1 h2 ⟨a1, a2⟩ ⟨c1, c2⟩ ⟨z1, z2⟩ hac za.symm zc.symm)
  have lt2 : ⟪n₂, v w⟫ < 1 := lt_of_le_of_ne (hn₂ w).1 fun e => ov w wa wc w1 ((hn₂ w).2.1 e)
  have lt1 : ⟪n₁, v y⟫ < 1 := lt_of_le_of_ne (hn₁ y).1 fun e => ov y ya yc ((hn₁ y).2.1 e) y2
  have e1w := (hn₁ w).2.2 w1
  have e2y := (hn₂ y).2.2 y2
  -- `m = n₁ + t (n₂ - n₁)`
  obtain ⟨t, ht⟩ : ∃ t, t = (⟪m, v w⟫ - 1) / (⟪n₂, v w⟫ - 1) := ⟨_, rfl⟩
  have ht' : t * (⟪n₂, v w⟫ - 1) = ⟪m, v w⟫ - 1 := by rw [ht]; exact div_mul_cancel₀ _ (by linarith)
  have hmt : m - (n₁ + t • (n₂ - n₁)) = 0 := by
    have ex : ∀ z : V3, ⟪m - (n₁ + t • (n₂ - n₁)), z⟫ = ⟪m, z⟫ - (⟪n₁, z⟫ + t * (⟪n₂, z⟫ - ⟪n₁, z⟫)) := by
      intro z; rw [inner_sub_left, inner_add_left, inner_smul_left, inner_sub_left]; simp
    refine orth_reg hv h1 a1 c1 w1 hac wa.symm wc.symm ?_ ?_ ?_
    · rw [ex, meq a (by simp), (hn₁ a).2.2 a1, (hn₂ a).2.2 a2]; ring
    · rw [ex, meq c (by simp), (hn₁ c).2.2 c1, (hn₂ c).2.2 c2]; ring
    · rw [ex, e1w, ht']; ring
  have val : ∀ j, ⟪m, v j⟫ = ⟪n₁, v j⟫ + t * (⟪n₂, v j⟫ - ⟪n₁, v j⟫) := by
    intro j
    rw [sub_eq_zero.1 hmt, inner_add_left, inner_smul_left, inner_sub_left]; simp
  have t0 : 0 ≤ t := by
    rw [ht]; exact div_nonneg_of_nonpos (by linarith [mle w]) (by linarith)
  have t1 : t ≤ 1 := by
    have := mle y; rw [val, e2y] at this
    by_contra hc; push Not at hc
    nlinarith
  have vx := val x
  rw [meq x (by simp)] at vx
  have l1 := (hn₁ x).1
  have l2 := (hn₂ x).1
  by_cases hx : x ∈ R₁
  · left; intro j hj; simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  · right
    have s1 : ⟪n₁, v x⟫ < 1 := lt_of_le_of_ne l1 fun e => hx ((hn₁ x).2.1 e)
    have : ⟪n₂, v x⟫ = 1 := by
      by_contra hc
      have s2 : ⟪n₂, v x⟫ < 1 := lt_of_le_of_ne l2 hc
      nlinarith [mul_nonneg t0 (sub_nonneg.2 l2), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 l1)]
    have x2 := (hn₂ x).2.1 this
    intro j hj; simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption

/-- the interiors of two regions are disjoint -/
lemma reg_disjoint (hv : IsShell v) {f g : Finset (Fin 12)} (hf : Reg v f) (hg : Reg v g) (hne : f ≠ g) :
    Disjoint (interior (coneOn v f)) (interior (coneOn v g)) := by
  obtain ⟨n, hn⟩ := normal hv hf
  obtain ⟨m, hm⟩ := normal hv hg
  have le : ∀ (f : Finset (Fin 12)) (n m : V3), (∀ j ∈ f, ⟪n, v j⟫ = 1) → (∀ j, ⟪m, v j⟫ ≤ 1) →
      ∀ x ∈ coneOn v f, ⟪m, x⟫ ≤ ⟪n, x⟫ := by
    rintro f n m h1 h2 x ⟨c, c0, rfl⟩
    rw [inner_sum, inner_sum]
    refine sum_le_sum fun i hi => ?_
    rw [inner_smul_right, inner_smul_right, h1 i hi]
    exact mul_le_mul_of_nonneg_left (h2 i) (c0 i)
  rw [Set.disjoint_left]
  intro x hx hx'
  have eq : ∀ y ∈ interior (coneOn v f) ∩ interior (coneOn v g), ⟪n - m, y⟫ = 0 := by
    intro y hy
    have k1 := le f n m (fun j hj => (hn j).2.2 hj) (fun j => (hm j).1) y (interior_subset hy.1)
    have k2 := le g m n (fun j hj => (hm j).2.2 hj) (fun j => (hn j).1) y (interior_subset hy.2)
    rw [inner_sub_left]; linarith
  have ho : IsOpen (interior (coneOn v f) ∩ interior (coneOn v g)) := isOpen_interior.inter isOpen_interior
  have hcont : Continuous fun s : ℝ => x + s • (n - m) := by fun_prop
  have hev : ∀ᶠ s in nhds (0:ℝ), x + s • (n - m) ∈ interior (coneOn v f) ∩ interior (coneOn v g) :=
    hcont.continuousAt.eventually_mem (ho.mem_nhds (by simpa using And.intro hx hx'))
  obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
    ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), _ ∧ s ∈ Set.Ioi (0:ℝ)).exists
  have e1 := eq _ hs
  rw [inner_add_right, eq x ⟨hx, hx'⟩, inner_smul_right, zero_add] at e1
  have e2 := (mul_eq_zero.1 e1).resolve_left (ne_of_gt hs0)
  have e3 := sub_eq_zero.1 (inner_self_eq_zero.1 e2)
  apply hne
  ext j; rw [← (hn j).2, ← (hm j).2, e3]

/-! ### Every face of the triangulation has a contact as a side -/

open Classical in
lemma face_contact (hv : IsShell v) {T : SphereTri 12} (hT : IsShellTri v T)
    (h4 : ∀ i, (univ.filter fun j => ⟪v i, v j⟫ = 1 / 2).card = 4)
    (h8 : (univ.filter (IsTri v)).card = 8) {f : Finset (Fin 12)} (hf : f ∈ T.faces) :
    ∃ a c x, f = {a, c, x} ∧ a ≠ c ∧ a ≠ x ∧ c ≠ x ∧ ⟪v a, v c⟫ = 1 / 2 := by
  by_contra hcon
  push Not at hcon
  -- the number of contact sides of a face
  let con : Finset (Fin 12) → ℕ := fun g => ((g.powersetCard 2).filter fun e => ¬ LPair v e).card
  have c0 : con f = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
    intro e he
    rw [mem_powersetCard] at he
    obtain ⟨a, c, hac, rfl⟩ := card_eq_two.1 he.2
    rw [not_not, lpair_iff hac]
    rintro ⟨_, h⟩
    obtain ⟨x, hx⟩ : ∃ x, f \ {a, c} = {x} := card_eq_one.1 (by
      rw [card_sdiff_of_subset he.1, T.card_face f hf, card_pair hac])
    have hxn : x ∉ ({a, c} : Finset (Fin 12)) := by
      have : x ∈ f \ {a, c} := by rw [hx]; simp
      exact (mem_sdiff.1 this).2
    simp only [mem_insert, mem_singleton, not_or] at hxn
    exact hcon a c x (by rw [← union_sdiff_of_subset he.1, hx]; ext z; simp) hac (Ne.symm hxn.1) (Ne.symm hxn.2) h
  have c3 : ∀ g ∈ T.faces, con g ≤ 2 + if IsTri v g then 1 else 0 := by
    intro g hg
    have hP : (g.powersetCard 2).card = 3 := by rw [card_powersetCard, T.card_face g hg]; decide
    split_ifs with ht
    · exact (card_filter_le _ _).trans hP.le
    · by_contra hc
      have : con g = (g.powersetCard 2).card := le_antisymm (card_filter_le _ _) (by omega)
      refine ht ⟨T.card_face g hg, fun i hi j hj hij => ?_⟩
      have := (card_filter_eq_iff.1 this) {i, j} (mem_powersetCard.2
        ⟨insert_subset hi (singleton_subset_iff.2 hj), card_pair hij⟩)
      rw [lpair_iff hij, not_not] at this
      exact this.2
  -- upper bound of the sum over the faces
  have up : ∑ g ∈ T.faces, con g ≤ 46 := by
    rw [← add_sum_erase _ _ hf, c0, zero_add]
    refine (sum_le_sum fun g hg => c3 g (mem_of_mem_erase hg)).trans ?_
    rw [sum_add_distrib, sum_const, card_erase_of_mem hf, card20, ← card_filter]
    have : ((T.faces.erase f).filter fun g => IsTri v g).card ≤ 8 := by
      rw [← h8]; exact card_le_card (filter_subset_filter _ (subset_univ _))
    simp only [smul_eq_mul]; omega
  -- and its value `48`
  have sum2 : ∑ g ∈ T.faces, con g = 2 * ((Ed T).filter fun e => ¬ LPair v e).card := by
    have := sum_flip (T := T) (fun e _ => if ¬ LPair v e then (1:ℝ) else 0)
    have l : ∑ g ∈ T.faces, (con g : ℝ) = 2 * (((Ed T).filter fun e => ¬ LPair v e).card : ℝ) := by
      have e1 : ∀ g ∈ T.faces, (con g : ℝ) = ∑ e ∈ g.powersetCard 2, if ¬ LPair v e then (1:ℝ) else 0 := by
        intro g _; simp only [con]; rw [card_filter]; push_cast; rfl
      rw [sum_congr rfl e1, this, sum_congr rfl (g := fun e => 2 * if ¬ LPair v e then (1:ℝ) else 0)
        (fun e he => by rw [sum_const, Ed_two he]; simp), ← mul_sum, card_filter]
      push_cast; rfl
    exact_mod_cast l
  set P : Finset (Fin 12 × Fin 12) := univ.filter fun p => ⟪v p.1, v p.2⟫ = 1 / 2 with hP
  have hP48 : P.card = 48 := by
    have : P.card = ∑ i, (univ.filter fun j => ⟪v i, v j⟫ = 1 / 2).card := by
      simp only [hP, card_filter, ← univ_product_univ, sum_product]
    rw [this, sum_congr rfl fun i _ => h4 i]; simp
  have him : P.image (fun p => ({p.1, p.2} : Finset (Fin 12))) ⊆ (Ed T).filter fun e => ¬ LPair v e := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    have hd := (mem_filter.1 hp).2
    have hn := ne_of_dot hv hd (by norm_num)
    rw [mem_filter, mem_Ed, lpair_iff hn, not_not]
    obtain ⟨_, g, hg, g1, g2⟩ := hT.contact_edge _ _ hn hd
    exact ⟨⟨card_pair hn, g, hg, insert_subset g1 (singleton_subset_iff.2 g2)⟩, hn, hd⟩
  have hfib : P.card ≤ 2 * (P.image (fun p => ({p.1, p.2} : Finset (Fin 12)))).card := by
    refine card_le_mul_card_image P 2 ?_
    intro e he
    obtain ⟨p, _, rfl⟩ := mem_image.1 he
    have : (P.filter fun q => ({q.1, q.2} : Finset (Fin 12)) = {p.1, p.2}) ⊆ {(p.1, p.2), (p.2, p.1)} := by
      intro q hq
      rcases pair_eq (mem_filter.1 hq).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, h1, h2]
      · simp [Prod.ext_iff, h1, h2]
    exact (card_le_card this).trans card_le_two
  have := card_le_card him
  omega

/-- **The division of the sphere** in Theorem 24.1, from the gaps at the points and the squares. -/
theorem divides_of_local (hv : IsShell v) (hG : ∀ i, GapsAt v i)
    (h4 : ∀ i a c, ⟪v i, v a⟫ = 1 / 2 → ⟪v i, v c⟫ = 1 / 2 → ⟪v a, v c⟫ = 0 →
      ∃ d, ⟪v a, v d⟫ = 1 / 2 ∧ ⟪v c, v d⟫ = 1 / 2 ∧ ⟪v i, v d⟫ = 0) : Divides v := by
  classical
  have hc := counts_at hv hG h4
  obtain ⟨n8, n6⟩ := count_regions fun i => ⟨(hc i).1, (hc i).2.1⟩
  have mem : ∀ f, f ∈ univ.filter (IsTri v) ∪ univ.filter (IsSq v) ↔ Reg v f := by
    intro f; simp [Reg]
  obtain ⟨T, hT⟩ := shellTriExists v hv
  have k4 : ∀ i, (univ.filter fun j => ⟪v i, v j⟫ = 1 / 2).card = 4 := by
    intro i
    obtain ⟨q, hq, hqc, _⟩ := hG i
    have : (univ.filter fun j => ⟪v i, v j⟫ = 1 / 2) = univ.image q := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_image]; exact hqc j
    rw [this, card_image_of_injective _ hq]; simp
  refine ⟨univ.filter (IsTri v), univ.filter (IsSq v), by simp, by simp, n8, n6,
    fun i => ⟨(hc i).1, (hc i).2.1⟩, ?_, ?_, ?_⟩
  · refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨f, hf, c, c0, hp⟩ := hT.cover p
    obtain ⟨a, b, x, rfl, hab, hax, hbx, hd⟩ := face_contact hv hT k4 n8 hf
    obtain ⟨R₁, R₂, hne, hR⟩ := card_eq_two.1 ((hc a).2.2 b hd)
    have m1 : R₁ ∈ univ.filter fun f => Reg v f ∧ a ∈ f ∧ b ∈ f := by rw [hR]; simp
    have m2 : R₂ ∈ univ.filter fun f => Reg v f ∧ a ∈ f ∧ b ∈ f := by rw [hR]; simp
    rw [mem_filter] at m1 m2
    have sub : ∃ R, Reg v R ∧ ({a, b, x} : Finset (Fin 12)) ⊆ R := by
      rcases face_in hv hT hf hab hax hbx m1.2.1 m2.2.1 hne m1.2.2.1 m1.2.2.2 m2.2.2.1 m2.2.2.2 with h | h
      · exact ⟨_, m1.2.1, h⟩
      · exact ⟨_, m2.2.1, h⟩
    obtain ⟨R, hR1, hR2⟩ := sub
    rw [Set.mem_iUnion₂]
    refine ⟨R, (mem R).2 hR1, fun i => if i ∈ ({a, b, x} : Finset (Fin 12)) then c i else 0, ?_, ?_⟩
    · intro i; dsimp only; split_ifs
      · exact c0 i
      · exact le_rfl
    · rw [hp, ← sum_subset hR2]
      · exact sum_congr rfl fun i hi => by dsimp only; rw [if_pos hi]
      · intro i _ hi; dsimp only; rw [if_neg hi, zero_smul]
  · intro f hf g hg hne
    exact reg_disjoint hv ((mem f).1 hf) ((mem g).1 hg) hne
  · intro i j _ hd
    rw [← (hc i).2.2 j hd]
    congr 1; ext f
    simp only [mem_filter, mem_univ, true_and, mem f]

end KeplerHand.Shell
