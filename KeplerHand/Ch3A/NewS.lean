module

public import KeplerHand.Contracts.Ch3A

/-! Lemma `newS` of Chapter 3, from inequality (S1): summation over the faces.
All sums over faces are written as sums over ordered triples `(i,j,k)` with `{i,j,k}` a face. -/

@[expose] public section

open Finset
namespace KeplerHand
namespace FaceSum

variable {n : ℕ}

/-- ordered faces -/
def IsF (T : SphereTri n) (i j k : Fin n) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ({i, j, k} : Finset (Fin n)) ∈ T.faces
instance (T : SphereTri n) (i j k : Fin n) : Decidable (IsF T i j k) := by
  unfold IsF; infer_instance

theorem IsF.rot {T : SphereTri n} {i j k : Fin n} (h : IsF T i j k) : IsF T j k i := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨b, c.symm, a.symm, ?_⟩
  have : ({j, k, i} : Finset (Fin n)) = {i, j, k} := by ext x; simp; tauto
  rwa [this]
theorem isF_rot {T : SphereTri n} {i j k : Fin n} : IsF T j k i ↔ IsF T i j k :=
  ⟨fun h => h.rot.rot, IsF.rot⟩

/-- sum over ordered faces -/
def osum (T : SphereTri n) (g : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, if IsF T i j k then g i j k else 0

theorem osum_rot (T : SphereTri n) (g : Fin n → Fin n → Fin n → ℝ) :
    osum T (fun i j k => g j k i) = osum T g := by
  unfold osum
  calc _ = ∑ i, ∑ j, ∑ k, (if IsF T j k i then g j k i else 0) := by simp only [isF_rot]
    _ = ∑ j, ∑ i, ∑ k, (if IsF T j k i then g j k i else 0) := sum_comm
    _ = _ := sum_congr rfl fun j _ => sum_comm

theorem osum_add (T : SphereTri n) (f g : Fin n → Fin n → Fin n → ℝ) :
    osum T (fun i j k => f i j k + g i j k) = osum T f + osum T g := by
  unfold osum
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem osum_nonneg (T : SphereTri n) (g : Fin n → Fin n → Fin n → ℝ)
    (h : ∀ i j k, IsF T i j k → 0 ≤ g i j k) : 0 ≤ osum T g :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => by
    split_ifs with hf
    · exact h i j k hf
    · exact le_rfl

/-- If the three rotations of `g` add to a nonnegative number on each face, `g` sums to one. -/
theorem osum_nonneg_of_cyc (T : SphereTri n) (g : Fin n → Fin n → Fin n → ℝ)
    (h : ∀ i j k, IsF T i j k → 0 ≤ g i j k + g j k i + g k i j) : 0 ≤ osum T g := by
  have h1 := osum_nonneg T (fun i j k => g i j k + g j k i + g k i j) h
  rw [osum_add T (fun i j k => g i j k + g j k i) (fun i j k => g k i j),
    osum_add T g (fun i j k => g j k i), osum_rot T g,
    osum_rot T (fun i j k => g j k i), osum_rot T g] at h1
  linarith

/-- The two faces on each side of an edge: the vertices opposite `j k` are none or two. -/
theorem apex (T : SphereTri n) {j k : Fin n} (hjk : j ≠ k) :
    (∀ i, ¬ IsF T i j k) ∨ ∃ c d, c ≠ d ∧ IsF T c j k ∧ IsF T d j k ∧
      ∀ g : Fin n → ℝ, (∑ i, if IsF T i j k then g i else 0) = g c + g d := by
  by_cases h : ∀ i, ¬ IsF T i j k
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨i, hi⟩ := h
  have h2 := T.edge_two _ hi.2.2.2 {j, k} (by intro x; simp; tauto) (card_pair hjk)
  have hcard : (univ.filter fun i => IsF T i j k).card = 2 := by
    rw [← h2]
    refine card_bij (fun i _ => {i, j, k}) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      exact mem_filter.2 ⟨ha.2.2.2, by intro x; simp; tauto⟩
    · intro a ha b hb hab
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have : a ∈ ({b, j, k} : Finset (Fin n)) := by rw [← hab]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact h
      · exact absurd h ha.1
      · exact absurd h ha.2.2.1
    · intro f hf
      rw [mem_filter] at hf
      have hc := T.card_face f hf.1
      have : (f \ {j, k}).card = 1 := by
        rw [card_sdiff_of_subset hf.2, card_pair hjk, hc]
      obtain ⟨a, ha⟩ := card_eq_one.1 this
      have ham : a ∈ f \ {j, k} := by rw [ha]; simp
      have hfe : ({a, j, k} : Finset (Fin n)) = f := by
        have := sdiff_union_of_subset hf.2
        rw [ha] at this
        rw [← this]; rfl
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ham
      exact ⟨a, mem_filter.2 ⟨mem_univ _, ham.2.1, hjk, ham.2.2, hfe ▸ hf.1⟩, hfe⟩
  obtain ⟨c, d, hcd, hs⟩ := card_eq_two.1 hcard
  have hc : c ∈ univ.filter fun i => IsF T i j k := by rw [hs]; simp
  have hd : d ∈ univ.filter fun i => IsF T i j k := by rw [hs]; simp
  refine ⟨c, d, hcd, (mem_filter.1 hc).2, (mem_filter.1 hd).2, fun g => ?_⟩
  rw [← sum_filter, hs, sum_pair hcd]

/-- Summation edge by edge. -/
theorem osum_nonneg_of_edge (T : SphereTri n) (g : Fin n → Fin n → Fin n → ℝ)
    (h : ∀ j k c d, c ≠ d → IsF T c j k → IsF T d j k →
      (∀ i, IsF T i j k → i = c ∨ i = d) → 0 ≤ g c j k + g d j k) : 0 ≤ osum T g := by
  have : osum T g = ∑ j, ∑ k, ∑ i, if IsF T i j k then g i j k else 0 := by
    unfold osum
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [this]
  refine sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
  by_cases hjk : j = k
  · subst hjk
    exact le_of_eq (Eq.symm (sum_eq_zero fun i _ => ite_eq_right fun hf => hf.2.1 rfl))
  rcases apex T hjk with h0 | ⟨c, d, hcd, hc, hd, hs⟩
  · exact le_of_eq (Eq.symm (sum_eq_zero fun i _ => ite_eq_right (h0 i)))
  · rw [hs fun i => g i j k]
    refine h j k c d hcd hc hd fun i hi => ?_
    by_contra hne
    push Not at hne
    have := hs fun x => if x = i then 1 else 0
    simp only [hne.1.symm, hne.2.symm, ite_false, add_zero] at this
    rw [sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)] at this
    simp [hi] at this

/-- Sum over the faces at a vertex, both orders of the other two corners. -/
theorem sum_faces_at (T : SphereTri n) (i : Fin n) (φ : Fin n → Fin n → ℝ) :
    ∑ f ∈ T.faces.filter (i ∈ ·), ∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a, φ a b =
      ∑ j, ∑ k, if IsF T i j k then φ j k else 0 := by
  have h1 : ∀ f ∈ T.faces.filter (i ∈ ·),
      ∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a, φ a b =
      ∑ a, ∑ b, if (a ≠ i ∧ a ∈ f) ∧ b ≠ a ∧ b ≠ i ∧ b ∈ f then φ a b else 0 := by
    intro f _
    rw [← sum_filter_add_sum_filter_not univ (fun a => a ∈ f.erase i)]
    rw [show (∑ x ∈ univ.filter (fun a => ¬ a ∈ f.erase i),
      ∑ b, if (x ≠ i ∧ x ∈ f) ∧ b ≠ x ∧ b ≠ i ∧ b ∈ f then φ x b else 0) = 0 from
        sum_eq_zero fun a ha => sum_eq_zero fun b _ => ite_eq_right fun hh => by
          simp only [mem_filter, mem_univ, true_and, mem_erase] at ha
          exact ha hh.1]
    rw [add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [mem_erase] at ha
    simp [ha.1, ha.2]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases hf : IsF T i a b
  · rw [ite_eq_left hf, sum_eq_single ({i, a, b} : Finset (Fin n))]
    · rw [ite_eq_left]
      refine ⟨⟨hf.1.symm, by simp⟩, hf.2.1.symm, hf.2.2.1.symm, by simp⟩
    · intro f hfm hne
      rw [ite_eq_right]
      rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      rw [mem_filter] at hfm
      refine hne (Eq.symm (eq_of_subset_of_card_le ?_ ?_))
      · intro x; simp only [mem_insert, mem_singleton]
        rintro (rfl | rfl | rfl)
        exacts [hfm.2, h2, h5]
      · rw [T.card_face f hfm.1, card_eq_three.2 ⟨i, a, b, h1.symm, h4.symm, h3.symm, rfl⟩]
    · intro hh
      exact absurd (mem_filter.2 ⟨hf.2.2.2, by simp⟩) hh
  · rw [ite_eq_right hf]
    refine sum_eq_zero fun f hfm => ite_eq_right ?_
    rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    rw [mem_filter] at hfm
    apply hf
    refine ⟨h1.symm, h3.symm, h4.symm, ?_⟩
    have : ({i, a, b} : Finset (Fin n)) = f := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x; simp only [mem_insert, mem_singleton]
        rintro (rfl | rfl | rfl)
        exacts [hfm.2, h2, h5]
      · rw [T.card_face f hfm.1, card_eq_three.2 ⟨i, a, b, h1.symm, h4.symm, h3.symm, rfl⟩]
    rw [this]; exact hfm.1

theorem count_at (T : SphereTri n) (i : Fin n) :
    (∑ j, ∑ k, if IsF T i j k then (1 : ℝ) else 0) = 2 * T.deg i := by
  rw [← sum_faces_at T i fun _ _ => 1]
  have : ∀ f ∈ T.faces.filter (i ∈ ·),
      (∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a, (1 : ℝ)) = 2 := by
    intro f hf
    rw [mem_filter] at hf
    have h2 : (f.erase i).card = 2 := by rw [card_erase_of_mem hf.2, T.card_face f hf.1]
    rw [sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp [h2]
    · intro a ha
      simp only [sum_const, card_erase_of_mem ha, h2]; norm_num
  rw [sum_congr rfl this, sum_const, SphereTri.deg]; simp [mul_comm]

theorem ang_at {p : Fin n → V3} {T : SphereTri n} (hT : IsHullTri p T) (i : Fin n) :
    (∑ j, ∑ k, if IsF T i j k then angAt p i j k else 0) = 4 * Real.pi := by
  rw [← sum_faces_at T i fun a b => angAt p i a b]
  have := hT.angle_sum i
  unfold faceAng at this
  rw [← sum_div] at this
  linarith

theorem sum_deg (T : SphereTri n) : ∑ v, (T.deg v : ℝ) = 3 * T.faces.card := by
  have : ∑ v, T.deg v = 3 * T.faces.card := by
    simp only [SphereTri.deg, card_filter]
    rw [sum_comm, sum_congr rfl (g := fun _ => 3)]
    · simp [mul_comm]
    · intro f hf
      simp [T.card_face f hf]
  exact_mod_cast this

/-- Vertex terms: weights and prices that only depend on the vertex. -/
theorem osum_vertex {p : Fin n → V3} {T : SphereTri n} (hT : IsHullTri p T) (W q : Fin n → ℝ) :
    osum T (fun i j k => W i * (angAt p i j k - Astar) + q i) =
      2 * ∑ i, (-(W i * Y (T.deg i)) + T.deg i * q i) := by
  unfold osum
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h1 := ang_at hT i
  have h2 := count_at T i
  have : (∑ j, ∑ k, if IsF T i j k then W i * (angAt p i j k - Astar) + q i else 0) =
      W i * (∑ j, ∑ k, if IsF T i j k then angAt p i j k else 0)
        + (q i - W i * Astar) * (∑ j, ∑ k, if IsF T i j k then (1 : ℝ) else 0) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [this, h1, h2]; unfold Y; ring

/-! ### Dots of a local configuration -/

theorem norm_dir {p : Fin n → V3} (hp : IsLocal p) (i : Fin n) : ‖dir p i‖ = 1 := by
  have := hp.one_le i
  unfold dir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]; linarith

theorem dot_comm (p : Fin n → V3) (i j : Fin n) : dot p i j = dot p j i := real_inner_comm _ _

theorem abs_dot_le {p : Fin n → V3} (hp : IsLocal p) (i j : Fin n) : |dot p i j| ≤ 1 := by
  have := abs_real_inner_le_norm (dir p i) (dir p j)
  rwa [norm_dir hp, norm_dir hp, one_mul] at this

theorem dot_le_contact {p : Fin n → V3} (hp : IsLocal p) {i j : Fin n} (h : i ≠ j) :
    dot p i j ≤ contact (1 + lift p i) (1 + lift p j) := by
  have h1 := hp.one_le i
  have h2 := hp.one_le j
  have h3 := hp.sep i j h
  have h4 := norm_sub_sq_real (p i) (p j)
  rw [dist_eq_norm] at h3
  have e : ∀ x : ℝ, 1 + (x - 1) = x := fun x => by ring
  unfold dot dir contact lift
  rw [e, e, real_inner_smul_left, real_inner_smul_right, le_div_iff₀ (by positivity)]
  have : ‖p i‖⁻¹ * (‖p j‖⁻¹ * inner ℝ (p i) (p j)) * (2 * ‖p i‖ * ‖p j‖) =
      2 * inner ℝ (p i) (p j) := by
    field_simp
  rw [this]; nlinarith

theorem gt_of_gram {a b c : ℝ} (ha : |a| ≤ 1) (h : 0 < gramD a b c) : -1 < a := by
  rcases (abs_le.1 ha).1.eq_or_lt with h1 | h1
  · subst h1; unfold gramD at h; nlinarith [sq_nonneg (b + c)]
  · exact h1

end FaceSum

open FaceSum Supported

theorem Supported.Cf_comm (l l' : Lab) (b c t : ℝ) : Cf l l' b c t = Cf l' l c b t := by
  cases l <;> cases l' <;> simp only [Cf, lamLL] <;> ring_nf
theorem Supported.Cf_nonneg (l l' : Lab) (b c t : ℝ) : 0 ≤ Cf l l' b c t := by
  cases l <;> cases l' <;> simp only [Cf, CHL] <;> exact le_max_right _ _

theorem adm_of_face {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p)
    (hT : IsHullTri p T) (hU : U p ≤ 0.26) {i j k : Fin n} (h : IsF T i j k) :
    Adm (lift p i) (lift p j) (lift p k) (dot p j k) (dot p k i) (dot p i j) := by
  have hl : ∀ v, 0 ≤ lift p v := fun v => by have := hp.one_le v; unfold lift; linarith
  have hh := hT.height i j k h.1 h.2.1 h.2.2.1 h.2.2.2
  have hg := hh.1
  have hs : ∑ v ∈ ({i, j, k} : Finset (Fin n)), lift p v ≤ U p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hl v
  rw [sum_insert (by simp [h.1, h.2.2.1]), sum_pair h.2.1] at hs
  exact
    { h₁ := hl i, h₂ := hl j, h₃ := hl k, sum := by linarith
      lo₁ := gt_of_gram (abs_dot_le hp _ _) hg
      lo₂ := gt_of_gram (abs_dot_le hp _ _) (b := dot p i j) (c := dot p j k)
        (by unfold gramD at hg ⊢; linarith)
      lo₃ := gt_of_gram (abs_dot_le hp _ _) (b := dot p j k) (c := dot p k i)
        (by unfold gramD at hg ⊢; linarith)
      le₁ := dot_le_contact hp h.2.1
      le₂ := dot_le_contact hp h.2.2.1.symm
      le₃ := dot_le_contact hp h.1
      height := hh }

/-- Edge terms cancel in pairs. -/
theorem edge_sum_nonneg {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hT : IsHullTri p T)
    (C : Fin n → Fin n → ℝ) (hC : ∀ j k, 0 ≤ C j k) :
    0 ≤ osum T (fun i j k => C j k * sgnAt p i j k) := by
  refine osum_nonneg_of_edge T _ fun j k c d hcd hc hd _ => ?_
  have e : ∀ x, ({j, k, x} : Finset (Fin n)) = {x, j, k} := fun x => by ext; simp; tauto
  have := hT.signed j k c d hc.2.1 hcd hc.1 hc.2.2.1 hd.1 hd.2.2.1
    (by rw [e]; exact hc.2.2.2) (by rw [e]; exact hd.2.2.2)
  rw [← mul_add]; exact mul_nonneg (hC j k) this

/-- the label of a vertex -/
def labS {n : ℕ} (S : Finset (Fin n)) (v : Fin n) : Lab := if v ∈ S then .H else .L

theorem transfer_sum_nonpos {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p)
    {S : Finset (Fin n)} (hS : IsSupported T S) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ osum T (fun i j k => -Tf τ (labS S i) (labS S j) (labS S k)
      (lift p j) (lift p k) (dot p j k)) := by
  refine osum_nonneg_of_edge T _ fun j k c d hcd hc hd hall => ?_
  have hD : 0 ≤ τ * (contact (1 + lift p j) (1 + lift p k) - dot p j k) :=
    mul_nonneg hτ (sub_nonneg.2 (dot_le_contact hp hc.2.1))
  by_cases hj : j ∈ S
  swap
  · simp only [labS, hj, ite_false]; split_ifs <;> simp [Tf]
  by_cases hk : k ∈ S
  swap
  · simp only [labS, hk, ite_false]; split_ifs <;> simp [Tf]
  have : c ∈ S ∨ d ∈ S := by
    obtain ⟨f, hf, h1, h2, h3⟩ := hS j hj k hk
      ⟨hc.2.1, _, hc.2.2.2, by simp, by simp⟩
    have hcard : (f \ {j, k}).card = 1 := by
      rw [card_sdiff_of_subset (by intro x; simp; rintro (rfl | rfl) <;> assumption),
        card_pair hc.2.1, T.card_face f hf]
    obtain ⟨a, ha⟩ := card_eq_one.1 hcard
    have ham : a ∈ f \ {j, k} := by rw [ha]; simp
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ham
    have hfa : ({a, j, k} : Finset (Fin n)) = f := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x; simp only [mem_insert, mem_singleton]
        rintro (rfl | rfl | rfl)
        exacts [ham.1, h1, h2]
      · rw [T.card_face f hf, card_eq_three.2 ⟨a, j, k, ham.2.1, ham.2.2, hc.2.1, rfl⟩]
    rcases hall a ⟨ham.2.1, hc.2.1, ham.2.2, hfa ▸ hf⟩ with rfl | rfl
    · exact Or.inl (h3 ham.1)
    · exact Or.inr (h3 ham.1)
  simp only [labS, hj, hk, ite_true]
  rcases this with h | h <;> simp only [h, ite_true] <;> split_ifs <;> simp only [Tf] <;> linarith

/-- Summation of (S1) over the sphere. -/
theorem supp_sum (h : S1) {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p)
    (hT : IsHullTri p T) (hU : U p ≤ 0.26) {S : Finset (Fin n)} (hS : IsSupported T S) :
    0 ≤ ∑ i, (-(Wt (labS S i) (lift p i) * Y (T.deg i))
      + T.deg i * (pr3 (labS S i) * lift p i)) := by
  have h1 := osum_nonneg_of_cyc T (fun i j k =>
    (Wt (labS S i) (lift p i) * (angAt p i j k - Astar) + pr3 (labS S i) * lift p i)
      + (-(Cf (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k) * sgnAt p i j k)
      + Tf 0.295 (labS S i) (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k)))
    (fun i j k hf => by
      have := h (labS S i) (labS S j) (labS S k) _ _ _ _ _ _ (adm_of_face hp hT hU hf)
      unfold score at this
      unfold angAt sgnAt
      linarith)
  rw [osum_add, osum_vertex hT, osum_add] at h1
  have h2 := edge_sum_nonneg hT
    (fun j k => Cf (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k))
    (fun j k => Cf_nonneg _ _ _ _ _)
  have h3 := transfer_sum_nonpos hp hS (τ := 0.295) (by norm_num)
  have hneg : ∀ g : Fin n → Fin n → Fin n → ℝ, osum T (fun i j k => -g i j k) = -osum T g := by
    intro g
    have := osum_add T g (fun i j k => -g i j k)
    simp only [add_neg_cancel] at this
    have h0 : osum T (fun _ _ _ => (0 : ℝ)) = 0 := by unfold osum; simp
    linarith
  rw [hneg] at h1 h3
  linarith

/-! ### Constants -/

theorem Astar_gt_aux : 1.230958 < Astar := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hs := Real.sum_lt_sin_of_pos (x := 0.339838) (by norm_num) (n := 4) (by decide) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hs
  have hc : Real.cos (Real.pi / 2 - 0.339838) = Real.sin 0.339838 := Real.cos_pi_div_two_sub _
  have : Real.pi / 2 - 0.339838 < Astar := by
    unfold Astar
    rw [← Real.arccos_cos (x := Real.pi / 2 - 0.339838) (by linarith) (by linarith), hc]
    refine Real.arccos_lt_arccos (by norm_num) ?_ (Real.sin_le_one _)
    norm_num; linarith
  linarith

/-- The end of the summation, for a common bound `m` of the price expressions. -/
theorem supp_final (h : S1) {p : Fin 13 → V3} {T : SphereTri 13} (hp : IsLocal p)
    (hT : IsHullTri p T) (hU : U p ≤ 0.26) {S : Finset (Fin 13)} (hS : IsSupported T S)
    {m : ℝ} (hm : 0 ≤ m)
    (hH : ∀ v ∈ S, T.deg v * 0.798 - 0.26 * Y (T.deg v) ≤ m)
    (hL : ∀ v ∉ S, T.deg v * 0.943 - 0.72 * Y (T.deg v) ≤ m) :
    66 * Astar - 26 * Real.pi + 0.46 * Zsum T S ≤ 0.26 * m := by
  have h1 := supp_sum h hp hT hU hS
  have hl : ∀ v, 0 ≤ lift p v := fun v => by have := hp.one_le v; unfold lift; linarith
  have h2 : ∑ i, (-(Wt (labS S i) (lift p i) * Y (T.deg i))
      + T.deg i * (pr3 (labS S i) * lift p i)) ≤
      ∑ i, (m * lift p i - Y (T.deg i) - 0.46 * (if i ∈ S then Y (T.deg i) else 0)) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · have := mul_le_mul_of_nonneg_right (hH i hi) (hl i)
      simp only [labS, hi, ite_true, Wt, pr3]; linarith
    · have := mul_le_mul_of_nonneg_right (hL i hi) (hl i)
      simp only [labS, hi, ite_false, Wt, pr3]; linarith
  have hY : ∑ i, Y (T.deg i) = 66 * Astar - 26 * Real.pi := by
    have := sum_deg T
    have hf := T.card_faces
    have hf' : (T.faces.card : ℝ) = 22 := by
      have : T.faces.card = 22 := by omega
      exact_mod_cast this
    unfold Y
    rw [sum_sub_distrib, ← sum_mul, this, hf']
    simp; ring
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hY] at h2
  rw [show (∑ i, if i ∈ S then Y (T.deg i) else 0) = Zsum T S by simp [Zsum]] at h2
  have h3 : m * ∑ i, lift p i ≤ m * 0.26 := mul_le_mul_of_nonneg_left hU hm
  linarith

/-- Lemma `newS`. -/
theorem newS (h : S1) : NewS := by
  intro p T hp hT hU S hS
  have hA := Astar_gt_aux
  have hA' : Astar < 1.24 := by
    have h1 := Real.sin_lt (x := 1 / 3) (by norm_num)
    have hq := Real.pi_lt_d6
    have hq' := Real.pi_gt_d6
    have hc : Real.cos (Real.pi / 2 - 1 / 3) = Real.sin (1 / 3) := Real.cos_pi_div_two_sub _
    have : Astar < Real.pi / 2 - 1 / 3 := by
      unfold Astar
      rw [← Real.arccos_cos (x := Real.pi / 2 - 1 / 3) (by linarith) (by linarith), hc]
      exact Real.arccos_lt_arccos (Real.neg_one_le_sin _) h1 (by norm_num)
    linarith
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  refine ⟨fun hd => ?_, fun hd hlow => ?_⟩
  · by_contra hZ
    push Not at hZ
    have := supp_final h hp hT hU hS (m := 4.98) (by norm_num)
      (fun v _ => by
        have : (T.deg v : ℝ) ≤ 7 := by exact_mod_cast hd v
        unfold Y; nlinarith)
      (fun v _ => by
        have : (T.deg v : ℝ) ≤ 7 := by exact_mod_cast hd v
        unfold Y; nlinarith)
    unfold Y at hZ; push_cast at hZ
    linarith
  · by_contra hZ
    push Not at hZ
    have := supp_final h hp hT hU hS (m := 4.752) (by norm_num)
      (fun v _ => by
        have : (T.deg v : ℝ) ≤ 6 := by exact_mod_cast hd v
        unfold Y; nlinarith)
      (fun v hv => by
        have : T.deg v ≤ 4 := by
          by_contra hh; exact hv (hlow v (by omega))
        have : (T.deg v : ℝ) ≤ 4 := by exact_mod_cast this
        unfold Y; nlinarith)
    unfold Y at hZ; push_cast at hZ
    linarith

end KeplerHand
