module

public import KeplerHand.Contracts.Ch6
public import KeplerHand.Contracts.Ch2Sum
public import KeplerHand.Contracts.Trig
public import KeplerHand.Contracts.Numerics

/-! Chapter 6, Section 2: summing (B1) over the two markings of each hexagon. -/

@[expose] public section

open Finset
namespace KeplerHand.Ch6
open Ch2 (Lab ct)
open Ch2.Lab

/-! ### Combinatorial data of a labelled face list, all decidable -/

/-- twice the total price at `i`, in units of `1/1000` -/
def pr (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (i : Fin 13) : ℕ :=
  ∑ f ∈ F.filter (i ∈ ·), ∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a, priceN (l i) (l a) (l b)

/-- the total sign of the transfer on the ordered edge `a b` -/
def coef (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (a b : Fin 13) : ℤ :=
  ∑ i, ∑ f ∈ F, if i ∈ f ∧ a ∈ f.erase i ∧ b ∈ (f.erase i).erase a then sg (l i) (l a) (l b) else 0

def AllAllowed (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ({i, j, k} : Finset (Fin 13)) ∈ F → Allowed (l i) (l j) (l k)
instance (l F) : Decidable (AllAllowed l F) := by unfold AllAllowed; infer_instance

lemma pair_sum {n : ℕ} (q : Fin n → Fin n → ℝ) (hq : ∀ a b, q a b = q b a) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (∑ a ∈ ({i, j, k} : Finset (Fin n)).erase i,
      ∑ b ∈ (({i, j, k} : Finset (Fin n)).erase i).erase a, q a b) / 2 = q j k := by
  have h1 : ({i, j, k} : Finset (Fin n)).erase i = {j, k} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have h2 : ({j, k} : Finset (Fin n)).erase j = {k} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have h3 : ({j, k} : Finset (Fin n)).erase k = {j} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  rw [h1, sum_pair hjk, h2, h3, sum_singleton, sum_singleton, hq k j]; ring

lemma priceN_swap (a b c : Lab) : priceN a b c = priceN a c b := by
  cases a <;> cases b <;> cases c <;> rfl
lemma sg_swap (a b c : Lab) : sg a b c = sg a c b := by
  cases a <;> cases b <;> cases c <;> rfl
lemma ct_swap (a b : ℝ) : ct a b = ct b a := contact_comm _ _
lemma Cedge_swap (j k : Lab) (b c t : ℝ) : Ch2.Cedge j k b c t = Ch2.Cedge k j c b t := by
  cases j <;> cases k <;> simp only [Ch2.Cedge, Ch2.lam, Ch2.W] <;> ring_nf
lemma C_swap (j k : Lab) (b c t : ℝ) : C j k b c t = C k j c b t := by
  have h := fun j k => Cedge_swap j k b c t
  cases j <;> cases k <;> simp only [C]
  case H.H => rw [add_comm b c]
  all_goals first | exact h L L | exact h L F | exact h F L | exact h F F | exact h H F | exact h F H
lemma C_nonneg (j k : Lab) (b c t : ℝ) : 0 ≤ C j k b c t := by
  cases j <;> cases k <;> simp only [C, Ch2.Cedge] <;> exact le_max_right _ _
lemma dot_comm {n : ℕ} (p : Fin n → V3) (i j : Fin n) : dot p i j = dot p j i :=
  real_inner_comm _ _

lemma abs_dot_le {n : ℕ} (p : Fin n → V3) (hp : IsLocal p) (i j : Fin n) : |dot p i j| ≤ 1 := by
  have h : ∀ i, ‖dir p i‖ = 1 := fun i => by
    have := hp.one_le i
    unfold dir; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]; linarith
  have := abs_real_inner_le_norm (dir p i) (dir p j)
  rwa [h, h, mul_one] at this

/-- The transfers cancel. -/
lemma transfer_zero (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13)))
    (hc : ∀ a b, coef l F a b = 0) (D : Fin 13 → Fin 13 → ℝ) :
    ∑ i, ∑ f ∈ F.filter (i ∈ ·), ∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a,
      ((sg (l i) (l a) (l b) : ℤ) : ℝ) * D a b = 0 := by
  have h : ∀ i, ∑ f ∈ F.filter (i ∈ ·), ∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a,
      ((sg (l i) (l a) (l b) : ℤ) : ℝ) * D a b = ∑ a, ∑ b, ∑ f ∈ F,
        ((if i ∈ f ∧ a ∈ f.erase i ∧ b ∈ (f.erase i).erase a then sg (l i) (l a) (l b) else 0 : ℤ)
          : ℝ) * D a b := by
    intro i
    rw [sum_filter]
    have : ∀ a, ∑ b, ∑ f ∈ F, ((if i ∈ f ∧ a ∈ f.erase i ∧ b ∈ (f.erase i).erase a
        then sg (l i) (l a) (l b) else 0 : ℤ) : ℝ) * D a b = ∑ f ∈ F, ∑ b,
        ((if i ∈ f ∧ a ∈ f.erase i ∧ b ∈ (f.erase i).erase a
          then sg (l i) (l a) (l b) else 0 : ℤ) : ℝ) * D a b := fun a => sum_comm
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    by_cases hi : i ∈ f
    · rw [ite_eq_left hi, ← sum_filter_add_sum_filter_not univ (· ∈ f.erase i)]
      rw [sum_eq_zero (s := univ.filter (¬ · ∈ f.erase i)), add_zero]
      · rw [filter_mem_eq_inter, univ_inter]
        refine sum_congr rfl fun a ha => ?_
        rw [← sum_filter_add_sum_filter_not univ (· ∈ (f.erase i).erase a)]
        rw [sum_eq_zero (s := univ.filter (¬ · ∈ (f.erase i).erase a)), add_zero]
        · rw [filter_mem_eq_inter, univ_inter]
          refine sum_congr rfl fun b hb => ?_
          rw [ite_eq_left ⟨hi, ha, hb⟩]
        · intro b hb
          rw [ite_eq_right (fun h => (mem_filter.1 hb).2 h.2.2)]; simp
      · intro a ha
        refine sum_eq_zero fun b _ => ?_
        rw [ite_eq_right (fun h => (mem_filter.1 ha).2 h.2.1)]; simp
    · rw [ite_eq_right hi]; symm
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      rw [ite_eq_right (fun h => hi h.1)]; simp
  simp_rw [h]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  simp_rw [← sum_mul]
  have := hc a b
  unfold coef at this
  have h2 := congrArg (Int.cast : ℤ → ℝ) this
  push_cast at h2 ⊢
  rw [h2, zero_mul]

/-- Sum of (B1) over the faces of a graph with face list `F` and labels `l`. -/
theorem belt_sum (hS : Ch2.SphereSum) (hB : BeltLocal) (hdot : DotLeContact) (htri : TriDotsOfLe)
    (p : Fin 13 → V3) (T : SphereTri 13) (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26)
    (F : Finset (Finset (Fin 13))) (σ : Equiv.Perm (Fin 13)) (hσ : T.faces = F.image (·.image σ))
    (l : Fin 13 → Lab) (hl : AllAllowed l F) (hc : ∀ a b, coef l F a b = 0) :
    0 ≤ ∑ i, (W (l i) (lift p (σ i)) *
        (2 * Real.pi - ((F.filter (i ∈ ·)).card : ℝ) * Astar)
          + (pr l F i : ℝ) / 2000 * lift p (σ i)) := by
  set u : Fin 13 → ℝ := lift p with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => by have := hp.one_le i; simp only [hu, lift]; linarith
  set m : Fin 13 → Lab := fun v => l (σ.symm v) with hm
  have himg : ∀ f : Finset (Fin 13), (f.image σ).image σ.symm = f := fun f => by
    rw [image_image]; simp
  have hinj : Function.Injective (fun f : Finset (Fin 13) => f.image σ) :=
    image_injective σ.injective
  have hm3 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ({i, j, k} : Finset (Fin 13)) ∈ T.faces →
      Allowed (m i) (m j) (m k) := by
    intro i j k h1 h2 h3 h
    rw [hσ, mem_image] at h
    obtain ⟨f, hf, hfe⟩ := h
    refine hl _ _ _ (σ.symm.injective.ne h1) (σ.symm.injective.ne h2) (σ.symm.injective.ne h3) ?_
    have : f = {σ.symm i, σ.symm j, σ.symm k} := by
      rw [← himg f, hfe]; simp [image_insert]
    rwa [← this]
  let D : Fin 13 → Fin 13 → ℝ := fun a b => 0.325 * (ct (u a) (u b) - dot p a b)
  let q : Fin 13 → Fin 13 → Fin 13 → ℝ := fun v a b =>
    (priceN (m v) (m a) (m b) : ℝ) / 1000 * u v + ((sg (m v) (m a) (m b) : ℤ) : ℝ) * D a b
  have hD : ∀ a b, D a b = D b a := fun a b => by
    simp only [D]; rw [ct_swap, dot_comm]
  have hq : ∀ v a b, q v a b = q v b a := fun v a b => by
    simp only [q]; rw [priceN_swap, sg_swap, hD]
  have key := hS 13 p T hT (fun v => W (m v) (u v))
    (fun v f => (∑ a ∈ f.erase v, ∑ b ∈ (f.erase v).erase a, q v a b) / 2)
    (fun a b => C (m a) (m b) (u a) (u b) (dot p a b))
    (fun a b => C_nonneg _ _ _ _ _) (fun a b => by
      rw [C_swap, dot_comm]) (by
    intro i j k h1 h2 h3 hf
    have hP1 := pair_sum (q i) (hq i) h1 h2 h3
    have hP2 := pair_sum (q j) (hq j) h2 h3.symm h1.symm
    have hP3 := pair_sum (q k) (hq k) h3.symm h1 h2.symm
    have e2 : ({j, k, i} : Finset (Fin 13)) = {i, j, k} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    have e3 : ({k, i, j} : Finset (Fin 13)) = {i, j, k} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e2] at hP2; rw [e3] at hP3
    beta_reduce
    rw [hP1, hP2, hP3]
    have hH := hT.height i j k h1 h2 h3 hf
    have ht := htri _ _ _ (abs_dot_le p hp j k) (abs_dot_le p hp k i) (abs_dot_le p hp i j) hH.1
    have hsum : u i + u j + u k ≤ 0.26 := by
      refine le_trans ?_ hU
      have : ∑ x ∈ ({i, j, k} : Finset (Fin 13)), u x ≤ ∑ x, u x :=
        sum_le_univ_sum_of_nonneg hu0
      rw [sum_insert (by simp [h1, h3]), sum_pair h2] at this
      unfold U; linarith
    have hb := hB (m i) (m j) (m k) (u i) (u j) (u k) (dot p j k) (dot p k i) (dot p i j)
      (hm3 i j k h1 h2 h3 hf) ⟨hu0 i, hu0 j, hu0 k, hsum⟩ ht.lo₁ ht.lo₂ ht.lo₃
      (hdot 13 p hp j k h2) (hdot 13 p hp k i h3.symm) (hdot 13 p hp i j h1) hH
    unfold R term at hb
    simp only [angAt, sgnAt, q, D]
    linarith)
  beta_reduce at key
  rw [← Equiv.sum_comp σ] at key
  have hmσ : ∀ i, m (σ i) = l i := fun i => by simp [hm]
  have hfil : ∀ i, T.faces.filter (σ i ∈ ·) = (F.filter (i ∈ ·)).image (·.image σ) := by
    intro i; rw [hσ, filter_image]; congr 1
    ext f; simp
  have hdeg : ∀ i, T.deg (σ i) = (F.filter (i ∈ ·)).card := by
    intro i; unfold SphereTri.deg; rw [hfil, card_image_of_injective _ hinj]
  have hsum : ∀ i, ∑ f ∈ T.faces.filter (σ i ∈ ·),
      (∑ a ∈ f.erase (σ i), ∑ b ∈ (f.erase (σ i)).erase a, q (σ i) a b) / 2 =
      (pr l F i : ℝ) / 2000 * u (σ i) + (∑ f ∈ F.filter (i ∈ ·), ∑ a ∈ f.erase i,
        ∑ b ∈ (f.erase i).erase a, ((sg (l i) (l a) (l b) : ℤ) : ℝ) * D (σ a) (σ b)) / 2 := by
    intro i
    rw [hfil, sum_image (fun _ _ _ _ h => hinj h), ← sum_div]
    have : ∀ f : Finset (Fin 13), ∑ a ∈ (f.image σ).erase (σ i),
        ∑ b ∈ ((f.image σ).erase (σ i)).erase a, q (σ i) a b =
        ∑ a ∈ f.erase i, ∑ b ∈ (f.erase i).erase a, q (σ i) (σ a) (σ b) := by
      intro f
      rw [← image_erase σ.injective, sum_image (fun _ _ _ _ h => σ.injective h)]
      refine sum_congr rfl fun a _ => ?_
      rw [← image_erase σ.injective, sum_image (fun _ _ _ _ h => σ.injective h)]
    simp_rw [this]
    simp only [q, hmσ, sum_add_distrib, pr]
    push_cast
    simp only [sum_div, sum_mul, add_div]
    congr 1
    refine sum_congr rfl fun f _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hmσ, hdeg, hsum] at key
  have ht0 := transfer_zero l F hc (fun a b => D (σ a) (σ b))
  have : ∑ i, (W (l i) (u (σ i)) * (2 * Real.pi - ((F.filter (i ∈ ·)).card : ℝ) * Astar)
          + (pr l F i : ℝ) / 2000 * u (σ i)) =
      ∑ i, (W (l i) (u (σ i)) * (2 * Real.pi - ((F.filter (i ∈ ·)).card : ℝ) * Astar)
          + ((pr l F i : ℝ) / 2000 * u (σ i) + (∑ f ∈ F.filter (i ∈ ·), ∑ a ∈ f.erase i,
        ∑ b ∈ (f.erase i).erase a, ((sg (l i) (l a) (l b) : ℤ) : ℝ) * D (σ a) (σ b)) / 2)) := by
    simp only [← add_assoc]
    rw [sum_add_distrib (g := fun i => (∑ f ∈ F.filter (i ∈ ·), _) / 2), ← sum_div, ht0]
    simp
  rw [this]; exact key

end KeplerHand.Ch6
