module

public import KeplerHand.Cons.ShellQuad
public import KeplerHand.Numerics

/-! Theorem 24.1, the paragraph "Contacts at a point".

`g_contact`, `g_far`: the angle of two contact arcs is `A_*` or greater than `1.62`. `gap_cases`: a
gap is this angle or `2π` minus it. `not_six`, `not_five`: six and five gaps are too many.
`four_gaps`: with four contacts every gap is at most `2π - 3A_* < π`, is the angle of its two arcs,
equals `A_*` exactly at a triangle of three mutual contacts, and one, two or three gaps equal `A_*`.

The gaps enter through what `GapsExist` gives: positive, of sum `2π`, with the cosine of the angle. -/

@[expose] public section

open Real Finset
open scoped RealInnerProductSpace
namespace KeplerHand.Shell

/-! ### Constants -/

theorem Astar_bounds : 1.2309 < Astar ∧ Astar < 1.2310 := by
  have a := Astar_gt
  have b := Astar_lt
  constructor <;> norm_num at * <;> linarith

/-- `2π - 3A_* < π`, `6A_* > 2π`, `5A_* < 2π < 4A_* + 1.62`, `4(1.62) > 2π > 4A_*` -/
theorem gap_numbers : 2 * π - 3 * Astar < π ∧ 2 * π < 6 * Astar ∧ 5 * Astar < 2 * π ∧
    2 * π < 4 * Astar + 1.62 ∧ 2 * π < 4 * 1.62 ∧ 4 * Astar < 2 * π := by
  obtain ⟨a, b⟩ := Astar_bounds
  have p := pi_gt_d4
  have q := pi_lt_d4
  norm_num at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### The angle of two contact arcs -/

theorem g_le_pi (z : ℝ) : 0 ≤ g z ∧ g z ≤ π := by
  rw [g_eq]; exact ⟨arccos_nonneg _, arccos_le_pi _⟩
theorem g_anti {y z : ℝ} (h : y ≤ z) : g z ≤ g y := by
  rw [g_eq, g_eq]; exact arccos_le_arccos (by linarith)
/-- `g(m) > 1.62` -/
theorem g_m : 1.62 < g 0.207 := by
  rw [g_eq]
  have p := pi_gt_d2
  have : 1.62 < arccos (cos 1.6201) := by
    rw [arccos_cos (by norm_num) (by norm_num at *; linarith)]; norm_num
  refine this.trans_le (arccos_le_arccos ?_)
  -- `cos 1.6201 = - sin (1.6201 - π/2)`
  have e : cos 1.6201 = -sin (1.6201 - π / 2) := by rw [sin_sub_pi_div_two, neg_neg]
  have q := pi_lt_d4
  have b := pi_gt_d4
  have s := sin_le (x := 1.6201 - π / 2) (by norm_num at *; linarith)
  rw [e]
  norm_num at *
  linarith
theorem g_far {z : ℝ} (h : z ≤ 0.207) : 1.62 < g z := g_m.trans_le (g_anti h)

/-- the angle at `x` between two contact arcs -/
theorem ang_contacts {x a b : V3} (ha : ⟪x, a⟫ = 1 / 2) (hb : ⟪x, b⟫ = 1 / 2) :
    angX ⟪x, a⟫ ⟪x, b⟫ ⟪a, b⟫ = g ⟪a, b⟫ := by rw [ha, hb]; rfl

/-- "The gap between them is this angle or `2π` minus it." -/
theorem gap_cases {z t : ℝ} (t0 : 0 < t) (t1 : t ≤ 2 * π)
    (c : cos t = (4 * z - 1) / 3) : t = g z ∨ t = 2 * π - g z := by
  rcases le_total t π with h | h
  · left; rw [g_eq, ← c, arccos_cos t0.le h]
  · right
    have : g z = 2 * π - t := by
      rw [g_eq, ← c, ← cos_two_pi_sub, arccos_cos (by linarith) (by linarith)]
    linarith

/-- the cosine of `GapsExist` at two contacts -/
theorem gap_cos {x a b : V3} (ha : ⟪x, a⟫ = 1 / 2) (hb : ⟪x, b⟫ = 1 / 2) :
    (⟪a, b⟫ - ⟪x, a⟫ * ⟪x, b⟫) / √((1 - ⟪x, a⟫ ^ 2) * (1 - ⟪x, b⟫ ^ 2)) = (4 * ⟪a, b⟫ - 1) / 3 := by
  rw [ha, hb, show (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2) ^ 2) = (3 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  ring

/-- one gap between contacts `a ≠ b` of `x`: at least `A_*`, and above `1.62` if `a`, `b` are not in
contact -/
theorem contact_gap_ge {z t : ℝ} (hz : z = 1 / 2 ∨ z ≤ 0.207) (t0 : 0 < t)
    (t1 : t ≤ 2 * π) (c : cos t = (4 * z - 1) / 3) :
    Astar ≤ t ∧ (z ≠ 1 / 2 → 1.62 < t) ∧ (t ≤ π → t = g z) := by
  have z1 : z ≤ 1 / 2 := by rcases hz with h | h <;> norm_num at * <;> linarith
  have gA : Astar ≤ g z := by rw [← g_half]; exact g_anti z1
  have gp := (g_le_pi z).2
  have ap : Astar ≤ π := arccos_le_pi _
  have p := pi_gt_three
  have far (h : z ≠ 1 / 2) := g_far (hz.resolve_left h)
  rcases gap_cases t0 t1 c with e | e
  · exact ⟨e ▸ gA, fun h => e ▸ far h, fun _ => e⟩
  · refine ⟨by linarith, fun _ => by norm_num at *; linarith, fun h => ?_⟩
    have : g z = π := by linarith
    linarith

/-! ### Six, five and four gaps -/

/-- "Six gaps are too many, since `6A_* > 2π`." -/
theorem not_six {ι : Type*} [Fintype ι] (t : ι → ℝ) (h : ∀ i, Astar ≤ t i) (hc : 6 ≤ Fintype.card ι)
    (s : ∑ i, t i = 2 * π) : False := by
  have a := card_nsmul_le_sum univ t Astar (fun i _ => h i)
  rw [s, nsmul_eq_mul, card_univ] at a
  have n := gap_numbers.2.1
  have : (6:ℝ) ≤ Fintype.card ι := by exact_mod_cast hc
  nlinarith [Astar_bounds.1]

/-- "Five are also excluded, since `5A_* < 2π < 4A_* + 1.62`." -/
theorem not_five (t : Fin 5 → ℝ) (h : ∀ i, t i = Astar ∨ 1.62 < t i) (s : ∑ i, t i = 2 * π) :
    False := by
  obtain ⟨-, -, a, b, -, -⟩ := gap_numbers
  have A := Astar_bounds.2
  have ge (i) : Astar ≤ t i := by rcases h i with e | e <;> norm_num at * <;> linarith
  by_cases k : ∀ i, t i = Astar
  · simp only [k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    norm_num at s; linarith
  · push Not at k
    obtain ⟨i, hi⟩ := k
    have hi := (h i).resolve_left hi
    have := card_nsmul_le_sum (univ.erase i) t Astar (fun j _ => ge j)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have e := add_sum_erase univ t (mem_univ i)
    norm_num at *
    linarith

/-- The four gaps at a point `x` with four contacts. `w` lists the contacts, `w (σ 0), w (σ 1), …` is
their cyclic order and `t i` is the gap from `w (σ i)` to `w (σ (i+1))`. -/
theorem four_gaps {v : Fin 12 → V3} (hv : IsShell v) {x : Fin 12} {w : Fin 4 → Fin 12}
    (inj : Function.Injective w) (hw : ∀ i, ⟪v x, v (w i)⟫ = 1 / 2) {σ : Equiv.Perm (Fin 4)}
    {t : Fin 4 → ℝ} (pos : ∀ i, 0 < t i) (sum : ∑ i, t i = 2 * π)
    (cs : ∀ i, cos (t i) =
      (⟪v (w (σ i)), v (w (σ (i + 1)))⟫ - ⟪v x, v (w (σ i))⟫ * ⟪v x, v (w (σ (i + 1)))⟫) /
        √((1 - ⟪v x, v (w (σ i))⟫ ^ 2) * (1 - ⟪v x, v (w (σ (i + 1)))⟫ ^ 2))) :
    (∀ i, Astar ≤ t i ∧ t i ≤ 2 * π - 3 * Astar ∧ t i < π ∧
      t i = g ⟪v (w (σ i)), v (w (σ (i + 1)))⟫ ∧
      (t i = Astar ↔ Contact v (w (σ i)) (w (σ (i + 1)))) ∧
      (¬Contact v (w (σ i)) (w (σ (i + 1))) → 1.62 < t i)) ∧
    1 ≤ (univ.filter fun i => t i = Astar).card ∧ (univ.filter fun i => t i = Astar).card ≤ 3 := by
  obtain ⟨n1, -, -, -, n5, n6⟩ := gap_numbers
  have A := Astar_bounds.2
  have ne (i : Fin 4) : w (σ i) ≠ w (σ (i + 1)) := fun e => by
    have := σ.injective (inj e)
    revert this; fin_cases i <;> decide
  have le (i : Fin 4) : t i ≤ 2 * π := by
    rw [← sum]; exact single_le_sum (fun j _ => (pos j).le) (mem_univ i)
  have G (i : Fin 4) := contact_gap_ge (hv.gap _ _ (ne i)) (pos i) (le i) (by rw [cs i, gap_cos (hw _) (hw _)])
  -- each gap is at most `2π - 3A_*`
  have up (i : Fin 4) : t i ≤ 2 * π - 3 * Astar := by
    have := card_nsmul_le_sum (univ.erase i) t Astar (fun j _ => (G j).1)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have e := add_sum_erase univ t (mem_univ i)
    norm_num at *
    linarith
  have eq (i : Fin 4) := (G i).2.2 ((up i).trans n1.le)
  have iff (i : Fin 4) : t i = Astar ↔ Contact v (w (σ i)) (w (σ (i + 1))) := by
    constructor
    · intro e
      refine ⟨ne i, ?_⟩
      by_contra k
      have := (G i).2.1 k
      norm_num at *; linarith
    · rintro ⟨-, e⟩; rw [eq i, e, g_half]
  have far (i : Fin 4) (h : ¬Contact v (w (σ i)) (w (σ (i + 1)))) : 1.62 < t i :=
    (G i).2.1 fun e => h ⟨ne i, e⟩
  refine ⟨fun i => ⟨(G i).1, up i, (up i).trans_lt n1, eq i, iff i, far i⟩, ?_, ?_⟩
  · -- not all gaps exceed `1.62`
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, filter_eq_empty_iff]
    intro k
    have q (i : Fin 4) : 1.62 < t i := far i fun c => k (mem_univ i) ((iff i).2 c)
    have a := q 0; have b := q 1; have c := q 2; have d := q 3
    rw [Fin.sum_univ_four] at sum
    norm_num at *; linarith
  · -- not all gaps equal `A_*`
    by_contra k
    push Not at k
    have : (univ.filter fun i => t i = Astar) = univ := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      rw [card_univ, Fintype.card_fin]; omega
    have q (i : Fin 4) : t i = Astar := by
      have m : i ∈ univ.filter fun i => t i = Astar := by rw [this]; exact mem_univ i
      exact (mem_filter.1 m).2
    rw [Fin.sum_univ_four, q 0, q 1, q 2, q 3] at sum
    linarith

/-- The same for the set of contacts: they can be listed as `q 0, q 1, q 2, q 3` in cyclic order. -/
theorem four_gaps_exist (hG : GapsExist) {v : Fin 12 → V3} (hv : IsShell v) {x : Fin 12}
    (h4 : (univ.filter fun j => j ≠ x ∧ ⟪v x, v j⟫ = 1 / 2).card = 4) :
    ∃ (q : Fin 4 → Fin 12) (t : Fin 4 → ℝ), Function.Injective q ∧
      (∀ j, Contact v x j ↔ ∃ i, q i = j) ∧ ∑ i, t i = 2 * π ∧
      (∀ i, Astar ≤ t i ∧ t i ≤ 2 * π - 3 * Astar ∧ t i < π ∧ t i = g ⟪v (q i), v (q (i + 1))⟫ ∧
        (t i = Astar ↔ Contact v (q i) (q (i + 1))) ∧
        (¬Contact v (q i) (q (i + 1)) → 1.62 < t i)) ∧
      1 ≤ (univ.filter fun i => t i = Astar).card ∧ (univ.filter fun i => t i = Astar).card ≤ 3 := by
  set S := univ.filter fun j => j ≠ x ∧ ⟪v x, v j⟫ = 1 / 2 with hS
  let e := (S.equivFinOfCardEq h4).symm
  have hw (i : Fin 4) : ⟪v x, v (e i)⟫ = 1 / 2 := ((mem_filter.1 (e i).2).2).2
  have inj : Function.Injective fun i => ((e i : S) : Fin 12) :=
    Subtype.val_injective.comp e.injective
  obtain ⟨σ, t, pos, sum, cs⟩ := hG 2 (v x) (fun i => v (e i)) (hv.unit _) (fun i => hv.unit _)
    (fun i => by rw [hw]; norm_num) (fun i j hij => by
      rw [ang_contacts (hw i) (hw j)]
      have hd := hv.gap _ _ (inj.ne hij)
      have : Astar ≤ g ⟪v (e i), v (e j)⟫ := by
        rw [← g_half]; refine g_anti ?_
        rcases hd with h | h <;> norm_num at * <;> linarith
      have b := Astar_bounds.1
      intro z
      have : Astar ≤ 0 := this.trans_eq z
      norm_num at b; linarith)
  obtain ⟨a, b, c⟩ := four_gaps hv inj hw pos sum cs
  refine ⟨fun i => e (σ i), t, inj.comp σ.injective, fun j => ⟨fun h => ?_, ?_⟩, sum, a, b, c⟩
  · have m : j ∈ S := by rw [hS, mem_filter]; exact ⟨mem_univ _, h.1.symm, h.2⟩
    exact ⟨σ.symm (e.symm ⟨j, m⟩), by simp⟩
  · rintro ⟨i, rfl⟩
    have m := (mem_filter.1 (e (σ i)).2).2
    exact ⟨m.1.symm, m.2⟩

end KeplerHand.Shell
