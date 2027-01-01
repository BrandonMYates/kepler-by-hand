module

public import KeplerHand.Cons.ShellEuler
public import KeplerHand.Cons.ShellPoint
public import KeplerHand.Cons.ShellQuad

/-! Section 24, "Six long edges": the gaps at a point in cyclic order, and the closed walks.
* `gap_facts`: every gap is between `A_*` and `C = 2π - 3A_* < π`, is `g` of the dot product of its ends,
  is `A_*` exactly at contacts and above `1.62` otherwise.
* `around`: the four contacts at a point are `x, nx x, nx² x, nx³ x`, with gaps of sum `2π`.
* `per_three`: a gap is `A_*` exactly on the walks of length three.
* `quad_of_four`, `per_four_lt`: walks of length four are quadrilaterals with angles below `2.17`. -/

@[expose] public section

open Finset Real
open scoped RealInnerProductSpace
namespace KeplerHand.Shell.W
variable {v : Fin 12 → V3} {T : SphereTri 12}
variable (hv : IsShell v) (hT : IsShellTri v T)

/-- the contacts at `b` -/
noncomputable def star (v : Fin 12 → V3) (T : SphereTri 12) (b : Fin 12) : Finset (CD v T) :=
  univ.filter fun x => x.1.1.1 = b
theorem mem_star {b : Fin 12} {x : CD v T} : x ∈ star v T b ↔ x.1.1.1 = b := by simp [star]

/-- the dot product of the two ends of a gap -/
noncomputable def zz (x : CD v T) : ℝ := ⟪v x.1.1.2, v (nx hv hT x).1.1.2⟫

theorem gap_two (x : CD v T) : zz hv hT x = 1 / 4 + 3 / 4 * cos (gap hv hT x) ∧
    ⟪v (nx hv hT x).1.1.2, cr (v x.1.1.1) (v x.1.1.2)⟫ = 3 / 4 * sin (gap hv hT x) := by
  have h2 := (nx hv hT x).2
  unfold Cn at h2; rw [nx_fst] at h2
  exact (gap_turn hv hT x).contact x.2 h2

theorem cd_ext {x y : CD v T} (h1 : x.1.1.1 = y.1.1.1) (h2 : x.1.1.2 = y.1.1.2) : x = y :=
  Subtype.ext (Subtype.ext (Prod.ext h1 h2))
theorem nx_star {b : Fin 12} {x : CD v T} (h : x ∈ star v T b) : nx hv hT x ∈ star v T b := by
  rw [mem_star] at *; rw [nx_fst, h]

variable (h6 : (longEdges v T).card = 6) (hF : ShellFour)
include hv hT h6 hF

theorem star_card (b : Fin 12) : (star v T b).card = 4 := card_at hv hT h6 hF b
theorem star_sum (b : Fin 12) : ∑ x ∈ star v T b, gap hv hT x = 2 * π :=
  gap_sum hv hT (has_contact hv hT h6 hF) b

/-- a proper part of the gaps at a point is below `2π` -/
theorem part_lt {b : Fin 12} {s : Finset (CD v T)} (hs : s ⊆ star v T b) (h : s.card < 4) :
    ∑ x ∈ s, gap hv hT x < 2 * π := by
  rw [← star_sum hv hT h6 hF b]
  obtain ⟨y, hy, hys⟩ := exists_mem_notMem_of_card_lt_card (h.trans_eq (star_card hv hT h6 hF b).symm)
  exact sum_lt_sum_of_subset hs hy hys (gap_pos hv hT y) fun z _ _ => (gap_pos hv hT z).le

theorem no_full {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < 2 * π) {x : CD v T}
    (h : Turn (v x.1.1.1) (v x.1.1.2) ψ (v x.1.1.2)) : False := by
  have e := (h.contact x.2 x.2).1
  rw [self_one hv] at e
  have c1 : cos ψ = 1 := by linarith
  rw [cos_eq_one_iff_of_lt_of_lt (by linarith) h1] at c1
  linarith

theorem nx_ne (x : CD v T) : nx hv hT x ≠ x := by
  intro e
  have h := gap_turn hv hT x
  rw [e] at h
  refine no_full hv hT h6 hF (gap_pos hv hT x) ?_ h
  have := part_lt hv hT h6 hF (b := x.1.1.1) (s := {x}) (by simp [mem_star]) (by simp)
  simpa using this

theorem gap_facts (x : CD v T) : Astar ≤ gap hv hT x ∧ gap hv hT x ≤ gapC ∧ gap hv hT x < π ∧
    gap hv hT x = g (zz hv hT x) ∧ (gap hv hT x = Astar ↔ zz hv hT x = 1 / 2) ∧
    (gap hv hT x ≠ Astar → 1.62 < gap hv hT x) ∧ (zz hv hT x = 1 / 2 ∨ zz hv hT x ≤ 0.207) := by
  have key : ∀ x : CD v T, (zz hv hT x = 1 / 2 ∨ zz hv hT x ≤ 0.207) ∧ cos (gap hv hT x) = (4 * zz hv hT x - 1) / 3 ∧
      gap hv hT x ≤ 2 * π ∧ Astar ≤ gap hv hT x := by
    intro x
    have hz : zz hv hT x = 1 / 2 ∨ zz hv hT x ≤ 0.207 := by
      refine hv.gap _ _ fun e => nx_ne hv hT h6 hF x ?_
      exact cd_ext (nx_fst hv hT x) e.symm
    have hc : cos (gap hv hT x) = (4 * zz hv hT x - 1) / 3 := by
      have := (gap_two hv hT x).1; linarith
    have hl : gap hv hT x ≤ 2 * π := by
      have := part_lt hv hT h6 hF (b := x.1.1.1) (s := {x}) (by simp [mem_star]) (by simp)
      rw [sum_singleton] at this; exact this.le
    exact ⟨hz, hc, hl, (contact_gap_ge hz (gap_pos hv hT x) hl hc).1⟩
  obtain ⟨hz, hc, hl, hA⟩ := key x
  have f := contact_gap_ge hz (gap_pos hv hT x) hl hc
  have hC : gap hv hT x ≤ gapC := by
    classical
    have s := star_sum hv hT h6 hF x.1.1.1
    rw [← add_sum_erase _ _ (mem_star.2 rfl)] at s
    have := card_nsmul_le_sum ((star v T x.1.1.1).erase x) (gap hv hT) Astar fun y _ => (key y).2.2.2
    rw [card_erase_of_mem (mem_star.2 rfl), star_card hv hT h6 hF, nsmul_eq_mul] at this
    norm_num at this
    unfold gapC; linarith
  have hp : gap hv hT x < π := hC.trans_lt gap_numbers.1
  have hg := f.2.2 hp.le
  have i : gap hv hT x = Astar ↔ zz hv hT x = 1 / 2 := by
    constructor
    · intro e; by_contra hne
      have h1 := f.2.1 hne
      have := Astar_bounds.2; rw [e] at h1; norm_num at *; linarith
    · intro e; rw [hg, e, g_half]
  exact ⟨hA, hC, hp, hg, i, fun h => f.2.1 fun e => h (i.2 e), hz⟩

/-- two steps -/
theorem turn_two (x : CD v T) : Turn (v x.1.1.1) (v x.1.1.2) (gap hv hT x + gap hv hT (nx hv hT x))
    (v (nx hv hT (nx hv hT x)).1.1.2) := by
  have h2 := gap_turn hv hT (nx hv hT x)
  have r := dart_rh hv hT (nx hv hT x).1
  rw [nx_fst] at h2 r
  exact (gap_turn hv hT x).add (self_one hv _) (self_one hv _) r h2

/-- the four contacts at a point in cyclic order -/
theorem around (x : CD v T) : star v T x.1.1.1 = {x, nx hv hT x, nx hv hT (nx hv hT x),
      nx hv hT (nx hv hT (nx hv hT x))} ∧
    x ≠ nx hv hT x ∧ x ≠ nx hv hT (nx hv hT x) ∧ x ≠ nx hv hT (nx hv hT (nx hv hT x)) ∧
    nx hv hT (nx hv hT (nx hv hT (nx hv hT x))) = x := by
  classical
  have m0 : x ∈ star v T x.1.1.1 := mem_star.2 rfl
  have m1 := nx_star hv hT m0
  have m2 := nx_star hv hT m1
  have m3 := nx_star hv hT m2
  have m4 := nx_star hv hT m3
  have n1 : ∀ y, y ≠ nx hv hT y := fun y => (nx_ne hv hT h6 hF y).symm
  have n2 : ∀ y, y ≠ nx hv hT (nx hv hT y) := by
    intro y e
    have h := turn_two hv hT h6 hF y
    rw [← e] at h
    refine no_full hv hT h6 hF (add_pos (gap_pos hv hT _) (gap_pos hv hT _)) ?_ h
    have q0 : y ∈ star v T y.1.1.1 := mem_star.2 rfl
    have := part_lt hv hT h6 hF (b := y.1.1.1) (s := {y, nx hv hT y})
      (by simp [insert_subset_iff, q0, nx_star hv hT q0]) (card_le_two.trans_lt (by norm_num))
    rwa [sum_pair (n1 y)] at this
  have n3 : ∀ y, y ≠ nx hv hT (nx hv hT (nx hv hT y)) := by
    intro y e
    have h3 := gap_turn hv hT (nx hv hT (nx hv hT y))
    have r := dart_rh hv hT (nx hv hT (nx hv hT y)).1
    rw [nx_fst, nx_fst] at h3 r
    have h := (turn_two hv hT h6 hF y).add (self_one hv _) (self_one hv _) r h3
    rw [← e] at h
    refine no_full hv hT h6 hF (add_pos (add_pos (gap_pos hv hT _) (gap_pos hv hT _)) (gap_pos hv hT _)) ?_ h
    have q0 : y ∈ star v T y.1.1.1 := mem_star.2 rfl
    have q1 := nx_star hv hT q0
    have := part_lt hv hT h6 hF (b := y.1.1.1) (s := {y, nx hv hT y, nx hv hT (nx hv hT y)})
      (by simp [insert_subset_iff, q0, q1, nx_star hv hT q1]) (card_le_three.trans_lt (by norm_num))
    rwa [sum_insert (by simp [n1 y, n2 y]), sum_pair (n1 _), ← add_assoc] at this
  have e : star v T x.1.1.1 = {x, nx hv hT x, nx hv hT (nx hv hT x), nx hv hT (nx hv hT (nx hv hT x))} := by
    symm
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff, m0, m1, m2, m3]) ?_
    rw [star_card hv hT h6 hF, card_insert_of_notMem (by simp [n1 x, n2 x, n3 x]),
      card_insert_of_notMem (by simp [n1 (nx hv hT x), n2 (nx hv hT x)]),
      card_pair (n1 _)]
  refine ⟨e, n1 x, n2 x, n3 x, ?_⟩
  rw [e] at m4
  simp only [mem_insert, mem_singleton] at m4
  rcases m4 with h | h | h | h
  · exact h
  · exact absurd ((nx hv hT).injective h).symm (n3 x)
  · exact absurd ((nx hv hT).injective h).symm (n2 _)
  · exact absurd ((nx hv hT).injective h).symm (n1 _)

/-- the gaps at a point in cyclic order add to `2π` -/
theorem around_sum (x : CD v T) : gap hv hT x + gap hv hT (nx hv hT x) + gap hv hT (nx hv hT (nx hv hT x)) +
    gap hv hT (nx hv hT (nx hv hT (nx hv hT x))) = 2 * π := by
  classical
  obtain ⟨e, n1, n2, n3, -⟩ := around hv hT h6 hF x
  obtain ⟨-, k1, k2, -, -⟩ := around hv hT h6 hF (nx hv hT x)
  obtain ⟨-, l1, -, -, -⟩ := around hv hT h6 hF (nx hv hT (nx hv hT x))
  rw [← star_sum hv hT h6 hF x.1.1.1, e, sum_insert (by simp [n1, n2, n3]), sum_insert (by simp [k1, k2]),
    sum_pair l1]
  ring

/-! ### Walks -/
omit hv hT h6 hF in
theorem cd_ne (x : CD v T) : x.1.1.1 ≠ x.1.1.2 := x.1.2.1

omit h6 hF in
/-- In a contact triangle the next contact is the third corner. -/
theorem nx_of_ori {x : CD v T} {c : Fin 12} (h : Ori v T x.1.1.1 x.1.1.2 c)
    (hc : ⟪v x.1.1.1, v c⟫ = 1 / 2) : (nx hv hT x).1.1.2 = c := by
  have e := ori_unique hv hT (rot_ori hv hT x.1) h
  have r : ret (rot hv hT) (Cn v) x = 1 := by
    have p := ret_pos (σ := rot hv hT) x
    by_contra hne
    refine ret_min (σ := rot hv hT) (x := x) (j := 1) one_pos (by omega) ?_
    rw [pow_one]; unfold Cn; rw [e, rot_fst]; exact hc
  unfold nx; rw [nxt_val, r, pow_one, e]

/-- the ends of a gap `A_*` form a triangle with the point -/
theorem ori_of_gap {x : CD v T} (h : gap hv hT x = Astar) :
    Ori v T x.1.1.1 x.1.1.2 (nx hv hT x).1.1.2 := by
  have f := gap_facts hv hT h6 hF x
  have z := f.2.2.2.2.1.1 h
  have c := (nx hv hT x).2
  unfold Cn at c; rw [nx_fst] at c
  have n := cd_ne (nx hv hT x); rw [nx_fst] at n
  refine ⟨hT.contact_face _ _ _ (cd_ne x) ?_ n x.2 z c, ?_⟩
  · intro e; unfold zz at z; rw [← e, self_one hv] at z; norm_num at z
  · rw [(gap_two hv hT x).2]
    exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (gap_pos hv hT x) f.2.2.1)

theorem go_three {x : CD v T} (h : gap hv hT x = Astar) :
    step hv hT (step hv hT (step hv hT x)) = x := by
  have o := ori_of_gap hv hT h6 hF h
  have z := (gap_facts hv hT h6 hF x).2.2.2.2.1.1 h
  have e1 : (step hv hT (step hv hT x)).1.1.1 = x.1.1.2 := by
    rw [step_fst]
    refine nx_of_ori hv hT ?_ ?_
    · rw [step_fst, step_snd]; exact o.rot
    · rw [step_fst, real_inner_comm]; exact z
  refine cd_ext ?_ ?_
  · rw [step_fst]
    refine nx_of_ori hv hT ?_ ?_
    · rw [e1, step_snd, step_fst]; exact o.rot.rot
    · rw [e1, real_inner_comm]; exact x.2
  · rw [step_snd, e1]

theorem per_ge (x : CD v T) : 3 ≤ per (step hv hT) x := by
  have p : 0 < per (step hv hT) x := per_pos x
  have i := Function.isPeriodicPt_minimalPeriod (step hv hT) x
  change Function.IsPeriodicPt (step hv hT) (per (step hv hT) x) x at i
  by_contra hlt
  obtain h | h : per (step hv hT) x = 1 ∨ per (step hv hT) x = 2 := by omega
  · rw [h] at i
    have e : step hv hT x = x := i
    refine cd_ne (step hv hT x) ?_
    rw [step_snd, e]
  · rw [h] at i
    have e : step hv hT (step hv hT x) = x := i
    refine nx_ne hv hT h6 hF x (cd_ext (nx_fst hv hT x) ?_)
    rw [← step_fst, ← step_snd hv hT (step hv hT x), e]

/-- "A gap `A_*` lies on a walk of length three, and a walk of length three turns only through gaps
`A_*`." -/
theorem per_three (x : CD v T) : per (step hv hT) x = 3 ↔ gap hv hT x = Astar := by
  constructor
  · intro h
    have i := Function.isPeriodicPt_minimalPeriod (step hv hT) x
    change Function.IsPeriodicPt (step hv hT) (per (step hv hT) x) x at i
    rw [h] at i
    have e : step hv hT (step hv hT (step hv hT x)) = x := i
    rw [(gap_facts hv hT h6 hF x).2.2.2.2.1]
    have c := (step hv hT (step hv hT x)).2
    unfold Cn at c
    rw [step_snd hv hT (step hv hT x), ← step_snd hv hT (step hv hT (step hv hT x)), e] at c
    exact c
  · intro h
    have : Function.IsPeriodicPt (step hv hT) 3 x := go_three hv hT h6 hF h
    have d := Nat.le_of_dvd (by norm_num) this.minimalPeriod_dvd
    have := per_ge hv hT h6 hF x
    unfold per at *; omega

theorem gap_step_three {x : CD v T} : gap hv hT (step hv hT x) = Astar ↔ gap hv hT x = Astar := by
  rw [← per_three hv hT h6 hF, ← per_three hv hT h6 hF]
  have : per (step hv hT) (step hv hT x) = per (step hv hT) x :=
    per_eq (orb_eq.2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))
  rw [this]

/-- A walk of length four is a quadrilateral `a b c d`, and its diagonals are not contacts. -/
theorem quad_of_four {x : CD v T} (h : per (step hv hT) x = 4) : ∃ d : Fin 12,
    IsQuad (v x.1.1.2) (v x.1.1.1) (v (nx hv hT x).1.1.2) (v d) ∧
      zz hv hT (step hv hT x) = ⟪v x.1.1.1, v d⟫ ∧
      zz hv hT x ≤ 0.207 ∧ zz hv hT (step hv hT x) ≤ 0.207 := by
  have i := Function.isPeriodicPt_minimalPeriod (step hv hT) x
  change Function.IsPeriodicPt (step hv hT) (per (step hv hT) x) x at i
  rw [h] at i
  have e : step hv hT (step hv hT (step hv hT (step hv hT x))) = x := i
  have hA : gap hv hT x ≠ Astar := fun hA => by
    have := (per_three hv hT h6 hF x).2 hA; omega
  have f := gap_facts hv hT h6 hF x
  have f' := gap_facts hv hT h6 hF (step hv hT x)
  have hz := f.2.2.2.2.2.2.resolve_left fun z => hA (f.2.2.2.2.1.2 z)
  have hz' := f'.2.2.2.2.2.2.resolve_left fun z =>
    hA ((gap_step_three hv hT h6 hF).1 (f'.2.2.2.2.1.2 z))
  have ez : zz hv hT (step hv hT x) = ⟪v x.1.1.1, v (step hv hT (step hv hT x)).1.1.1⟫ := by
    unfold zz; rw [step_snd, step_fst hv hT (step hv hT x)]
  have c1 := (step hv hT x).2
  have c2 := (step hv hT (step hv hT x)).2
  have c3 := (step hv hT (step hv hT (step hv hT x))).2
  unfold Cn at c1 c2 c3
  rw [step_snd, step_fst] at c1
  rw [step_snd, step_fst hv hT x] at c2
  rw [step_snd hv hT (step hv hT (step hv hT x)),
    ← step_snd hv hT (step hv hT (step hv hT (step hv hT x))), e] at c3
  refine ⟨(step hv hT (step hv hT x)).1.1.1, ⟨hv.unit _, hv.unit _, hv.unit _, hv.unit _, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, ez, hz, hz'⟩
  · intro e'; unfold zz at hz; rw [← e', self_one hv] at hz; norm_num at hz
  · intro e'; rw [ez, ← e', self_one hv] at hz'; norm_num at hz'
  · rw [real_inner_comm]; exact x.2
  · exact c1
  · rw [real_inner_comm]; exact c2
  · first | exact c3 | (rw [real_inner_comm]; exact c3)
end KeplerHand.Shell.W
