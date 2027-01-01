module

public import KeplerHand.Cons.ShellWalks
public import KeplerHand.Cons.ShellAreaF
public import KeplerHand.Contracts.Cons

/-! Section 24, the end of the proof of Theorem 24.1, for `k = 6`.
* `walk_data`, `shellwalks`: (eq:shellwalks), with `t = f₃`, `r`, `x_i` as printed.
* `count_all`, `count`: `r = 0`, eight walks of length three, six of length four, no marked corner,
  `x₁ = x₃ = 0`, and two gaps `A_*` at every point ("Six long edges").
* `quad_total`, `quad_four`: the angles of the six quadrilaterals add to `24B`, those of one to at most
  `4B - .06x²`.
* `squares`: "The quadrilaterals are squares".
* `gapsAt`: the four contacts at a point in cyclic order.
* `fourth`: two contacts of a point at a right angle belong to a square. -/

@[expose] public section

open Finset Real
open scoped RealInnerProductSpace
namespace KeplerHand.Shell.W
variable {v : Fin 12 → V3} {T : SphereTri 12}
variable (hv : IsShell v) (hT : IsShellTri v T)
variable (h6 : (longEdges v T).card = 6) (hF : ShellFour)

open Classical in
/-- Four gaps at a point: one, two or three of them are `A_*`; if there are three, the fourth is `C`,
and otherwise no gap is `C`. -/
theorem four_count {t₀ t₁ t₂ t₃ : ℝ} (h0 : t₀ = Astar ∨ 1.62 < t₀) (h1 : t₁ = Astar ∨ 1.62 < t₁)
    (h2 : t₂ = Astar ∨ 1.62 < t₂) (h3 : t₃ = Astar ∨ 1.62 < t₃) (s : t₀ + t₁ + t₂ + t₃ = 2 * π) :
    let n := (if t₀ = Astar then 1 else 0) + (if t₁ = Astar then 1 else 0) +
      (if t₂ = Astar then 1 else 0) + (if t₃ = Astar then 1 else 0)
    let c := (if t₀ = gapC then 1 else 0) + (if t₁ = gapC then 1 else 0) +
      (if t₂ = gapC then 1 else 0) + (if t₃ = gapC then 1 else 0)
    1 ≤ n ∧ n ≤ 3 ∧ c = if n = 3 then 1 else 0 := by
  obtain ⟨-, -, -, -, a, b⟩ := gap_numbers
  obtain ⟨p, q⟩ := Astar_bounds
  have hC : gapC = 2 * π - 3 * Astar := rfl
  have hne : Astar ≠ gapC := by rw [hC]; intro e; linarith
  norm_num at h0 h1 h2 h3 a p q
  have big : ∀ {t}, 81 / 50 < t → t ≠ Astar := fun h e => by rw [e] at h; linarith
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;>
    simp only [h0, h1, h2, h3, hne, if_true, if_false, big] <;>
    first
    | (exfalso; linarith)
    | (refine ⟨by norm_num, by norm_num, ?_⟩
       have e0 := hC
       (repeat' split_ifs) <;> first | rfl | omega | (exfalso; linarith) |
         (rename_i h; exact (h (by linarith)).elim))

variable (v T) in
open Classical in
/-- the number of triangles at a point -/
noncomputable def nA (b : Fin 12) : ℕ := ((star v T b).filter fun x => gap hv hT x = Astar).card
open Classical in
/-- the number of marked corners at a point -/
noncomputable def nC (b : Fin 12) : ℕ := ((star v T b).filter fun x => gap hv hT x = gapC).card

include hv hT h6 hF
theorem gap_or (x : CD v T) : gap hv hT x = Astar ∨ 1.62 < gap hv hT x := by
  by_cases h : gap hv hT x = Astar
  · exact .inl h
  · exact .inr ((gap_facts hv hT h6 hF x).2.2.2.2.2.1 h)

theorem exists_star (b : Fin 12) : ∃ x : CD v T, x.1.1.1 = b := by
  obtain ⟨x, hx⟩ := card_pos.1 (by rw [star_card hv hT h6 hF b]; norm_num : 0 < (star v T b).card)
  exact ⟨x, mem_star.1 hx⟩

open Classical in
theorem count_star (x : CD v T) (P : CD v T → Prop) : ((star v T x.1.1.1).filter P).card =
    (if P x then 1 else 0) + (if P (nx hv hT x) then 1 else 0) +
      (if P (nx hv hT (nx hv hT x)) then 1 else 0) +
      (if P (nx hv hT (nx hv hT (nx hv hT x))) then 1 else 0) := by
  obtain ⟨e, n1, n2, n3, -⟩ := around hv hT h6 hF x
  obtain ⟨-, k1, k2, -, -⟩ := around hv hT h6 hF (nx hv hT x)
  obtain ⟨-, l1, -, -, -⟩ := around hv hT h6 hF (nx hv hT (nx hv hT x))
  rw [card_filter, e, sum_insert (by simp [n1, n2, n3]), sum_insert (by simp [k1, k2]), sum_pair l1]
  ring

theorem at_point (b : Fin 12) : 1 ≤ nA v T hv hT b ∧ nA v T hv hT b ≤ 3 ∧
    nC hv hT b = if nA v T hv hT b = 3 then 1 else 0 := by
  classical
  obtain ⟨x, rfl⟩ := exists_star hv hT h6 hF b
  have g := fun x => gap_or hv hT h6 hF x
  have := four_count (g x) (g _) (g _) (g _) (around_sum hv hT h6 hF x)
  unfold nA nC
  rw [count_star hv hT h6 hF x, count_star hv hT h6 hF x]
  convert this

/-! ### Six long edges -/
omit h6 hF in
/-- the walk through a contact -/
noncomputable def ow (x : CD v T) : Orb (step hv hT) := orb x
omit h6 hF in
theorem ow_surj (w : Orb (step hv hT)) : ∃ x, ow hv hT x = w := orb_surj w
omit h6 hF in
open Classical in
/-- the length of a walk -/
theorem len_orb (x : CD v T) : (univ.filter fun y => ow hv hT y = ow hv hT x).card =
    per (step hv hT) x := orb_card x

/-- A gap `C` is a marked corner. -/
theorem marked (x : CD v T) (h : gap hv hT x = gapC) :
    MarkedCorner (v x.1.1.2) (v x.1.1.1) (v (nx hv hT x).1.1.2) := by
  have g := gap_two hv hT x
  have c := (nx hv hT x).2
  unfold Cn at c; rw [nx_fst] at c
  rw [h] at g
  refine marked_of_gap (self_one hv _) (self_one hv _) (self_one hv _) ?_ c g.1 ?_
  · rw [real_inner_comm]; exact x.2
  · rw [g.2, sin_gapC]; positivity

open Classical in
theorem marks_long (x : CD v T) (h : 5 ≤ per (step hv hT) x) :
    (univ.filter fun y => ow hv hT y = ow hv hT x ∧ gap hv hT y = gapC).card <
      3 * (per (step hv hT) x - 4) := by
  unfold ow
  rw [orb_filter]
  let p : ZMod (per (step hv hT) x) → V3 := fun i => v (wk (step hv hT) x i).1.1.1
  have back : ∀ i, (wk (step hv hT) x (i + 1)).1.1.2 = (wk (step hv hT) x i).1.1.1 := fun i => by
    rw [wk_succ, step_snd]
  have W : Walk (per (step hv hT) x) p := by
    refine ⟨fun i => self_one hv _, fun i => ?_⟩
    have c := (wk (step hv hT) x (i + 1)).2
    unfold Cn at c; rw [back] at c
    rw [real_inner_comm]; exact c
  refine lt_of_le_of_lt (card_le_card fun i hi => ?_) (marks_lt h W)
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  have m := marked hv hT h6 hF _ hi
  have b := back (i - 1)
  rw [sub_add_cancel] at b
  unfold Mk
  have f : (wk (step hv hT) x (i + 1)).1.1.1 = (nx hv hT (wk (step hv hT) x i)).1.1.2 := by
    rw [wk_succ, step_fst]
  change MarkedCorner (v _) (v _) (v _)
  rw [f, ← b]; exact m

omit h6 hF in
open Classical in
/-- the length of a walk -/
noncomputable def wlen (w : Orb (step hv hT)) : ℕ := (univ.filter fun y => ow hv hT y = w).card
omit h6 hF in
open Classical in
/-- the number of marked corners on a walk -/
noncomputable def wmk (w : Orb (step hv hT)) : ℕ :=
  (univ.filter fun y => ow hv hT y = w ∧ gap hv hT y = gapC).card
omit h6 hF in
open Classical in
/-- `x_i`: the number of points with `i` triangles -/
noncomputable def xn (i : ℕ) : ℕ := (univ.filter fun b => nA v T hv hT b = i).card
omit h6 hF in
/-- `f_k`: the number of walks of length `k` -/
noncomputable def fk (k : ℕ) : ℕ := (univ.filter fun w => wlen hv hT w = k).card
omit h6 hF in
/-- `r = ∑_{k ≥ 5} (k - 4) f_k`, summed over the walks -/
noncomputable def rr : ℕ := ∑ w, (wlen hv hT w - 4)

/-- The counts of the walks: lengths at least three and of sum `48`; `x₃` is the number of marked
corners; `x₃ - x₁ = 3t - 24`; no marked corner on a walk of length three or four. -/
theorem walk_data : (∀ x, wlen hv hT (ow hv hT x) = per (step hv hT) x) ∧ (∀ w, 3 ≤ wlen hv hT w) ∧
    ∑ w, wlen hv hT w = 48 ∧ xn hv hT 3 = ∑ w, wmk hv hT w ∧
    ((xn hv hT 3 : ℕ) : ℤ) - xn hv hT 1 = 3 * fk hv hT 3 - 24 ∧
    (∀ w, wlen hv hT w ≤ 4 → wmk hv hT w = 0) ∧
    (∀ w, 5 ≤ wlen hv hT w → wmk hv hT w < 3 * (wlen hv hT w - 4)) := by
  classical
  have hl : ∀ x, wlen hv hT (ow hv hT x) = per (step hv hT) x := fun x => len_orb hv hT x
  have h3 : ∀ w, 3 ≤ wlen hv hT w := fun w => by
    obtain ⟨x, rfl⟩ := ow_surj hv hT w; rw [hl]; exact per_ge hv hT h6 hF x
  have h48 : ∑ w, wlen hv hT w = 48 := by
    rw [← card_contacts h6, ← card_univ, card_eq_sum_card_fiberwise (f := ow hv hT)
      (t := univ) (fun _ _ => mem_univ _)]
    rfl
  have fib : ∀ P : CD v T → Prop, ∑ b, ((star v T b).filter P).card = (univ.filter P).card := by
    intro P
    rw [card_eq_sum_card_fiberwise (s := univ.filter P) (f := fun x : CD v T => x.1.1.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun b _ => ?_
    rw [star, filter_comm]
  have hx3 : ∑ b, nC hv hT b = ∑ w, wmk hv hT w := by
    unfold nC
    rw [fib, card_eq_sum_card_fiberwise (s := univ.filter _) (f := ow hv hT) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun w _ => ?_
    simp only [wmk]; congr 1; ext y; simp [and_comm]
  have hA : ∑ b, nA v T hv hT b = 3 * (univ.filter fun w => wlen hv hT w = 3).card := by
    unfold nA
    rw [fib, card_eq_sum_card_fiberwise (s := univ.filter _) (f := ow hv hT)
      (t := univ.filter fun w => wlen hv hT w = 3), sum_const_nat (m := 3), mul_comm]
    · intro w hw
      obtain ⟨x, rfl⟩ := ow_surj hv hT w
      have hw := (mem_filter.1 hw).2
      rw [← hw]
      simp only [wlen]; congr 1; ext y
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro e; rw [hl] at hw
      rw [← per_three hv hT h6 hF, per_eq e, hw]
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [hl]; exact (per_three hv hT h6 hF x).2 hx
  have ap := at_point hv hT h6 hF
  have hx : ((∑ b, nC hv hT b : ℕ) : ℤ) - (∑ b, if nA v T hv hT b = 1 then 1 else 0 : ℕ) =
      3 * (univ.filter fun w => wlen hv hT w = 3).card - 24 := by
    have : ((∑ b, nC hv hT b : ℕ) : ℤ) - (∑ b, if nA v T hv hT b = 1 then 1 else 0 : ℕ) =
        ((∑ b, nA v T hv hT b : ℕ) : ℤ) - ∑ _b : Fin 12, 2 := by
      push_cast
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      obtain ⟨h1, h2, h3⟩ := ap b
      rw [h3]
      interval_cases nA v T hv hT b <;> simp
    rw [this, hA]; push_cast; simp
  have m4 : ∀ w, wlen hv hT w ≤ 4 → wmk hv hT w = 0 := by
    intro w hw
    obtain ⟨x, rfl⟩ := ow_surj hv hT w
    rw [hl] at hw
    refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
    rintro y - ⟨e, hy⟩
    rw [← per_eq e] at hw
    have := per_ge hv hT h6 hF y
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := gap_numbers
    have hC : gapC = 2 * π - 3 * Astar := rfl
    obtain h | h : per (step hv hT) y = 3 ∨ per (step hv hT) y = 4 := by omega
    · rw [per_three hv hT h6 hF, hy] at h
      linarith
    · obtain ⟨d, Q, e1, z1, z2⟩ := quad_of_four hv hT h6 hF h
      have r := quadRange _ (quad_dots Q z1 (by rw [← e1]; exact z2)).1.le z1
      have f := (gap_facts hv hT h6 hF y).2.2.2.1
      change gap hv hT y = g ⟪v _, v _⟫ at f
      rw [← f, hy, hC] at r
      have := Astar_bounds.2
      have := pi_gt_d4
      norm_num at *; linarith
  have x3 : xn hv hT 3 = ∑ b, nC hv hT b := by
    unfold xn; rw [card_filter]; exact sum_congr rfl fun b _ => (ap b).2.2.symm
  have x1 : xn hv hT 1 = ∑ b, if nA v T hv hT b = 1 then 1 else 0 := by
    unfold xn; rw [card_filter]
  refine ⟨hl, h3, h48, x3.trans hx3, by rw [x3, x1]; exact hx, m4, fun w hw => ?_⟩
  obtain ⟨x, rfl⟩ := ow_surj hv hT w
  rw [hl] at hw ⊢
  exact marks_long hv hT h6 hF x hw

/-- (eq:shellwalks): `t = 4f - 48 + r ≥ 8 + r` and `x₃ - x₁ = 3t - 24 ≥ 3r`. -/
theorem shellwalks : (fk hv hT 3 : ℤ) = 4 * Fintype.card (Orb (step hv hT)) - 48 + rr hv hT ∧
    (8 : ℤ) + rr hv hT ≤ fk hv hT 3 ∧ (xn hv hT 3 : ℤ) - xn hv hT 1 = 3 * fk hv hT 3 - 24 ∧
    (3 : ℤ) * rr hv hT ≤ 3 * fk hv hT 3 - 24 := by
  obtain ⟨-, h3, h48, -, hx, -, -⟩ := walk_data hv hT h6 hF
  have h := triangles_eq (wlen hv hT) h3 h48
  have f := walks_ge hv hT h6 hF
  have e : (fk hv hT 3 : ℤ) = 4 * Fintype.card (Orb (step hv hT)) - 48 + rr hv hT := by
    unfold rr; push_cast; exact h
  exact ⟨e, by omega, hx, by omega⟩

/-- "Hence `r = 0`, no corner is marked, `x₃ = 0`, and (eq:shellwalks) gives `x₁ = 0`, `t = 8` and
`f = 14`." The other six walks have length four. -/
theorem count_all : (∀ w, wlen hv hT w = 3 ∨ wlen hv hT w = 4) ∧ rr hv hT = 0 ∧ (∀ w, wmk hv hT w = 0) ∧
    xn hv hT 3 = 0 ∧ xn hv hT 1 = 0 ∧ fk hv hT 3 = 8 ∧ fk hv hT 4 = 6 ∧
    Fintype.card (Orb (step hv hT)) = 14 := by
  obtain ⟨-, h3, h48, h, hx, m4, m5⟩ := walk_data hv hT h6 hF
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
    closing (wlen hv hT) (wmk hv hT) h3 h48 (walks_ge hv hT h6 hF) h hx m4 m5
  exact ⟨c1, sum_eq_zero fun w _ => by have := c1 w; omega, c2, c3, c4, c5, c6, c7⟩

/-- "Six long edges": all walks have length three or four, and there are two gaps `A_*` at every
point. -/
theorem count : (∀ x : CD v T, per (step hv hT) x = 3 ∨ per (step hv hT) x = 4) ∧
    (∀ b, nA v T hv hT b = 2) := by
  classical
  obtain ⟨c1, -, -, c3, c4, -⟩ := count_all hv hT h6 hF
  refine ⟨fun x => by rw [← (walk_data hv hT h6 hF).1]; exact c1 _, fun b => ?_⟩
  obtain ⟨h1, h2, -⟩ := at_point hv hT h6 hF b
  have z3 := filter_eq_empty_iff.1 (card_eq_zero.1 c3) (mem_univ b)
  have z1 := filter_eq_empty_iff.1 (card_eq_zero.1 c4) (mem_univ b)
  omega

/-- (eq:shelladj) for two successive corners of a walk of length four -/
theorem two_gaps {x : CD v T} (h : per (step hv hT) x = 4) :
    gap hv hT x + gap hv hT (step hv hT x) ≤ 2 * Bs - 0.03 * zz hv hT x ^ 2 := by
  obtain ⟨d, Q, e1, z1, z2⟩ := quad_of_four hv hT h6 hF h
  rw [(gap_facts hv hT h6 hF x).2.2.2.1, (gap_facts hv hT h6 hF (step hv hT x)).2.2.2.1]
  have r := quad_dots Q z1 (by rw [← e1]; exact z2)
  exact quadAdj _ _ r.1 z1 (by rw [e1]; exact r.2) z2 (by rw [e1]; exact quad_mul Q)

open Classical in
/-- "The angles of the six quadrilaterals add to `12(2π) - 24A = 24B`." -/
theorem quad_total : (univ.filter fun x : CD v T => ¬ gap hv hT x = Astar).card = 24 ∧
    ∑ x : CD v T with ¬ gap hv hT x = Astar, gap hv hT x = 24 * Bs ∧
    12 * (2 * π) - 24 * Astar = 24 * Bs := by
  have c2 := (count hv hT h6 hF).2
  let N := univ.filter fun x : CD v T => ¬ gap hv hT x = Astar
  let M := univ.filter fun x : CD v T => gap hv hT x = Astar
  have hM : M.card = 24 := by
    have : M.card = ∑ b, nA v T hv hT b := by
      rw [card_eq_sum_card_fiberwise (f := fun x : CD v T => x.1.1.1) (t := univ)
        (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun b _ => ?_
      rw [nA, star, filter_comm]
    rw [this, sum_congr rfl fun b _ => c2 b]; simp
  have hMN := card_filter_add_card_filter_not (s := (univ : Finset (CD v T))) (fun x => gap hv hT x = Astar)
  rw [card_univ, card_contacts h6] at hMN
  have hN : N.card = 24 := by change M.card + N.card = 48 at hMN; omega
  have tot : ∑ x, gap hv hT x = 24 * π := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun x : CD v T => x.1.1.1)
      (fun _ _ => mem_univ _)]
    refine (sum_congr rfl fun b _ => star_sum hv hT h6 hF b).trans ?_
    simp; ring
  have sM : ∑ x ∈ M, gap hv hT x = 24 * Astar := by
    rw [sum_congr rfl fun x hx => (mem_filter.1 hx).2, sum_const, hM]; simp
  have sN : ∑ x ∈ N, gap hv hT x = 24 * Bs := by
    have := sum_filter_add_sum_filter_not (univ : Finset (CD v T)) (fun x => gap hv hT x = Astar) (gap hv hT)
    rw [tot] at this
    change ∑ x ∈ M, _ + ∑ x ∈ N, _ = _ at this
    rw [sM] at this; unfold Bs; linarith
  exact ⟨hN, sN, by unfold Bs; ring⟩

/-- "By (eq:shelladj), applied to two pairs of corners, the sum for one quadrilateral is at most
`4B - .06x²`": the four gaps of a walk of length four, `x` one of the diagonal dot products. -/
theorem quad_four {x : CD v T} (h : per (step hv hT) x = 4) : gap hv hT x + gap hv hT (step hv hT x) +
    gap hv hT (step hv hT (step hv hT x)) + gap hv hT (step hv hT (step hv hT (step hv hT x))) ≤
      4 * Bs - 0.06 * zz hv hT x ^ 2 := by
  have i := Function.isPeriodicPt_minimalPeriod (step hv hT) x
  change Function.IsPeriodicPt (step hv hT) (per (step hv hT) x) x at i
  rw [h] at i
  have e : step hv hT (step hv hT (step hv hT (step hv hT x))) = x := i
  have z2 : zz hv hT (step hv hT (step hv hT x)) = zz hv hT x := by
    unfold zz
    rw [step_snd hv hT (step hv hT x), step_fst, ← step_fst hv hT (step hv hT (step hv hT x)),
      ← step_snd hv hT (step hv hT (step hv hT (step hv hT x))), e, real_inner_comm]
  have p2 : per (step hv hT) (step hv hT (step hv hT x)) = 4 := by
    rw [← h]
    refine per_eq (orb_eq.2 ?_)
    exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have a := two_gaps hv hT h6 hF h
  have b := two_gaps hv hT h6 hF p2
  rw [z2] at b
  linarith

/-- "The quadrilaterals are squares." -/
theorem squares (x : CD v T) (hx : gap hv hT x ≠ Astar) : zz hv hT x = 0 ∧ gap hv hT x = Bs := by
  classical
  obtain ⟨c1, c2⟩ := count hv hT h6 hF
  let N := univ.filter fun x : CD v T => ¬ gap hv hT x = Astar
  obtain ⟨hN, sN, -⟩ := quad_total hv hT h6 hF
  change N.card = 24 at hN
  change ∑ x ∈ N, _ = _ at sN
  have sN' : ∑ x ∈ N, gap hv hT (step hv hT x) = 24 * Bs := by
    rw [← sN]
    refine sum_equiv (step hv hT) (fun x => ?_) (fun _ _ => rfl)
    simp only [N, mem_filter, mem_univ, true_and, gap_step_three hv hT h6 hF]
  have four : ∀ x ∈ N, per (step hv hT) x = 4 := fun x hx =>
    (c1 x).resolve_left fun h => (mem_filter.1 hx).2 ((per_three hv hT h6 hF x).1 h)
  have adj : ∀ x ∈ N, gap hv hT x + gap hv hT (step hv hT x) ≤ 2 * Bs - 0.03 * zz hv hT x ^ 2 := by
    exact fun x hx => two_gaps hv hT h6 hF (four x hx)
  have S := sum_le_sum adj
  rw [sum_add_distrib, sum_sub_distrib, sN, sN', sum_const, hN, ← mul_sum] at S
  have z0 : ∑ x ∈ N, zz hv hT x ^ 2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    simp only [nsmul_eq_mul] at S; norm_num at S; linarith
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 z0 x (by simp [N, hx])
  have z : zz hv hT x = 0 := by simpa using this
  exact ⟨z, by rw [(gap_facts hv hT h6 hF x).2.2.2.1, z, g_zero]⟩

/-! ### The gaps at a point -/
omit hv hT h6 hF in
theorem inj_four {α : Type*} {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
omit hv hT h6 hF in
theorem cos_vals : cos Astar = 1 / 3 ∧ cos (Astar + Bs) = -1 ∧ cos (Astar + Astar) = -7 / 9 ∧
    cos (Bs + Bs) = -7 / 9 := by
  have c : cos Astar = 1 / 3 := trig_cos_Astar
  have d : cos (Astar + Astar) = -7 / 9 := by rw [← two_mul, cos_two_mul, c]; norm_num
  refine ⟨c, ?_, d, ?_⟩
  · unfold Bs; rw [add_sub_cancel, cos_pi]
  · unfold Bs
    rw [show π - Astar + (π - Astar) = 2 * π - (Astar + Astar) by ring, cos_two_pi_sub, d]

theorem mid (x : CD v T) : ⟪v x.1.1.2, v (nx hv hT (nx hv hT x)).1.1.2⟫ =
    1 / 4 + 3 / 4 * cos (gap hv hT x + gap hv hT (nx hv hT x)) := by
  have c := (nx hv hT (nx hv hT x)).2
  unfold Cn at c; rw [nx_fst, nx_fst] at c
  exact ((turn_two hv hT h6 hF x).contact x.2 c).1

theorem gapsAt_of (x : CD v T) (h0 : gap hv hT x = Astar)
    (h : (gap hv hT (nx hv hT x) = Bs ∧ gap hv hT (nx hv hT (nx hv hT x)) = Astar ∧
        gap hv hT (nx hv hT (nx hv hT (nx hv hT x))) = Bs) ∨
      (gap hv hT (nx hv hT x) = Astar ∧ gap hv hT (nx hv hT (nx hv hT x)) = Bs ∧
        gap hv hT (nx hv hT (nx hv hT (nx hv hT x))) = Bs)) : Cons.GapsAt v x.1.1.1 := by
  obtain ⟨cA, cAB, cAA, -⟩ := cos_vals
  have cBA : cos (Bs + Astar) = -1 := by rw [add_comm]; exact cAB
  have cB : cos Bs = -1 / 3 := by unfold Bs; rw [cos_pi_sub, cA]; norm_num
  obtain ⟨e, n1, n2, n3, r⟩ := around hv hT h6 hF x
  obtain ⟨-, k1, k2, -, -⟩ := around hv hT h6 hF (nx hv hT x)
  obtain ⟨-, l1, -, -, -⟩ := around hv hT h6 hF (nx hv hT (nx hv hT x))
  have z := fun x => (gap_two hv hT x).1
  have z0 := z x
  have z1 := z (nx hv hT x)
  have z2 := z (nx hv hT (nx hv hT x))
  have z3 := z (nx hv hT (nx hv hT (nx hv hT x)))
  have m0 := mid hv hT h6 hF x
  have m1 := mid hv hT h6 hF (nx hv hT x)
  unfold zz at z0 z1 z2 z3
  rw [r] at z3
  have s1 := nx_fst hv hT x
  have s2 := (nx_fst hv hT (nx hv hT x)).trans s1
  have s3 := (nx_fst hv hT (nx hv hT (nx hv hT x))).trans s2
  refine ⟨![x.1.1.2, (nx hv hT x).1.1.2, (nx hv hT (nx hv hT x)).1.1.2,
    (nx hv hT (nx hv hT (nx hv hT x))).1.1.2], ?_, ?_, ?_⟩
  · have d : ∀ {y z : CD v T}, y.1.1.1 = x.1.1.1 → z.1.1.1 = x.1.1.1 → y ≠ z → y.1.1.2 ≠ z.1.1.2 :=
      fun h1 h2 h3 h4 => h3 (cd_ext (h1.trans h2.symm) h4)
    exact inj_four (d rfl s1 n1) (d rfl s2 n2) (d rfl s3 n3) (d s1 s2 k1) (d s1 s3 k2) (d s2 s3 l1)
  · intro j
    constructor
    · intro hj
      have hne : x.1.1.1 ≠ j := by rintro rfl; rw [self_one hv] at hj; norm_num at hj
      let y : CD v T := ⟨⟨(x.1.1.1, j), hT.contact_edge _ _ hne hj⟩, hj⟩
      have hy : y ∈ star v T x.1.1.1 := mem_star.2 rfl
      rw [e] at hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with hy | hy | hy | hy
      · exact ⟨0, by rw [← hy]; rfl⟩
      · exact ⟨1, by change (nx hv hT x).1.1.2 = j; rw [← hy]⟩
      · exact ⟨2, by change (nx hv hT (nx hv hT x)).1.1.2 = j; rw [← hy]⟩
      · exact ⟨3, by change (nx hv hT (nx hv hT (nx hv hT x))).1.1.2 = j; rw [← hy]⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact x.2
      · have := (nx hv hT x).2; unfold Cn at this; rw [s1] at this; exact this
      · have := (nx hv hT (nx hv hT x)).2; unfold Cn at this; rw [s2] at this; exact this
      · have := (nx hv hT (nx hv hT (nx hv hT x))).2; unfold Cn at this; rw [s3] at this; exact this
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      rw [h0, cA] at z0; rw [h1, cB] at z1; rw [h2, cA] at z2; rw [h3, cB] at z3
      rw [h0, h1, cAB] at m0; rw [h1, h2, cBA] at m1
      refine ⟨z0.trans ?_, z1.trans ?_, z2.trans ?_, z3.trans ?_, m0.trans ?_, m1.trans ?_⟩ <;> norm_num
    · right
      rw [h0, cA] at z0; rw [h1, cA] at z1; rw [h2, cB] at z2; rw [h3, cB] at z3
      rw [h0, h1, cAA] at m0; rw [h1, h2, cAB] at m1
      refine ⟨z0.trans ?_, z1.trans ?_, z2.trans ?_, z3.trans ?_, m0.trans ?_, m1.trans ?_⟩ <;> norm_num

theorem gap_AB (x : CD v T) : gap hv hT x = Astar ∨ gap hv hT x = Bs := by
  by_cases h : gap hv hT x = Astar
  · exact .inl h
  · exact .inr (squares hv hT h6 hF x h).2

theorem gapsAt (b : Fin 12) : Cons.GapsAt v b := by
  obtain ⟨x, rfl⟩ := exists_star hv hT h6 hF b
  have s := around_sum hv hT h6 hF x
  have r := (around hv hT h6 hF x).2.2.2.2
  have AB := gap_AB hv hT h6 hF
  have F := gapsAt_of hv hT h6 hF
  have lt : Astar < Bs := by
    have := gap_numbers.2.2.2.2.2; unfold Bs; linarith
  have eB : Astar + Bs = π := by unfold Bs; ring
  have F1 := F (nx hv hT x)
  have F2 := F (nx hv hT (nx hv hT x))
  have F3 := F (nx hv hT (nx hv hT (nx hv hT x)))
  rw [r] at F1 F2 F3
  rw [nx_fst] at F1
  rw [nx_fst, nx_fst] at F2
  rw [nx_fst, nx_fst, nx_fst] at F3
  have F0 := F x
  rcases AB x with h0 | h0 <;> rcases AB (nx hv hT x) with h1 | h1 <;>
    rcases AB (nx hv hT (nx hv hT x)) with h2 | h2 <;>
    rcases AB (nx hv hT (nx hv hT (nx hv hT x))) with h3 | h3 <;>
    rw [h0, h1, h2, h3] at s <;>
    first
    | (exfalso; linarith)
    | exact F0 h0 (.inl ⟨h1, h2, h3⟩)
    | exact F0 h0 (.inr ⟨h1, h2, h3⟩)
    | exact F1 h1 (.inl ⟨h2, h3, h0⟩)
    | exact F1 h1 (.inr ⟨h2, h3, h0⟩)
    | exact F2 h2 (.inr ⟨h3, h0, h1⟩)
    | exact F3 h3 (.inr ⟨h0, h1, h2⟩)

/-- Two contacts of a point at a right angle are the neighbors of the point in a square. -/
theorem fourth (i a c : Fin 12) (ha : ⟪v i, v a⟫ = 1 / 2) (hc : ⟪v i, v c⟫ = 1 / 2)
    (hac : ⟪v a, v c⟫ = 0) : ∃ d, ⟪v a, v d⟫ = 1 / 2 ∧ ⟪v c, v d⟫ = 1 / 2 ∧ ⟪v i, v d⟫ = 0 := by
  have key : ∀ x : CD v T, zz hv hT x = 0 → ∃ d, ⟪v x.1.1.2, v d⟫ = 1 / 2 ∧
      ⟪v (nx hv hT x).1.1.2, v d⟫ = 1 / 2 ∧ ⟪v x.1.1.1, v d⟫ = 0 := by
    intro x z
    have hx : gap hv hT x ≠ Astar := fun h => by
      have := (gap_facts hv hT h6 hF x).2.2.2.2.1.1 h; rw [z] at this; norm_num at this
    have h4 := ((count hv hT h6 hF).1 x).resolve_left fun h => hx ((per_three hv hT h6 hF x).1 h)
    obtain ⟨d, Q, e1, -, -⟩ := quad_of_four hv hT h6 hF h4
    refine ⟨d, Q.ad, Q.bd, ?_⟩
    rw [← e1]
    exact (squares hv hT h6 hF _ fun h => hx ((gap_step_three hv hT h6 hF).1 h)).1
  have ne : ∀ {j}, ⟪v i, v j⟫ = 1 / 2 → i ≠ j := by
    rintro j hj rfl; rw [self_one hv] at hj; norm_num at hj
  let x : CD v T := ⟨⟨(i, a), hT.contact_edge _ _ (ne ha) ha⟩, ha⟩
  let y : CD v T := ⟨⟨(i, c), hT.contact_edge _ _ (ne hc) hc⟩, hc⟩
  obtain ⟨e, -, -, -, r⟩ := around hv hT h6 hF x
  have hy : y ∈ star v T x.1.1.1 := mem_star.2 rfl
  rw [e] at hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with hy | hy | hy | hy
  · exfalso
    have : c = a := congrArg (fun x : CD v T => x.1.1.2) hy
    rw [this, self_one hv] at hac; norm_num at hac
  · have := key x (by unfold zz; rw [← hy]; exact hac)
    rw [← hy] at this; exact this
  · exfalso
    have m := mid hv hT h6 hF x
    rw [← hy] at m
    change ⟪v a, v c⟫ = _ at m
    rw [hac] at m
    obtain ⟨-, cAB, cAA, cBB⟩ := cos_vals
    rcases gap_AB hv hT h6 hF x with h | h <;> rcases gap_AB hv hT h6 hF (nx hv hT x) with h' | h' <;>
      rw [h, h'] at m
    · rw [cAA] at m; norm_num at m
    · rw [cAB] at m; norm_num at m
    · rw [add_comm Bs, cAB] at m; norm_num at m
    · rw [cBB] at m; norm_num at m
  · have hr : nx hv hT y = x := by rw [hy]; exact r
    obtain ⟨d, d1, d2, d3⟩ := key y (by unfold zz; rw [hr, real_inner_comm]; exact hac)
    rw [hr] at d2
    exact ⟨d, d2, d1, d3⟩
end KeplerHand.Shell.W
