module

public import KeplerHand.VolTurn.Closing
public import KeplerHand.VolTurn.Count
public import KeplerHand.Contracts.VolSigns

/-! Chapter 23, section 5, "Closing the turn": Theorem signs (b), formula (ring), from Lemma gap
(`GapBounds`) and section 4 (`SectorFacts`). `VolTurn/Count.lean` has the case split by the numbers
of full sectors, `VolTurn/Closing.lean` the case of three `Q` and one `H`; here the rows of the
tables are summed over a turn.

A step of a `Turn` is a full sector or a gap. A maximal gap of the paper is a run of gap steps. -/

@[expose] public section

namespace KeplerHand.Vol
open Real

noncomputable section

inductive Kind | gap | Q | H | S | A2 | A3
  deriving DecidableEq, Fintype

namespace Turn
variable {x : ℝ} (T : Turn x)

/-- the next corner -/
abbrev nx (i : Fin T.n) : Fin T.n := finRotate T.n i
abbrev pv (i : Fin T.n) : Fin T.n := (finRotate T.n).symm i

/-- step `i` is of the given kind -/
def Is (i : Fin T.n) : Kind → Prop
  | .gap => T.full i = false
  | .Q => T.full i = true ∧ SecQ x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i)
  | .H => T.full i = true ∧ SecH x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i)
  | .S => T.full i = true ∧ SecS x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i)
  | .A2 => T.full i = true ∧ SecA2 x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i)
  | .A3 => T.full i = true ∧ SecA3 x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i)

theorem exists_kind (hF : SectorKinds) (hx : Crit x) (i : Fin T.n) : ∃ k, T.Is i k := by
  cases h : T.full i with
  | false => exact ⟨.gap, h⟩
  | true =>
    rcases hF _ _ _ _ _ _ (T.tet i h).1 hx with k | k | k | k | k
    exacts [⟨.Q, h, k⟩, ⟨.H, h, k⟩, ⟨.S, h, k⟩, ⟨.A2, h, k⟩, ⟨.A3, h, k⟩]

/-! ### Neighbors in the cyclic order -/
theorem nx_val (n : ℕ) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  obtain _ | n := n
  · exact i.elim0
  · by_cases h : i = Fin.last n
    · subst h; simp
    · rw [coe_finRotate_of_ne_last h, ite_eq_right]
      intro h'; exact h (Fin.ext (by simpa using h'))
theorem nx_ne (hn : 2 ≤ T.n) (i : Fin T.n) : T.nx i ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [nx_val] at this
  split at this <;> omega
theorem pv_ne (hn : 2 ≤ T.n) (i : Fin T.n) : T.pv i ≠ i := by
  intro h
  exact T.nx_ne hn i ((Equiv.symm_apply_eq _).1 h).symm
theorem nx_pv (i : Fin T.n) : T.nx (T.pv i) = i := Equiv.apply_symm_apply _ _
theorem nx_ne_pv (hn : 3 ≤ T.n) (i : Fin T.n) : T.nx i ≠ T.pv i := by
  intro h
  have h2 : finRotate T.n (T.nx i) = i := by rw [h]; exact T.nx_pv i
  have := congrArg Fin.val h2
  rw [nx_val, nx_val] at this
  have := i.isLt
  split_ifs at * <;> omega

/-! ### Angles of single steps -/
theorem corner (i : Fin T.n) : Corner x (T.a i) (T.b i) := (T.tri i).2

/-- The angle of a step is at least the angle in `[0,π]` between its corners. -/
theorem dih_le (i : Fin T.n) :
    dih x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i) ≤ T.θ i := by
  unfold dih
  rw [← T.cos_eq i]
  rcases le_total (T.θ i) π with h | h
  · rw [arccos_cos (T.pos i).le h]
  · exact (arccos_le_pi _).trans h

theorem dih_swap (x p q a b z : ℝ) : dih x p q a b z = dih x a b p q z := by
  unfold dih perp
  rw [mul_comm (rad2 x p q), mul_comm (axial x p q), add_comm (p ^ 2)]

end Turn

/-! ### The five kinds -/
theorem SecQ.short {x p q a b z : ℝ} (h : SecQ x p q a b z) : ShortSpokes p q a b := h.2.2.1
theorem SecH.short {x p q a b z : ℝ} (h : SecH x p q a b z) : ShortSpokes p q a b := h.2.2.1

/-- In a sector `A₂` whose long spoke is critical all spokes are at most `u₋`. -/
theorem SecA2.spokes {x p q a b z : ℝ} (h : SecA2 x p q a b z)
    (hc : critCount x p q a b z ≠ 1) : p ≤ 2.6508 ∧ q ≤ 2.6508 ∧ a ≤ 2.6508 ∧ b ≤ 2.6508 := by
  classical
  obtain ⟨-, hx, -, hl⟩ := h
  have key : ∀ y : ℝ, (if Crit y then 1 else 0) + (if 2.6508 < y then 1 else 0) =
      (if 2.4635 ≤ y then 1 else 0 : ℕ) := by
    intro y
    by_cases h1 : 2.4635 ≤ y <;> by_cases h2 : 2.6508 < y
    · rw [ite_eq_right (fun h : Crit y => absurd h.2 (not_le.2 h2)), ite_eq_left h2, ite_eq_left h1]
    · rw [ite_eq_left (show Crit y from ⟨h1, not_lt.1 h2⟩), ite_eq_right h2, ite_eq_left h1]
    · exfalso; norm_num at h1 h2; linarith
    · rw [ite_eq_right (fun h : Crit y => h1 h.1), ite_eq_right h2, ite_eq_right h1]
  have e : ∀ (P : ℝ → Prop) [DecidablePred P], ([x, p, q, a, b, z].filter (P ·)).length =
      (if P x then 1 else 0) + (if P p then 1 else 0) + (if P q then 1 else 0)
        + (if P a then 1 else 0) + (if P b then 1 else 0) + (if P z then 1 else 0) := by
    intro P _
    have : ∀ (y : ℝ) (l : List ℝ), ((y :: l).filter (P ·)).length =
        (if P y then 1 else 0) + (l.filter (P ·)).length := by
      intro y l
      by_cases h : P y <;> simp [h, add_comm]
    rw [this, this, this, this, this, this]
    simp [add_assoc]
  unfold critCount at hc
  unfold longCount at hl
  rw [e] at hc hl
  rw [ite_eq_left hx] at hc
  rw [← key, ← key, ← key, ← key, ← key, ← key, ite_eq_left hx] at hl
  have g : ∀ y : ℝ, (if 2.6508 < y then 1 else 0 : ℕ) = 0 → y ≤ 2.6508 := by
    intro y hy; by_contra hh; rw [ite_eq_left (not_le.1 hh)] at hy; exact one_ne_zero hy
  refine ⟨g _ ?_, g _ ?_, g _ ?_, g _ ?_⟩ <;> omega

/-! ### Summing a row of the table over a turn -/
def coef (g q h s a b : ℝ) : Kind → ℝ
  | .gap => g | .Q => q | .H => h | .S => s | .A2 => a | .A3 => b

theorem sum_coef {n : ℕ} (K : Fin n → Kind) (g q h s a b : ℝ) :
    ∑ i, coef g q h s a b (K i) =
      g * (Finset.univ.filter (K · = .gap)).card + q * (Finset.univ.filter (K · = .Q)).card
      + h * (Finset.univ.filter (K · = .H)).card + s * (Finset.univ.filter (K · = .S)).card
      + a * (Finset.univ.filter (K · = .A2)).card + b * (Finset.univ.filter (K · = .A3)).card := by
  have : ∀ i, coef g q h s a b (K i) =
      g * (if K i = .gap then 1 else 0) + q * (if K i = .Q then 1 else 0)
      + h * (if K i = .H then 1 else 0) + s * (if K i = .S then 1 else 0)
      + a * (if K i = .A2 then 1 else 0) + b * (if K i = .A3 then 1 else 0) := by
    intro i; cases K i <;> simp [coef]
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]

set_option maxHeartbeats 1000000 in
/-- Theorem signs (b). -/
theorem turnSign (hG : GapBounds) (hF : SectorFacts) : TurnSign := by
  intro x T hx
  have rho : 0.00815 ≤ arcRate x := hG.arc_crit x hx
  unfold Turn.total
  split_ifs with hn
  · have := pi_pos
    have : 0 ≤ arcRate x := by linarith
    positivity
  have n1 : 1 ≤ T.n := Nat.one_le_iff_ne_zero.2 hn
  have sθ : ∑ i, T.θ i = 2 * π := T.sum hn
  choose K hK using T.exists_kind hF.kinds hx
  have x1 : 2.463 ≤ x := by have := hx.1; norm_num at this ⊢; linarith
  have x2 : x ≤ 2.651 := by have := hx.2; norm_num at this ⊢; linarith
  -- charges of single steps
  have cgap : ∀ i, K i = .gap → 0.00815 * T.θ i ≤ T.charge i := by
    intro i hi
    have hf : T.full i = false := by have := hK i; rw [hi] at this; exact this
    have p1 := hG.pyr_crit x _ _ (T.tri i) hx
    have p2 := hG.pyr_crit x _ _ (T.tri (T.nx i)) hx
    have p3 := mul_le_mul_of_nonneg_right rho (T.arc_nonneg i hf)
    have e := T.gap i hf
    unfold Turn.charge
    simp only [hf, Bool.false_eq_true, ite_false]
    rw [e]; linarith
  have cfull : ∀ i, T.full i = true → T.charge i =
        Vol.charge x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i) ∧
      T.θ i = dih x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i) := by
    intro i hf
    refine ⟨?_, (T.tet i hf).2⟩
    unfold Turn.charge; simp only [hf, ite_true]
  have cQ : ∀ i, K i = .Q → T.full i = true ∧
      SecQ x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i) := fun i hi => by
    have := hK i; rw [hi] at this; exact this
  have cH : ∀ i, K i = .H → T.full i = true ∧
      SecH x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i) := fun i hi => by
    have := hK i; rw [hi] at this; exact this
  have cS : ∀ i, K i = .S → T.full i = true ∧
      SecS x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i) := fun i hi => by
    have := hK i; rw [hi] at this; exact this
  have cA2 : ∀ i, K i = .A2 → T.full i = true ∧
      SecA2 x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i) := fun i hi => by
    have := hK i; rw [hi] at this; exact this
  have cA3 : ∀ i, K i = .A3 → T.full i = true ∧
      SecA3 x (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) (T.z i) := fun i hi => by
    have := hK i; rw [hi] at this; exact this
  obtain ⟨qline, G1P, t1P, t1P'⟩ := hF.qline
  -- the numbers of the kinds
  set cnt : Kind → ℕ := fun k => (Finset.univ.filter (K · = k)).card with hcnt
  have cnt0 : ∀ k, cnt k = 0 → ∀ i, K i ≠ k := by
    intro k hk i hi
    have := Finset.card_eq_zero.1 hk
    have m : i ∈ Finset.univ.filter (K · = k) := by simp [hi]
    rw [this] at m; simp at m
  have cntpos : ∀ i, 1 ≤ cnt (K i) := fun i =>
    Finset.card_pos.2 ⟨i, by simp⟩
  have cnt1 : ∀ k, cnt k = 1 → ∀ i j, K i = k → K j = k → i = j := by
    intro k hk i j hi hj
    exact Finset.card_le_one.1 hk.le i (by simp [hi]) j (by simp [hj])
  have ncount : T.n = cnt .gap + cnt .Q + cnt .H + cnt .S + cnt .A2 + cnt .A3 := by
    have := sum_coef K 1 1 1 1 1 1
    have e : ∀ i, coef 1 1 1 1 1 1 (K i) = 1 := fun i => by cases K i <;> rfl
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_mul] at this
    exact_mod_cast this
  -- the total angle of the gaps
  set δ : ℝ := ∑ i, if K i = .gap then T.θ i else 0 with hδdef
  have δterm : ∀ i, 0 ≤ (if K i = .gap then T.θ i else 0) := fun i => by
    split_ifs; exacts [(T.pos i).le, le_rfl]
  have δ0 : 0 ≤ δ := Finset.sum_nonneg fun i _ => δterm i
  have δone : ∀ i, K i = .gap → T.θ i ≤ δ := fun i hi => by
    have := Finset.single_le_sum (fun i _ => δterm i) (Finset.mem_univ i)
    rwa [ite_eq_left hi] at this
  have δtwo : ∀ i j, i ≠ j → K i = .gap → K j = .gap → T.θ i + T.θ j ≤ δ := by
    intro i j hij hi hj
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      (fun i _ _ => δterm i)
    rwa [Finset.sum_pair hij, ite_eq_left hi, ite_eq_left hj] at this
  have ang67 : 2 ≤ T.n → ∀ i, 0.67 < T.θ i := fun h2 i =>
    (hF.any _ _ _ _ _ _ hx (T.corner i) (T.corner _) (T.z_ge h2 i)).trans_le (T.dih_le i)
  -- summation of a row: constants per kind, `j θ` for all steps, `c θ` for gaps
  have row : ∀ (j c q h s a b : ℝ),
      (∀ i, K i = .gap → c * T.θ i ≤ T.charge i + j * T.θ i) →
      (∀ i, K i = .Q → q ≤ T.charge i + j * T.θ i) →
      (∀ i, K i = .H → h ≤ T.charge i + j * T.θ i) →
      (∀ i, K i = .S → s ≤ T.charge i + j * T.θ i) →
      (∀ i, K i = .A2 → a ≤ T.charge i + j * T.θ i) →
      (∀ i, K i = .A3 → b ≤ T.charge i + j * T.θ i) →
      q * cnt .Q + h * cnt .H + s * cnt .S + a * cnt .A2 + b * cnt .A3 + c * δ ≤
        ∑ i, T.charge i + j * (2 * π) := by
    intro j c q h s a b h1 h2 h3 h4 h5 h6
    have := sum_coef K 0 q h s a b
    have e : ∑ i, (coef 0 q h s a b (K i) + c * (if K i = .gap then T.θ i else 0)) ≤
        ∑ i, (T.charge i + j * T.θ i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have g1 := h1 i; have g2 := h2 i; have g3 := h3 i; have g4 := h4 i; have g5 := h5 i
      have g6 := h6 i
      cases hk : K i <;> simp only [hk, coef, ite_true, reduceCtorEq, ite_false, mul_zero, add_zero,
        zero_add, true_implies, false_implies] at * <;> assumption
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, this,
      sθ] at e
    linarith
  have θ0 := fun i => (T.pos i).le
  -- first row
  have rQ1 : ∀ i, K i = .Q → -0.00556 ≤ T.charge i := fun i hi => by
    rw [(cfull i (cQ i hi).1).1]; exact (hF.q _ _ _ _ _ _ (cQ i hi).2).1
  have rH1 : ∀ i, K i = .H → 0.00343 ≤ T.charge i := fun i hi => by
    rw [(cfull i (cH i hi).1).1]; exact (hF.h _ _ _ _ _ _ (cH i hi).2).1
  have rS1 : ∀ i, K i = .S → 0.0172 ≤ T.charge i := fun i hi => by
    rw [(cfull i (cS i hi).1).1]; exact (hF.s _ _ _ _ _ _ (cS i hi).2).1
  have rA1 : ∀ i, K i = .A2 → 0.0069 ≤ T.charge i := fun i hi => by
    rw [(cfull i (cA2 i hi).1).1]; exact (hF.a2 _ _ _ _ _ _ (cA2 i hi).2).1
  have rB1 : ∀ i, K i = .A3 → 0.0178 ≤ T.charge i := fun i hi => by
    rw [(cfull i (cA3 i hi).1).1]; exact (hF.a3 _ _ _ _ _ _ (cA3 i hi).2).1
  have R1 := row 0 0.00815 (-0.00556) 0.00343 0.0172 0.0069 0.0178
    (fun i hi => by linarith [cgap i hi]) (fun i hi => by linarith [rQ1 i hi])
    (fun i hi => by linarith [rH1 i hi]) (fun i hi => by linarith [rS1 i hi])
    (fun i hi => by linarith [rA1 i hi]) (fun i hi => by linarith [rB1 i hi])
  -- second row
  have R2 := row 0.025 (0.025 + 0.00815) 0.029415 0.0504 0.0422 0.03729 0.03455
    (fun i hi => by linarith [cgap i hi])
    (fun i hi => by
      rw [(cfull i (cQ i hi).1).1, (cfull i (cQ i hi).1).2]
      exact (hF.q _ _ _ _ _ _ (cQ i hi).2).2.1)
    (fun i hi => by
      rw [(cfull i (cH i hi).1).1, (cfull i (cH i hi).1).2]
      exact (hF.h _ _ _ _ _ _ (cH i hi).2).2)
    (fun i hi => by
      rw [(cfull i (cS i hi).1).1, (cfull i (cS i hi).1).2]
      exact (hF.s _ _ _ _ _ _ (cS i hi).2).2)
    (fun i hi => by
      rw [(cfull i (cA2 i hi).1).1, (cfull i (cA2 i hi).1).2]
      exact (hF.a2 _ _ _ _ _ _ (cA2 i hi).2).2.1)
    (fun i hi => by
      rw [(cfull i (cA3 i hi).1).1, (cfull i (cA3 i hi).1).2]
      exact (hF.a3 _ _ _ _ _ _ (cA3 i hi).2).2)
  have R3 := row 0.05 (0.05 + 0.00815) 0.06439 0 0 0 0
    (fun i hi => by linarith [cgap i hi])
    (fun i hi => by
      rw [(cfull i (cQ i hi).1).1, (cfull i (cQ i hi).1).2]
      exact (hF.q _ _ _ _ _ _ (cQ i hi).2).2.2)
    (fun i hi => by linarith [rH1 i hi, θ0 i]) (fun i hi => by linarith [rS1 i hi, θ0 i])
    (fun i hi => by linarith [rA1 i hi, θ0 i]) (fun i hi => by linarith [rB1 i hi, θ0 i])
  -- with one gap, its neighbors are full sectors
  have nbr : cnt .gap = 1 → 2 ≤ T.n → ∀ i, K i = .gap → K (T.nx i) ≠ .gap ∧ K (T.pv i) ≠ .gap :=
    fun h1 h2 i hi => ⟨fun h => T.nx_ne h2 i (cnt1 _ h1 _ _ h hi),
      fun h => T.pv_ne h2 i (cnt1 _ h1 _ _ h hi)⟩
  have manygap : 2 ≤ T.n → 2 ≤ cnt .gap → 1.34 < δ := by
    intro h2 hc
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    linarith [δtwo i j hij hi hj, ang67 h2 i, ang67 h2 j]
  -- spokes at the two corners of step `i`, read from the neighboring sectors
  have shortNx : ∀ i, K (T.nx i) = .Q → Short (T.a (T.nx i)) ∧ Short (T.b (T.nx i)) :=
    fun i h => ⟨(cQ _ h).2.short.1, (cQ _ h).2.short.2.1⟩
  have shortPv : ∀ i, K (T.pv i) = .Q → Short (T.a i) ∧ Short (T.b i) := fun i h => by
    have := (cQ _ h).2.short.2.2
    rw [T.nx_pv i] at this; exact this
  have toR : ∀ {y : ℝ}, Short y → y ≤ 2.651 := fun h => by
    unfold Short at h; norm_num at h ⊢; linarith
  have main := count_cases (cnt .Q) (cnt .H) (cnt .S) (cnt .A2) (cnt .A3) δ (∑ i, T.charge i)
    (1 ≤ cnt .gap) δ0 ?_ ?_ (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_
  · exact main
  · -- a gap has angle above `0.67`
    intro hg
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases Nat.lt_or_ge T.n 2 with h | h
    · -- one gap closing on itself
      have : ∀ j, K j = .gap := fun j => by
        have := i.isLt; have := j.isLt
        rw [show j = i from Fin.ext (by omega)]; exact hi
      have e : δ = 2 * π := by
        rw [hδdef, ← sθ]; exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_left (this j)]
      rw [e]; have := pi_gt_three; norm_num; linarith
    · exact (ang67 h i).trans_le (δone i hi)
  · -- a single `A` needs a gap
    intro hA
    by_contra hcon
    push Not at hcon
    obtain ⟨hg, hne⟩ := hcon
    have n2 : 2 ≤ T.n := by omega
    have g0 : cnt .gap = 0 := by omega
    have isA : ∀ i, (K i = .A2 ∨ K i = .A3) → ∃ j, j ≠ i ∧ (K j = .A2 ∨ K j = .A3) := by
      intro i hi
      have ns : ¬ ShortSpokes (T.a i) (T.b i) (T.a (T.nx i)) (T.b (T.nx i)) := by
        rcases hi with h | h
        exacts [(cA2 i h).2.2.2.1, (cA3 i h).2.2.2.1]
      have kind : ∀ j, ¬ ShortSpokes (T.a j) (T.b j) (T.a (T.nx j)) (T.b (T.nx j)) →
          (K j = .A2 ∨ K j = .A3) := by
        intro j hj
        cases hk : K j
        · exact absurd hk (cnt0 _ g0 j)
        · exact absurd (cQ j hk).2.2.2.1 hj
        · exact absurd (cH j hk).2.2.2.1 hj
        · exact absurd (cS j hk).2.2.2.1 hj
        · exact Or.inl rfl
        · exact Or.inr rfl
      by_cases h : Short (T.a i) ∧ Short (T.b i)
      · refine ⟨T.nx i, T.nx_ne n2 i, kind _ fun hs => ns ⟨h.1, h.2, hs.1, hs.2.1⟩⟩
      · refine ⟨T.pv i, T.pv_ne n2 i, kind _ fun hs => h ?_⟩
        have := hs.2.2; rw [T.nx_pv i] at this; exact this
    have ex : ∃ i, K i = .A2 ∨ K i = .A3 := by
      rcases (by omega : 1 ≤ cnt .A2 ∨ 1 ≤ cnt .A3) with h | h <;>
      · obtain ⟨i, hi⟩ := Finset.card_pos.1 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, by tauto⟩
    obtain ⟨i, hi⟩ := ex
    obtain ⟨j, hij, hj⟩ := isA i hi
    have pi1 := cntpos i
    have pj1 := cntpos j
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi] at pi1 <;> rw [hj] at pj1
    · exact hij (cnt1 .A2 (by omega) _ _ hj hi)
    · omega
    · omega
    · exact hij (cnt1 .A3 (by omega) _ _ hj hi)
  · -- at most three full sectors, only `Q` and `H`
    intro s0 a0 b0 _
    have := row (-0.00815) 0 (-0.017) (-0.017) 0 0 0
      (fun i hi => by linarith [cgap i hi])
      (fun i hi => by
        rw [(cfull i (cQ i hi).1).1, (cfull i (cQ i hi).1).2]
        have := qline _ _ _ _ _ _ (-0.00815) (cQ i hi).2 (by norm_num) (by norm_num)
        linarith)
      (fun i hi => by
        have h1 := rH1 i hi
        have h2 := hF.hcost _ _ _ _ _ _ (cH i hi).2
        rw [← (cfull i (cH i hi).1).2] at h2
        linarith [h2.2.1, h2.2.2])
      (fun i hi => absurd hi (cnt0 _ s0 i)) (fun i hi => absurd hi (cnt0 _ a0 i))
      (fun i hi => absurd hi (cnt0 _ b0 i))
    linarith
  · -- four `Q` close
    intro q4 h0 s0 a0 b0 hg
    have := row (-1 / 30) 0 (G₁ 2.52 + -1 / 30 * t₁ 2.52) 0 0 0 0
      (fun i hi => absurd hi (cnt0 _ (by omega) i))
      (fun i hi => by
        rw [(cfull i (cQ i hi).1).1, (cfull i (cQ i hi).1).2]
        exact qline _ _ _ _ _ _ (-1 / 30) (cQ i hi).2 (by norm_num) (by norm_num))
      (fun i hi => absurd hi (cnt0 _ h0 i)) (fun i hi => absurd hi (cnt0 _ s0 i))
      (fun i hi => absurd hi (cnt0 _ a0 i)) (fun i hi => absurd hi (cnt0 _ b0 i))
    rw [q4, h0, s0, a0, b0] at this
    push_cast at this
    have := pi_gt_d6
    norm_num at *
    linarith
  · -- (tightest), first line
    intro q4 h0 s0 a0 b0 hg
    have n2 : 2 ≤ T.n := by omega
    rcases Nat.lt_or_ge (cnt .gap) 2 with h | h
    · obtain ⟨i, hi⟩ := Finset.card_pos.1 hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have allQ : ∀ j, K j ≠ .gap → K j = .Q := by
        intro j hj
        cases hk : K j
        · exact absurd hk hj
        · rfl
        · exact absurd hk (cnt0 _ h0 j)
        · exact absurd hk (cnt0 _ s0 j)
        · exact absurd hk (cnt0 _ a0 j)
        · exact absurd hk (cnt0 _ b0 j)
      obtain ⟨m1, m2⟩ := nbr (by omega) n2 i hi
      have s1 := shortPv i (allQ _ m2)
      have s2 := shortNx i (allQ _ m1)
      exact ((hF.short _ _ _ _ _ _ hx (T.corner i) (T.corner _) (T.z_ge n2 i)
        ⟨s1.1, s1.2, s2.1, s2.2⟩).trans_le (T.dih_le i)).trans_le (δone i hi)
    · linarith [manygap n2 h]
  · -- (tightest), second line
    intro q3 h0 s0 a1 b0 hg
    have n2 : 2 ≤ T.n := by omega
    rcases Nat.lt_or_ge (cnt .gap) 2 with h | h
    swap
    · left; linarith [manygap n2 h]
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 1 ≤ cnt .A2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_cases hc : critCount x (T.a e) (T.b e) (T.a (T.nx e)) (T.b (T.nx e)) (T.z e) = 1
    · -- the long spoke is longer than `u₋`
      right
      have := row 0 0.00815 (-0.00556) 0 0 0.0138 0
        (fun i hi => by linarith [cgap i hi]) (fun i hi => by linarith [rQ1 i hi])
        (fun i hi => absurd hi (cnt0 _ h0 i)) (fun i hi => absurd hi (cnt0 _ s0 i))
        (fun i hi => by
          obtain rfl := cnt1 _ a1 i e hi he
          have := (hF.a2 _ _ _ _ _ _ (cA2 i hi).2).2.2 hc
          rw [(cfull i (cA2 i hi).1).1]; linarith)
        (fun i hi => absurd hi (cnt0 _ b0 i))
      rw [q3, h0, s0, a1, b0] at this
      push_cast at this
      linarith
    left
    have sp := (cA2 e he).2.spokes hc
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have kinds : ∀ j, K j ≠ .gap → K j = .Q ∨ K j = .A2 := by
      intro j hj
      cases hk : K j
      · exact absurd hk hj
      · exact Or.inl rfl
      · exact absurd hk (cnt0 _ h0 j)
      · exact absurd hk (cnt0 _ s0 j)
      · exact Or.inr rfl
      · exact absurd hk (cnt0 _ b0 j)
    have up : ∀ {y : ℝ}, y ≤ 2.6508 → y ≤ 2.651 := fun h => by norm_num at h ⊢; linarith
    obtain ⟨m1, m2⟩ := nbr (by omega) n2 i hi
    refine lt_of_lt_of_le ?_ (δone i hi)
    refine lt_of_lt_of_le ?_ (T.dih_le i)
    -- the corner after the gap, when its sector is `A₂`
    have longNx : K (T.nx i) = .A2 → T.a (T.nx i) ≤ 2.651 ∧ T.b (T.nx i) ≤ 2.651 := by
      intro hj
      rw [cnt1 _ a1 _ e hj he]; exact ⟨up sp.1, up sp.2.1⟩
    have longPv : K (T.pv i) = .A2 → T.a i ≤ 2.651 ∧ T.b i ≤ 2.651 := by
      intro hj
      have q := cnt1 _ a1 _ e hj he
      have q' : T.nx e = i := by rw [← q]; exact T.nx_pv i
      have := sp.2.2
      rw [q'] at this; exact ⟨up this.1, up this.2⟩
    rcases kinds _ m2 with k2 | k2
    · have s1 := shortPv i k2
      have l : T.a (T.nx i) ≤ 2.651 ∧ T.b (T.nx i) ≤ 2.651 := by
        rcases kinds _ m1 with k1 | k1
        · exact ⟨toR (shortNx i k1).1, toR (shortNx i k1).2⟩
        · exact longNx k1
      exact hF.mixed _ _ _ _ _ _ hx (T.corner i) (T.corner _) (T.z_ge n2 i) s1.1 s1.2 l.1 l.2
    · have k1 : K (T.nx i) = .Q := (kinds _ m1).resolve_right fun k1 =>
        T.nx_ne_pv (by omega) i (cnt1 _ a1 _ _ k1 k2)
      have s2 := shortNx i k1
      have l := longPv k2
      rw [Turn.dih_swap]
      exact hF.mixed _ _ _ _ _ _ hx (T.corner _) (T.corner i) (T.z_ge n2 i) s2.1 s2.2 l.1 l.2
  · -- three `Q` and one `H`
    intro q3 h1 s0 a0 b0 hg
    have g0 : cnt .gap = 0 := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 1 ≤ cnt .H)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have G1x : -0.00556 < G₁ x := by
      have := q_line (x := x) (j := 0) hx.1 hx.2 (by norm_num) (by norm_num)
      linarith
    have qc := fun i (hi : K i = .Q) => hF.qcost _ _ _ _ _ _ (cQ i hi).2
    by_cases big : ∃ i, K i = .Q ∧ 0.017 ≤ 0.09 * (tt x (T.z i) - t₁ x)
    · -- one `Q` pays `0.017`
      obtain ⟨i₀, hi₀, hb⟩ := big
      have extra : -0.00556 + 0.017 ≤ T.charge i₀ := by
        have := qc i₀ hi₀
        rw [min_eq_right hb, ← (cfull _ (cQ i₀ hi₀).1).1] at this
        linarith [this.1, this.2.2]
      have s := sum_coef K 0 (-0.00556) 0.00343 0 0 0
      have : ∑ i, (coef 0 (-0.00556) 0.00343 0 0 0 (K i) + if i = i₀ then (0.017:ℝ) else 0) ≤
          ∑ i, T.charge i := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hh : i = i₀
        · subst hh; rw [ite_eq_left rfl, hi₀]; exact extra
        · rw [ite_eq_right hh, add_zero]
          cases hk : K i
          · exact absurd hk (cnt0 _ g0 i)
          · exact rQ1 i hk
          · exact rH1 i hk
          · exact absurd hk (cnt0 _ s0 i)
          · exact absurd hk (cnt0 _ a0 i)
          · exact absurd hk (cnt0 _ b0 i)
      rw [Finset.sum_add_distrib, s, Finset.sum_ite_eq' Finset.univ i₀,
        ite_eq_left (Finset.mem_univ _)] at this
      change 0 * (cnt .gap : ℝ) + _ * (cnt .Q : ℝ) + _ * (cnt .H : ℝ) + 0 * (cnt .S : ℝ)
        + 0 * (cnt .A2 : ℝ) + 0 * (cnt .A3 : ℝ) + _ ≤ _ at this
      rw [q3, h1] at this
      push_cast at this
      linarith
    push Not at big
    have hc := hF.hcost _ _ _ _ _ _ (cH e he).2
    have ze := (cH e he).2.2.2.2
    obtain ⟨j, j0, j9, hj⟩ := turn_QQQH (z := T.z e) x1 x2
      (by have := ze.1; norm_num at this ⊢; linarith) (by have := ze.2; norm_num at this ⊢; linarith)
    have s := sum_coef K 0 (G₁ x - j * t₁ x) (fH x (T.z e) - j * tt x (T.z e)) 0 0 0
    have : ∑ i, (coef 0 (G₁ x - j * t₁ x) (fH x (T.z e) - j * tt x (T.z e)) 0 0 0 (K i)
        + j * T.θ i) ≤ ∑ i, T.charge i := by
      refine Finset.sum_le_sum fun i _ => ?_
      cases hk : K i
      · exact absurd hk (cnt0 _ g0 i)
      · have c := qc i hk
        rw [min_eq_left (big i hk).le, ← (cfull _ (cQ i hk).1).1, ← (cfull _ (cQ i hk).1).2] at c
        have u1 := mul_nonneg j0 (sub_nonneg.2 c.2.2)
        have u2 := mul_nonneg (sub_nonneg.2 j9) (sub_nonneg.2 c.2.1)
        simp only [coef]
        linarith [c.1, c.2.2]
      · obtain rfl := cnt1 _ h1 i e hk he
        rw [← (cfull _ (cH i hk).1).1, ← (cfull _ (cH i hk).1).2] at hc
        have u1 := mul_nonneg j0 (sub_nonneg.2 hc.2.1)
        simp only [coef]
        linarith [hc.1, hc.2.1]
      · exact absurd hk (cnt0 _ s0 i)
      · exact absurd hk (cnt0 _ a0 i)
      · exact absurd hk (cnt0 _ b0 i)
    rw [Finset.sum_add_distrib, s, ← Finset.mul_sum, sθ] at this
    change 0 * (cnt .gap : ℝ) + _ * (cnt .Q : ℝ) + _ * (cnt .H : ℝ) + 0 * (cnt .S : ℝ)
      + 0 * (cnt .A2 : ℝ) + 0 * (cnt .A3 : ℝ) + _ ≤ _ at this
    rw [q3, h1] at this
    push_cast at this
    linarith

end
end KeplerHand.Vol
