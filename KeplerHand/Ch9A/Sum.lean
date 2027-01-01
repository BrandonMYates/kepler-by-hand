module

public import KeplerHand.Ch9A.Data
public import KeplerHand.Ch9A.Ring
public import KeplerHand.Contracts.Ch9A
public import KeplerHand.Trig
public import KeplerHand.Numerics

/-! Chapter 9, section 4: the summation. From (3) on every face of the split icosahedron,
`0.26 < U`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch9

variable {p : Fin 13 → V3} {T : SphereTri 13} {σ : Equiv.Perm (Fin 13)}

/-- the dots of the face `f`; `td p σ f i` is opposite corner `i` -/
noncomputable def td (p : Fin 13 → V3) (σ : Equiv.Perm (Fin 13)) (f : Fin 22) (i : Fin 3) : ℝ :=
  dot p (σ (V f (i + 1))) (σ (V f (i + 2)))
noncomputable def ud (p : Fin 13 → V3) (σ : Equiv.Perm (Fin 13)) (f : Fin 22) (i : Fin 3) : ℝ :=
  lift p (σ (V f i))
/-- the labelled face -/
noncomputable def Fc (f : Fin 22) : Face := face (lab (V f 0)) (lab (V f 1)) (lab (V f 2))

theorem dot_comm (p : Fin 13 → V3) (i j) : dot p i j = dot p j i := real_inner_comm _ _
theorem angAt_swap (p : Fin 13 → V3) (i j k) : angAt p i k j = angAt p i j k := by
  unfold angAt; rw [ang_swap, dot_comm p k j, dot_comm p i k, dot_comm p j i]
theorem sgnAt_swap (p : Fin 13 → V3) (i j k) : sgnAt p i k j = sgnAt p i j k := by
  unfold sgnAt; rw [sgnAng_swap, dot_comm p k j, dot_comm p i k, dot_comm p j i]
theorem add12 (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  revert i; decide
theorem ang_td (f : Fin 22) (i : Fin 3) : ang (td p σ f i) (td p σ f (i + 1)) (td p σ f (i + 2)) =
    angAt p (σ (V f i)) (σ (V f (i + 1))) (σ (V f (i + 2))) := by
  obtain ⟨h1, h2, h3, h4⟩ := add12 i
  unfold td angAt; rw [h1, h2, h3, h4]
theorem sgn_td (f : Fin 22) (i : Fin 3) :
    sgnAng (td p σ f i) (td p σ f (i + 1)) (td p σ f (i + 2)) =
    sgnAt p (σ (V f i)) (σ (V f (i + 1))) (σ (V f (i + 2))) := by
  obtain ⟨h1, h2, h3, h4⟩ := add12 i
  unfold td sgnAt; rw [h1, h2, h3, h4]

theorem faceAng_eq (p : Fin 13 → V3) {a b c : Fin 13} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceAng p a {a, b, c} = angAt p a b c := by
  have e1 : ({a, b, c} : Finset (Fin 13)).erase a = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h' | h' | h'⟩
      exacts [absurd h' h, .inl h', .inr h']
    · rintro (h | h)
      exacts [⟨h ▸ hab.symm, .inr (.inl h)⟩, ⟨h ▸ hac.symm, .inr (.inr h)⟩]
  have e2 : ({b, c} : Finset (Fin 13)).erase b = {c} := by
    rw [Finset.erase_insert]; simpa using hbc
  have e3 : ({b, c} : Finset (Fin 13)).erase c = {b} := by
    rw [Finset.pair_comm, Finset.erase_insert]; simpa using hbc.symm
  unfold faceAng
  rw [e1, Finset.sum_pair hbc, e2, e3, Finset.sum_singleton, Finset.sum_singleton, angAt_swap p a b c]
  ring

theorem face_mem (h : T.faces = splitFaces.image (·.image σ)) (f : Fin 22) :
    ({σ (V f 0), σ (V f 1), σ (V f 2)} : Finset (Fin 13)) ∈ T.faces := by
  rw [h, ← fset_image]
  refine Finset.mem_image.2 ⟨fset f, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  unfold fset; rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
theorem V_ne3 (f : Fin 22) : V f 0 ≠ V f 1 ∧ V f 1 ≠ V f 2 ∧ V f 0 ≠ V f 2 :=
  ⟨(V_ne f 0).1, (V_ne f 1).1, (V_ne f 0).2⟩

/-- the angles at a vertex -/
theorem angle_sum_cor (hh : IsHullTri p T) (h : T.faces = splitFaces.image (·.image σ)) (l : Fin 13) :
    ∑ q ∈ cor l, ang (td p σ q.1 q.2) (td p σ q.1 (q.2 + 1)) (td p σ q.1 (q.2 + 2)) = 2 * π := by
  rw [← hh.angle_sum (σ l), h, ← fset_image, Finset.image_image, Finset.sum_filter,
    Finset.sum_image (by
      intro a _ b _ e
      exact fset_inj (Finset.image_injective σ.injective e))]
  unfold cor
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  obtain ⟨n1, n2, n3⟩ := V_ne3 f
  have s1 := σ.injective.ne n1
  have s2 := σ.injective.ne n2
  have s3 := σ.injective.ne n3
  have ef : (fset f).image σ = {σ (V f 0), σ (V f 1), σ (V f 2)} := by
    unfold fset; rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  simp only [Function.comp_apply, ang_td, Fin.sum_univ_three, ef]
  show (if V f 0 = l then angAt p (σ (V f 0)) (σ (V f 1)) (σ (V f 2)) else 0)
    + (if V f 1 = l then angAt p (σ (V f 1)) (σ (V f 2)) (σ (V f 0)) else 0)
    + (if V f 2 = l then angAt p (σ (V f 2)) (σ (V f 0)) (σ (V f 1)) else 0) = _
  by_cases h0 : V f 0 = l
  · subst h0
    rw [if_pos rfl, if_neg n1.symm, if_neg n3.symm, if_pos (by simp), faceAng_eq p s1 s3 s2]; ring
  by_cases h1 : V f 1 = l
  · subst h1
    rw [if_neg n1, if_pos rfl, if_neg n2.symm, if_pos (by simp), Finset.insert_comm,
      faceAng_eq p s1.symm s2 s3, angAt_swap]; ring
  by_cases h2 : V f 2 = l
  · subst h2
    rw [if_neg n3, if_neg n2, if_pos rfl, if_pos (by simp),
      show ({σ (V f 0), σ (V f 1), σ (V f 2)} : Finset (Fin 13)) =
        {σ (V f 2), σ (V f 0), σ (V f 1)} by ext; simp; tauto,
      faceAng_eq p s3.symm s2.symm s1]; ring
  · rw [if_neg h0, if_neg h1, if_neg h2, if_neg]
    · ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, σ.injective.eq_iff, not_or]
      exact ⟨Ne.symm h0, Ne.symm h1, Ne.symm h2⟩

/-- At a vertex with angles summing to `2π`, `∑ γ ≥ G` for five faces. -/
theorem sum_gamma {ι : Type*} (S : Finset ι) (δ : ι → ℝ) (hS : ∑ i ∈ S, δ i = Ggap)
    (hG : 0 ≤ Ggap) : Ggap ≤ ∑ i ∈ S, min Ggap (pos (δ i)) := by
  have h0 : ∀ i, 0 ≤ min Ggap (pos (δ i)) := fun i => le_min hG (le_max_right _ _)
  by_cases h : ∃ i ∈ S, Ggap ≤ δ i
  · obtain ⟨i, hi, h⟩ := h
    calc Ggap = min Ggap (pos (δ i)) := (min_eq_left (h.trans (le_max_left _ _))).symm
      _ ≤ _ := Finset.single_le_sum (f := fun i => min Ggap (pos (δ i))) (fun i _ => h0 i) hi
  · push Not at h
    rw [← hS]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [hS]; exact le_min (h i hi).le (le_max_left _ _)

/-! ### The two parts of the score -/

noncomputable def edgePart (p : Fin 13 → V3) (σ : Equiv.Perm (Fin 13)) (q : Fin 22 × Fin 3) : ℝ :=
  (Fc q.1).A q.2 * edgeT (td p σ q.1) q.2 + trans (Fc q.1) (td p σ q.1) (ud p σ q.1) q.2
noncomputable def vertPart (p : Fin 13 → V3) (σ : Equiv.Perm (Fin 13)) (q : Fin 22 × Fin 3) : ℝ :=
  ((Fc q.1).w q.2 + (Fc q.1).s q.2 * ud p σ q.1 q.2) * del (td p σ q.1) q.2
    - ((Fc q.1).g q.2 - (Fc q.1).m q.2 * ud p σ q.1 q.2) * min Ggap (pos (del (td p σ q.1) q.2))
    + (Fc q.1).P q.2 * ud p σ q.1 q.2

theorem Fc_edge (f : Fin 22) (i : Fin 3) : (Fc f).A i = co 0 (f, i) / 10000 ∧
    (Fc f).D i = co 1 (f, i) / 10000 ∧ (Fc f).E i = co 2 (f, i) / 10000 ∧
    (Fc f).H i = co 3 (f, i) / 10000 ∧ (Fc f).L i = co 4 (f, i) / 10000 ∧
    (Fc f).N₁ i = co 5 (f, i) / 10000 ∧ (Fc f).N₂ i = co 6 (f, i) / 10000 := by
  unfold co; simp only [← edge_cast]
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Fc_vert (f : Fin 22) (i : Fin 3) : (Fc f).w i = vertZ (lab (V f i)) 0 / 10000 ∧
    (Fc f).s i = vertZ (lab (V f i)) 1 / 10000 ∧ (Fc f).g i = vertZ (lab (V f i)) 2 / 10000 ∧
    (Fc f).m i = vertZ (lab (V f i)) 3 / 10000 ∧ (Fc f).P i = pr (f, i) / 10000 := by
  unfold pr; simp only [← vert_cast, ← price_cast]
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem score_split (f : Fin 22) : score (Fc f) (td p σ f) (ud p σ f) =
    (cTZ (lab (V f 0)) (lab (V f 1)) (lab (V f 2)) : ℝ) / 10000
      + ∑ i, vertPart p σ (f, i) + ∑ i, edgePart p σ (f, i) := by
  rw [← cT_cast]
  unfold score scoreWith vertPart edgePart
  rw [add_assoc, ← Finset.sum_add_distrib]
  exact congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => by ring)

theorem edgeT_eq (t : Fin 3 → ℝ) (i : Fin 3) : edgeT t i =
    -(pos (0.5 - t i - 5 / 54) ^ 2 *
      (rdot (t i) (t (i + 1)) (t (i + 2)) / √(gramM2 (t i) (t (i + 1)) (t (i + 2))))) := by
  have : gramM2 (t i) (t (i + 1)) (t (i + 2)) = 2 * ((1 - t 0) * (1 - t 1) * (1 - t 2)) := by
    unfold gramM2
    fin_cases i
    · rfl
    · show 2 * ((1 - t 1) * (1 - t 2) * (1 - t 0)) = _; ring
    · show 2 * ((1 - t 2) * (1 - t 0) * (1 - t 1)) = _; ring
  rw [this]; unfold edgeT rdot; ring

theorem face_facts (hh : IsHullTri p T) (h : T.faces = splitFaces.image (·.image σ)) (f : Fin 22) :
    HeightGe 0.63 (td p σ f 0) (td p σ f 1) (td p σ f 2) := by
  obtain ⟨n1, n2, n3⟩ := V_ne3 f
  exact hh.height _ _ _ (σ.injective.ne n1) (σ.injective.ne n2) (σ.injective.ne n3) (face_mem h f)

theorem dir_norm (hp : IsLocal p) (i : Fin 13) : ‖dir p i‖ = 1 := by
  have : ‖p i‖ ≠ 0 := by have := hp.one_le i; positivity
  unfold dir; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]
theorem abs_dot (hp : IsLocal p) (i j : Fin 13) : |dot p i j| ≤ 1 := by
  have := abs_real_inner_le_norm (dir p i) (dir p j)
  rwa [dir_norm hp, dir_norm hp, one_mul] at this
theorem tri_td (hp : IsLocal p) (hh : IsHullTri p T) (h : T.faces = splitFaces.image (·.image σ))
    (f : Fin 22) (i : Fin 3) : TriDots (td p σ f i) (td p σ f (i + 1)) (td p σ f (i + 2)) := by
  have := (height63 _ _ _ (abs_dot hp _ _) (abs_dot hp _ _) (abs_dot hp _ _) (face_facts hh h f)).1
  fin_cases i
  · exact this
  · exact this.rot
  · exact this.rot.rot

theorem edge_pair (hp : IsLocal p) (hh : IsHullTri p T) (h : T.faces = splitFaces.image (·.image σ))
    (q : Fin 22 × Fin 3) : edgePart p σ q + edgePart p σ (opp q) ≤ 0 := by
  have e1 := opp_fst q
  have e2 := opp_snd q
  have hne := opp_ne q
  obtain ⟨n1, n2⟩ := V_ne q.1 q.2
  have n3 := (V_ne q.1 (q.2 + 1)).1
  rw [(add12 q.2).1] at n3
  obtain ⟨m1, m2⟩ := V_ne (opp q).1 (opp q).2
  rw [e1] at m1
  rw [e2] at m2
  have et : td p σ (opp q).1 (opp q).2 = td p σ q.1 q.2 := by
    unfold td; rw [e1, e2, dot_comm]
  have hf := face_mem h q.1
  have hg := face_mem h (opp q).1
  have r3 : ∀ (g : Fin 22) (i : Fin 3), ({σ (V g 0), σ (V g 1), σ (V g 2)} : Finset (Fin 13)) =
      {σ (V g (i + 1)), σ (V g (i + 2)), σ (V g i)} := by
    intro g i
    fin_cases i
    · show _ = ({σ (V g 1), σ (V g 2), σ (V g 0)} : Finset (Fin 13)); ext; simp; tauto
    · show _ = ({σ (V g 2), σ (V g 0), σ (V g 1)} : Finset (Fin 13)); ext; simp; tauto
    · rfl
  rw [r3 _ q.2] at hf
  rw [r3 _ (opp q).2, e1, e2, Finset.insert_comm] at hg
  have ss := hh.signed _ _ _ _ (σ.injective.ne n3) (σ.injective.ne hne.symm)
    (σ.injective.ne n1) (σ.injective.ne n2) (σ.injective.ne m2) (σ.injective.ne m1) hf hg
  rw [← sgn_td] at ss
  have hs' : sgnAt p (σ (V (opp q).1 (opp q).2)) (σ (V q.1 (q.2 + 1))) (σ (V q.1 (q.2 + 2))) =
      sgnAng (td p σ (opp q).1 (opp q).2) (td p σ (opp q).1 ((opp q).2 + 1))
        (td p σ (opp q).1 ((opp q).2 + 2)) := by
    rw [sgn_td, e1, e2, sgnAt_swap]
  rw [hs', et] at ss
  have t2 := tri_td hp hh h (opp q).1 (opp q).2
  rw [et] at t2
  have key := rDivMPair _ _ _ _ _ (tri_td hp hh h q.1 q.2) t2 ss
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := Fc_edge q.1 q.2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := Fc_edge (opp q).1 (opp q).2
  have hu1 : ud p σ (opp q).1 ((opp q).2 + 1) = ud p σ q.1 (q.2 + 2) := by unfold ud; rw [e1]
  have hu2 : ud p σ (opp q).1 ((opp q).2 + 2) = ud p σ q.1 (q.2 + 1) := by unfold ud; rw [e2]
  unfold edgePart trans
  rw [edgeT_eq, edgeT_eq, et, hu1, hu2, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7]
  simp only [Prod.mk.eta]
  rw [(co_A q).1, co_D, co_E, co_H, co_L, (co_N q).1, (co_N q).2]
  push_cast
  have hA : (0 : ℝ) ≤ co 0 q := by exact_mod_cast (co_A q).2
  have := mul_nonneg (mul_nonneg hA (sq_nonneg (pos (0.5 - td p σ q.1 q.2 - 5 / 54)))) key
  linarith

theorem edge_sum (hp : IsLocal p) (hh : IsHullTri p T) (h : T.faces = splitFaces.image (·.image σ)) :
    ∑ q, edgePart p σ q ≤ 0 := by
  have e : ∑ q, edgePart p σ (opp q) = ∑ q, edgePart p σ q :=
    Equiv.sum_comp (Function.Involutive.toPerm opp opp_opp) (edgePart p σ)
  have := Finset.sum_nonpos fun q (_ : q ∈ Finset.univ) => edge_pair hp hh h q
  rw [Finset.sum_add_distrib, e] at this
  linarith

/-- upper bounds for `-(w Y_d + g G)` -/
noncomputable def bd : Lab → ℝ
  | .A => -1.2138206 | .B => 0.1136626 | .C => 0.0660558 | .D => 0.1525381 | .E => 0.1369903
  | .X => 0.2501201

theorem vert_sum (hh : IsHullTri p T) (h : T.faces = splitFaces.image (·.image σ)) (l : Fin 13)
    (h0 : 0 ≤ lift p (σ l)) (h1 : lift p (σ l) ≤ 0.26) :
    ∑ q ∈ cor l, vertPart p σ q ≤ bd (lab l) + 3.8013007 * lift p (σ l) := by
  set u := lift p (σ l) with hu
  have hG := Ggap_gt
  have hG' := Ggap_lt
  have hd : ∑ q ∈ cor l, del (td p σ q.1) q.2 = 2 * π - dg (lab l) * Astar := by
    unfold del
    rw [Finset.sum_sub_distrib, angle_sum_cor hh h, Finset.sum_const, card_cor, nsmul_eq_mul]
  have e : ∑ q ∈ cor l, vertPart p σ q =
      (vertZ (lab l) 0 / 10000 + vertZ (lab l) 1 / 10000 * u) * (2 * π - dg (lab l) * Astar)
      - (vertZ (lab l) 2 / 10000 - vertZ (lab l) 3 / 10000 * u)
        * ∑ q ∈ cor l, min Ggap (pos (del (td p σ q.1) q.2)) + prS (lab l) / 10000 * u := by
    rw [← hd, ← pr_sum, Int.cast_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq : V q.1 q.2 = l := (Finset.mem_filter.1 hq).2
    obtain ⟨a1, a2, a3, a4, a5⟩ := Fc_vert q.1 q.2
    have : ud p σ q.1 q.2 = u := by unfold ud; rw [hq]
    unfold vertPart
    rw [a1, a2, a3, a4, a5, this, hq]
  have hg : dg (lab l) = 5 → Ggap ≤ ∑ q ∈ cor l, min Ggap (pos (del (td p σ q.1) q.2)) := by
    intro h5
    refine sum_gamma _ _ ?_ (by linarith)
    rw [hd, h5]; unfold Ggap; norm_num
  rw [e]
  generalize ∑ q ∈ cor l, min Ggap (pos (del (td p σ q.1) q.2)) = S at hg
  have a1 := Astar_gt; have a2 := Astar_lt; have a3 := pi_gt; have a4 := pi_lt
  have gd : Ggap = 2 * π - 5 * Astar := rfl
  generalize lab l = x at *
  have key5 : ∀ w s g m P : ℝ, 0 ≤ g - m * 0.26 → 0 ≤ m → 0 ≤ s → Ggap ≤ S →
      (w + s * u) * Ggap - (g - m * u) * S + P * u ≤
        (w - g) * Ggap + (s * 0.128388220476 + m * 0.128388220476 + P) * u := by
    intro w s g m P h1' h2 h3 h4
    have h5 : 0 ≤ g - m * u := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    have h7 : 0 ≤ (s + m) * u * (0.128388220476 - Ggap) :=
      mul_nonneg (mul_nonneg (by linarith) h0) (by linarith)
    linarith
  cases x
  case A =>
    norm_num [vertZ, prS, bd, dg]
    linarith
  case B =>
    have := key5 1.1956 0.0802 0.3103 0.9456 3.6696 (by norm_num) (by norm_num) (by norm_num) (hg rfl)
    rw [gd] at this
    norm_num [vertZ, prS, bd, dg] at this ⊢
    linarith
  case C =>
    have := key5 0.5145 0.6678 0 0 3.7153 (by norm_num) (by norm_num) (by norm_num) (hg rfl)
    rw [gd] at this
    norm_num [vertZ, prS, bd, dg] at this ⊢
    linarith
  case D =>
    have := key5 1.5342 0.0842 0.3461 0.9030 3.6745 (by norm_num) (by norm_num) (by norm_num) (hg rfl)
    rw [gd] at this
    norm_num [vertZ, prS, bd, dg] at this ⊢
    linarith
  case E =>
    have := key5 1.4708 0 0.4038 1.0153 3.6707 (by norm_num) (by norm_num) (by norm_num) (hg rfl)
    rw [gd] at this
    norm_num [vertZ, prS, bd, dg] at this ⊢
    linarith
  case X =>
    have := mul_nonneg h0 (show 0 ≤ 1.359347637820 - (2 * π - 4 * Astar) by linarith)
    norm_num [vertZ, prS, bd, dg] at this ⊢
    linarith

theorem summation (hA : ExcessTwoIso) : Summation := by
  intro h3 p T hp hh hT
  obtain ⟨σ, h⟩ := hA T hT
  by_contra hU
  push Not at hU
  have h0 : ∀ i, 0 ≤ lift p i := fun i => by unfold lift; linarith [hp.one_le i]
  have hsub : ∀ S : Finset (Fin 13), ∑ i ∈ S, lift p i ≤ 0.26 := fun S =>
    (Finset.sum_le_univ_sum_of_nonneg h0).trans hU
  have h1 : ∀ i, lift p i ≤ 0.26 := fun i => by simpa using hsub {i}
  have hs : ∀ f, 0 ≤ score (Fc f) (td p σ f) (ud p σ f) := by
    intro f
    obtain ⟨n1, n2, n3⟩ := V_ne3 f
    refine h3 _ _ _ (isFace_V f) _ _ (fun i => abs_dot hp _ _) (face_facts hh h f)
      ⟨fun i => h0 _, ?_, fun i => ?_⟩
    · have := hsub {σ (V f 0), σ (V f 1), σ (V f 2)}
      rw [Finset.sum_insert (by simp [n1, n3]), Finset.sum_pair (σ.injective.ne n2)] at this
      unfold ud; linarith
    · refine dotLeContact _ p hp _ _ (σ.injective.ne ?_)
      have := (V_ne f (i + 1)).1
      rwa [(add12 i).1] at this
  have hsum := Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => hs f
  simp only [score_split] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Fintype.sum_prod_type,
    ← Fintype.sum_prod_type, ← Finset.sum_div, ← Int.cast_sum, cT_sum] at hsum
  have he := edge_sum hp hh h
  have hv : ∑ q, vertPart p σ q ≤ ∑ l, (bd (lab l) + 3.8013007 * lift p (σ l)) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun q : Fin 22 × Fin 3 => V q.1 q.2) (vertPart p σ)]
    exact Finset.sum_le_sum fun l _ => vert_sum hh h l (h0 _) (h1 _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp σ (lift p)] at hv
  have hb : ∑ l, bd (lab l) ≤ -1.0117 := by
    simp [Fin.sum_univ_succ, lab, bd]
    norm_num
  have : ∑ i, lift p i ≤ 0.26 := hU
  push_cast at hsum
  linarith

end KeplerHand.Ch9
