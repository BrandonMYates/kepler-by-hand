module

public import KeplerHand.Cons.ShellDart
public import KeplerHand.Tri.Small

/-! Section 24, "Six long edges": the closed walks. `step` follows a contact arc `a → b` and turns at `b`
into the next arc on a fixed side; the walks are its orbits. A contact arc `a → b` is the element
`(b, a)` of `CD v T`.
* `card_contacts`: with six long edges there are `48` directed contacts, and four at each point.
* `walks_ge`: there are at least `14` closed walks. The paper uses Euler's formula for each component
  of the contact graph. Here the formula enters through the `20` triangles: each of the six long
  edges, when it is removed, joins at most two regions. -/

@[expose] public section

open Finset Real
open scoped RealInnerProductSpace
namespace KeplerHand.Shell.W
variable {v : Fin 12 → V3} {T : SphereTri 12}

/-- the same edge, seen from the other end -/
def flip (T : SphereTri 12) : Equiv.Perm (Dart T) where
  toFun d := ⟨(d.1.2, d.1.1), d.2.symm4A⟩
  invFun d := ⟨(d.1.2, d.1.1), d.2.symm4A⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem flip_cn {d : Dart T} (h : Cn v d) : Cn v (flip T d) := by
  unfold Cn at *; rw [real_inner_comm]; exact h
def flipC (v : Fin 12 → V3) (T : SphereTri 12) : Equiv.Perm (CD v T) where
  toFun d := ⟨flip T d, flip_cn d.2⟩
  invFun d := ⟨flip T d, flip_cn d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (hv : IsShell v) (hT : IsShellTri v T)
/-- one step of a walk: from `a → b` to `b → c` -/
noncomputable def step : Equiv.Perm (CD v T) := (nx hv hT).trans (flipC v T)
theorem step_snd (x : CD v T) : (step hv hT x).1.1.2 = x.1.1.1 := nx_fst hv hT x
theorem step_fst (x : CD v T) : (step hv hT x).1.1.1 = (nx hv hT x).1.1.2 := rfl

/-- the triangle on the side `b × a` of the edge `(b, a)` -/
noncomputable def fc (d : Dart T) : Finset (Fin 12) := {d.1.1, d.1.2, (rot hv hT d).1.2}
theorem fc_mem (d : Dart T) : fc hv hT d ∈ T.faces := (rot_ori hv hT d).1
theorem fc_eq {b a c : Fin 12} (h : Ori v T b a c) : fc hv hT ⟨(b, a), h.1.adj⟩ = {b, a, c} := by
  unfold fc; rw [ori_unique hv hT (rot_ori hv hT ⟨(b, a), h.1.adj⟩) h]
theorem fc_flip_rot (d : Dart T) : fc hv hT (flip T (rot hv hT d)) = fc hv hT d := by
  have o := rot_ori hv hT d
  have := fc_eq hv hT o.rot
  rw [show flip T (rot hv hT d) = ⟨((rot hv hT d).1.2, d.1.1), o.rot.1.adj⟩ from rfl, this]
  unfold fc; ext x; simp only [mem_insert, mem_singleton]; tauto

/-- functions on the triangles with equal values on both sides of every long edge -/
def V : Submodule ℝ (T.faces → ℝ) where
  carrier := {h | ∀ d : Dart T, ¬ Cn v d → h ⟨_, fc_mem hv hT d⟩ = h ⟨_, fc_mem hv hT (flip T d)⟩}
  add_mem' := fun ha hb d hd => by
    simp only [Set.mem_ofPred_eq] at ha hb
    simp only [Pi.add_apply]; rw [ha d hd, hb d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c h ha d hd => by
    simp only [Set.mem_ofPred_eq] at ha
    simp only [Pi.smul_apply]; rw [ha d hd]

theorem V_run {h : T.faces → ℝ} (hh : h ∈ V hv hT) (d : Dart T) (n : ℕ)
    (hn : ∀ j, 0 < j → j < n → ¬ Cn v ((rot hv hT ^ j) d)) (n0 : 0 < n) :
    h ⟨_, fc_mem hv hT (flip T ((rot hv hT ^ n) d))⟩ = h ⟨_, fc_mem hv hT d⟩ := by
  have fr : ∀ d, h ⟨_, fc_mem hv hT (flip T (rot hv hT d))⟩ = h ⟨_, fc_mem hv hT d⟩ := fun d => by
    congr 1; exact Subtype.ext (fc_flip_rot hv hT d)
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, fr]
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · rfl
    · rw [hh _ (hn n h0 (by omega))]
      exact ih (fun j h1 h2 => hn j h1 (by omega)) h0

/-- the value of `h` along the walks -/
noncomputable def toW : V hv hT →ₗ[ℝ] (CD v T → ℝ) where
  toFun h x := h.1 ⟨_, fc_mem hv hT x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toW_step (h : V hv hT) (x : CD v T) : toW hv hT h (step hv hT x) = toW hv hT h x :=
  V_run hv hT h.2 x.1 (ret (rot hv hT) (Cn v) x) (fun _ h1 h2 => ret_min h1 h2) (ret_pos x)

theorem toW_inj (hc : ∀ b, ∃ a, b ≠ a ∧ ⟪v b, v a⟫ = 1 / 2) : Function.Injective (toW hv hT) := by
  rw [injective_iff_map_eq_zero]
  intro h h0
  apply Subtype.ext
  funext ⟨f, hf⟩
  have h0 : ∀ x : CD v T, h.1 ⟨_, fc_mem hv hT x⟩ = 0 := fun x => congrFun h0 x
  obtain ⟨b, hb⟩ := card_pos.1 (by rw [T.card_face f hf]; norm_num : 0 < f.card)
  obtain ⟨a, ha, hab⟩ := exists_mem_ne (by rw [T.card_face f hf]; norm_num) b
  obtain ⟨c, -, -, rfl⟩ := T.face_eq_of_mem hf hb ha hab
  have key : ∀ a c, Ori v T b a c → ∀ m, h.1 ⟨{b, a, c}, m⟩ = 0 := by
    intro a c o m
    obtain ⟨x, j, hj, e⟩ := exists_back (hits hv hT hc ⟨(b, a), o.1.adj⟩)
    have e1 : (⟨{b, a, c}, m⟩ : T.faces) = ⟨_, fc_mem hv hT ⟨(b, a), o.1.adj⟩⟩ :=
      Subtype.ext (fc_eq hv hT o).symm
    rw [e1, ← e]
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · exact h0 x
    · rw [h.2 _ (ret_min j0 hj), V_run hv hT h.2 x.1 j (fun i h1 h2 => ret_min h1 (h2.trans hj)) j0]
      exact h0 x
  rcases ori_or hv hT hf with o | o
  · exact key a c o hf
  · have e : (⟨{b, a, c}, hf⟩ : T.faces) = ⟨{b, c, a}, o.1⟩ :=
      Subtype.ext (congrArg (insert b) (pair_comm a c))
    rw [e]; exact key c a o o.1

/-! ### Six long edges -/
theorem long_dart (d : Dart T) : ({d.1.1, d.1.2} : Finset (Fin 12)) ∈ longEdges v T ↔ ¬ Cn v d := by
  obtain ⟨⟨b, a⟩, h⟩ := d
  have hne := h.1
  unfold longEdges longSides Cn
  simp only [mem_biUnion, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨f, hf, ⟨-, -⟩, x, y, e, hxy, hn⟩ hd
    refine hn ⟨hxy, ?_⟩
    have h1 : x ∈ ({b, a} : Finset (Fin 12)) := by rw [e]; simp
    have h2 : y ∈ ({b, a} : Finset (Fin 12)) := by rw [e]; simp
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hxy
    · exact hd
    · rw [real_inner_comm]; exact hd
    · exact absurd rfl hxy
  · intro hd
    obtain ⟨-, f, hf, hb, ha⟩ := h
    exact ⟨f, hf, ⟨by intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption,
      card_pair hne⟩, b, a, rfl, hne, fun hc => hd hc.2⟩

theorem long_rep {e : Finset (Fin 12)} (he : e ∈ longEdges v T) :
    ∃ d : Dart T, ({d.1.1, d.1.2} : Finset (Fin 12)) = e := by
  unfold longEdges longSides at he
  simp only [mem_biUnion, mem_filter, mem_powersetCard] at he
  obtain ⟨f, hf, ⟨hs, -⟩, x, y, rfl, hxy, -⟩ := he
  exact ⟨⟨(x, y), hxy, f, hf, hs (by simp), hs (by simp)⟩, rfl⟩

theorem dart_pair {d d' : Dart T} (h : ({d.1.1, d.1.2} : Finset (Fin 12)) = {d'.1.1, d'.1.2}) :
    d = d' ∨ d = flip T d' := by
  obtain ⟨⟨b, a⟩, h1⟩ := d
  obtain ⟨⟨b', a'⟩, h2⟩ := d'
  have m1 : b ∈ ({b', a'} : Finset (Fin 12)) := by rw [← h]; simp
  have m2 : a ∈ ({b', a'} : Finset (Fin 12)) := by rw [← h]; simp
  simp only [mem_insert, mem_singleton] at m1 m2
  have := h1.1
  rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
  · exact absurd rfl this
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd rfl this

open Classical in
theorem card_long : (univ.filter fun d : Dart T => ¬ Cn v d).card = 2 * (longEdges v T).card := by
  rw [card_eq_sum_card_fiberwise (f := fun d : Dart T => ({d.1.1, d.1.2} : Finset (Fin 12)))
    (t := longEdges v T) (fun d hd => (long_dart d).2 (mem_filter.1 hd).2)]
  rw [sum_const_nat (m := 2), mul_comm]
  intro e he
  obtain ⟨d, rfl⟩ := long_rep he
  have hd := (long_dart d).1 he
  rw [card_eq_two]
  refine ⟨d, flip T d, fun h => d.2.1 (congrArg (fun d => d.1.1) h), ?_⟩
  ext d'
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, h⟩; exact dart_pair h
  · rintro (rfl | rfl)
    · exact ⟨hd, rfl⟩
    · exact ⟨fun h => hd (flip_cn (d := flip T d) h), pair_comm _ _⟩

theorem card_dart : Fintype.card (Dart T) = 60 := by
  classical
  have h := T.sum_deg
  have : Fintype.card (Dart T) = ∑ b, T.deg b := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun d : Dart T => d.1.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun b _ => ?_
    rw [SphereTri.deg_eq_nb, SphereTri.nb]
    refine card_bij (fun d _ => d.1.2) ?_ ?_ ?_
    · rintro ⟨⟨x, a⟩, h⟩ hd
      simp only [mem_filter, mem_univ, true_and] at hd ⊢; subst hd; exact h
    · rintro ⟨⟨x, a⟩, h⟩ hd ⟨⟨x', a'⟩, h'⟩ hd' e
      simp only [mem_filter, mem_univ, true_and] at hd hd' e
      subst hd; subst hd'; subst e; rfl
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      exact ⟨⟨(b, a), ha⟩, by simp, rfl⟩
  omega

variable (h6 : (longEdges v T).card = 6)
include h6
theorem card_contacts : Fintype.card (CD v T) = 48 := by
  classical
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Dart T))) (Cn v)
  have h2 := card_long (v := v) (T := T)
  rw [card_univ, card_dart] at h1
  have : Fintype.card (CD v T) = (univ.filter (Cn (T := T) v)).card := Fintype.card_subtype _
  omega

include hv hT in
theorem card_at (hF : ShellFour) (b : Fin 12) : (univ.filter fun x : CD v T => x.1.1.1 = b).card = 4 := by
  classical
  have le : ∀ b, (univ.filter fun x : CD v T => x.1.1.1 = b).card ≤ 4 := by
    intro b
    refine le_trans (card_le_card_of_injOn (fun x => x.1.1.2) ?_ ?_) (hF v hv b)
    · rintro ⟨⟨⟨x, a⟩, h⟩, c⟩ hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      subst hx; exact ⟨h.1.symm, c⟩
    · rintro ⟨⟨⟨x, a⟩, h⟩, c⟩ hx ⟨⟨⟨x', a'⟩, h'⟩, c'⟩ hx' e
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx' e
      subst hx; subst hx'; subst e; rfl
  have s : ∑ b, (univ.filter fun x : CD v T => x.1.1.1 = b).card = 48 := by
    rw [← card_contacts h6, ← card_univ, card_eq_sum_card_fiberwise (f := fun x : CD v T => x.1.1.1)
      (t := univ) (fun _ _ => mem_univ _)]
  by_contra hne
  have := sum_lt_sum (fun b _ => le b) ⟨b, mem_univ b, lt_of_le_of_ne (le b) hne⟩
  rw [s] at this; simp at this

include hv hT in
theorem has_contact (hF : ShellFour) (b : Fin 12) : ∃ a, b ≠ a ∧ ⟪v b, v a⟫ = 1 / 2 := by
  obtain ⟨x, hx⟩ := card_pos.1 (by rw [card_at hv hT h6 hF b]; norm_num :
    0 < (univ.filter fun x : CD v T => x.1.1.1 = b).card)
  obtain ⟨⟨⟨y, a⟩, h⟩, c⟩ := x
  simp only [mem_filter, mem_univ, true_and] at hx
  subst hx; exact ⟨a, h.1, c⟩

/-- "their total number `f` is at least 14" -/
theorem walks_ge (hF : ShellFour) : 14 ≤ Fintype.card (Orb (step hv hT)) := by
  classical
  refine le_trans ?_ (card_orb_ge (toW hv hT) (toW_inj hv hT (has_contact hv hT h6 hF)) (toW_step hv hT))
  choose r hr using fun e : longEdges v T => long_rep e.2
  let L : (T.faces → ℝ) →ₗ[ℝ] (longEdges v T → ℝ) :=
    { toFun := fun h e => h ⟨_, fc_mem hv hT (r e)⟩ - h ⟨_, fc_mem hv hT (flip T (r e))⟩
      map_add' := fun a b => by funext e; simp only [Pi.add_apply]; ring
      map_smul' := fun c a => by funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hL : LinearMap.ker L ≤ V hv hT := by
    intro h hh d hd
    have := congrFun (LinearMap.mem_ker.1 hh) ⟨_, (long_dart d).2 hd⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero] at this
    rcases dart_pair (hr ⟨_, (long_dart d).2 hd⟩).symm with e | e
    · rw [← e] at this; exact this
    · have e' : r ⟨_, (long_dart d).2 hd⟩ = flip T d := by
        conv_rhs => rw [e]
        rfl
      rw [e'] at this; exact this.symm
  have h1 := Submodule.finrank_mono hL
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 := (LinearMap.range L).finrank_le
  have h4 := T.card_faces
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2 h3
  omega
end KeplerHand.Shell.W
