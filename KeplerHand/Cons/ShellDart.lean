module

public import KeplerHand.Cons.ShellReturn
public import KeplerHand.Cons.ShellTurn
public import KeplerHand.Contracts.ShellRegions
public import KeplerHand.Ch4A.Link

/-! Section 24, "Six long edges": the triangulation as a rotation of oriented edges.
`Ori v T b a c`: `a b c` is a triangle of `T` and `c` lies on the side of `b × a`. A dart `(b, a)` is an
edge of `T` with the end `b` chosen; `rot` turns it about `b` to the next edge.
* `ori_unique`: an edge has one triangle on each side.
* `ang`, `ang_sum`: the angle between an edge and the next one; the angles at a point add to `2π`.
* `gap`, `gap_turn`, `gap_sum`: the gaps between successive contacts. -/

@[expose] public section

open Finset Real
open scoped RealInnerProductSpace
namespace KeplerHand.Shell.W

variable {v : Fin 12 → V3} {T : SphereTri 12}

/-- the triangle `a b c` with `c` on the side of `b × a` -/
def Ori (v : Fin 12 → V3) (T : SphereTri 12) (b a c : Fin 12) : Prop :=
  T.Tri b a c ∧ 0 < ⟪v c, cr (v b) (v a)⟫

theorem cr_rot (a b c : V3) : ⟪a, cr c b⟫ = ⟪c, cr b a⟫ := by simp only [inner3, cr]; simp; ring
theorem cr_anti (a b c : V3) : ⟪a, cr b c⟫ = -⟪c, cr b a⟫ := by simp only [inner3, cr]; simp; ring
theorem side_id (a b c w : V3) : ⟪w, c⟫ * ⟪cr b a, cr b a⟫ = ⟪w, cr b a⟫ * ⟪c, cr b a⟫ +
    (⟪c, a⟫ * ⟪b, b⟫ - ⟪c, b⟫ * ⟪a, b⟫) * ⟪w, a⟫ + (⟪c, b⟫ * ⟪a, a⟫ - ⟪c, a⟫ * ⟪a, b⟫) * ⟪w, b⟫ := by
  simp only [inner3, cr]; simp; ring

theorem Ori.rot {b a c : Fin 12} (h : Ori v T b a c) : Ori v T c b a :=
  ⟨h.1.rot.rot, by rw [cr_rot]; exact h.2⟩

theorem self_one (hv : IsShell v) (i : Fin 12) : ⟪v i, v i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hv.unit]; norm_num

/-- a triangle is oriented one way or the other -/
theorem ori_or (hv : IsShell v) (hT : IsShellTri v T) {b a c : Fin 12} (h : T.Tri b a c) :
    Ori v T b a c ∨ Ori v T b c a := by
  have g := hT.gram_pos _ _ _ h
  have t := triple_sq (v a) (v b) (v c)
  rw [self_one hv, self_one hv, self_one hv] at t
  have : 0 < ⟪v c, cr (v b) (v a)⟫ ^ 2 := by
    rw [t]; unfold gramD at g
    rw [real_inner_comm (v b) (v c), real_inner_comm (v a) (v b)] at g
    linarith
  rcases lt_or_gt_of_ne (pow_ne_zero_iff two_ne_zero |>.1 this.ne') with h' | h'
  · right; exact ⟨h.swap, by rw [cr_anti]; linarith⟩
  · left; exact ⟨h, h'⟩

/-- the two triangles on an edge lie on different sides -/
theorem ori_two (hv : IsShell v) (hT : IsShellTri v T) {b a c d : Fin 12} (hcd : c ≠ d) (hc : T.Tri b a c)
    (hd : T.Tri b a d) : ⟪v c, cr (v b) (v a)⟫ * ⟪v d, cr (v b) (v a)⟫ < 0 := by
  obtain ⟨w, w1, w2, w3, w4⟩ := hT.opposite b a c d hcd hc hd
  have e1 := side_id (v a) (v b) (v c) w
  have e2 := side_id (v a) (v b) (v d) w
  rw [w1, w2, mul_zero, mul_zero, add_zero, add_zero] at e1 e2
  have n0 : 0 ≤ ⟪cr (v b) (v a), cr (v b) (v a)⟫ := real_inner_self_nonneg
  rcases n0.eq_or_lt with h | h
  · exfalso
    have z : cr (v b) (v a) = 0 := inner_self_eq_zero.1 h.symm
    rcases ori_or hv hT hc with o | o
    · have := o.2; rw [z, inner_zero_right] at this; exact lt_irrefl _ this
    · have := o.2; rw [cr_anti, z, inner_zero_right] at this; simp at this
  · have p := mul_neg_of_neg_of_pos w3 h
    have q := mul_pos w4 h
    rw [e1] at p; rw [e2] at q
    rcases lt_trichotomy ⟪w, cr (v b) (v a)⟫ 0 with s | s | s
    · have := pos_of_mul_neg_right p s.le
      have := neg_of_mul_pos_right q s.le
      nlinarith
    · rw [s] at p; simp at p
    · have := neg_of_mul_neg_right p s.le
      have := pos_of_mul_pos_right q s.le
      nlinarith

theorem ori_exists (hv : IsShell v) (hT : IsShellTri v T) {b a : Fin 12} (h : T.Adj b a) :
    ∃ c, Ori v T b a c := by
  obtain ⟨c, hc⟩ := h.tri
  obtain ⟨d, hdc, hd, -⟩ := hc.other
  have := ori_two hv hT hdc.symm hc hd
  rcases lt_trichotomy ⟪v c, cr (v b) (v a)⟫ 0 with s | s | s
  · exact ⟨d, hd, by nlinarith⟩
  · rw [s] at this; simp at this
  · exact ⟨c, hc, s⟩
theorem ori_unique (hv : IsShell v) (hT : IsShellTri v T) {b a c d : Fin 12} (h : Ori v T b a c) (h' : Ori v T b a d) :
    c = d := by
  by_contra hne
  have := ori_two hv hT hne h.1 h'.1
  nlinarith [h.2, h'.2]

/-- the edges of `T`, with one end (the first entry) chosen -/
abbrev Dart (T : SphereTri 12) : Type := {d : Fin 12 × Fin 12 // T.Adj d.1 d.2}
noncomputable instance : Fintype (Dart T) := by classical exact Fintype.ofFinite _

/-- the end of the next edge -/
noncomputable def third (hv : IsShell v) (hT : IsShellTri v T) (d : Dart T) : Fin 12 :=
  (ori_exists hv hT d.2).choose
theorem third_ori (hv : IsShell v) (hT : IsShellTri v T) (d : Dart T) :
    Ori v T d.1.1 d.1.2 (third hv hT d) := (ori_exists hv hT d.2).choose_spec

/-- the rotation: the next edge at the same end, in the sense of `b × a` -/
noncomputable def rot (hv : IsShell v) (hT : IsShellTri v T) : Equiv.Perm (Dart T) :=
  Equiv.ofBijective (fun d => ⟨(d.1.1, third hv hT d), (third_ori hv hT d).1.swap.adj⟩) <| by
    refine Finite.injective_iff_bijective.1 ?_
    rintro ⟨⟨b, a⟩, h⟩ ⟨⟨b', a'⟩, h'⟩ e
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    have o := third_ori hv hT ⟨(b, a), h⟩
    have o' := third_ori hv hT ⟨(b, a'), h'⟩
    rw [← e] at o'
    have := ori_unique hv hT o.rot o'.rot
    simp only at this; subst this; rfl

variable (hv : IsShell v) (hT : IsShellTri v T)
theorem rot_fst (d : Dart T) : (rot hv hT d).1.1 = d.1.1 := rfl
theorem rot_ori (d : Dart T) : Ori v T d.1.1 d.1.2 (rot hv hT d).1.2 := third_ori hv hT d
theorem rot_pow_fst (n : ℕ) (d : Dart T) : (((rot hv hT) ^ n) d).1.1 = d.1.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, rot_fst, ih]

/-- the angle between an edge and the next one -/
noncomputable def ang1 (d : Dart T) : ℝ :=
  angX ⟪v d.1.1, v d.1.2⟫ ⟪v d.1.1, v (rot hv hT d).1.2⟫ ⟪v d.1.2, v (rot hv hT d).1.2⟫
theorem ang1_turn (d : Dart T) : Turn (v d.1.1) (v d.1.2) (ang1 hv hT d) (v (rot hv hT d).1.2) ∧
    0 < ang1 hv hT d ∧ ang1 hv hT d < π :=
  turn_ang (self_one hv _) (self_one hv _) (self_one hv _) (rot_ori hv hT d).2

theorem angX_swap (x y z : ℝ) : angX x y z = angX y x z := by
  unfold angX; rw [mul_comm y x, mul_comm (1 - y ^ 2)]

theorem angFace_ori {b a c : Fin 12} (h : T.Tri b a c) :
    angFace v b {b, a, c} = angX ⟪v b, v a⟫ ⟪v b, v c⟫ ⟪v a, v c⟫ := by
  obtain ⟨h1, h2, h3⟩ := h.ne
  have e : ({b, a, c} : Finset (Fin 12)).erase b = {a, c} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      exacts [⟨h1.symm, by tauto⟩, ⟨h3.symm, by tauto⟩]
  have e1 : ({a, c} : Finset (Fin 12)).erase a = {c} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro rfl; exact ⟨h2.symm, by tauto⟩
  have e2 : ({a, c} : Finset (Fin 12)).erase c = {a} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro rfl; exact ⟨h2, by tauto⟩
  unfold angFace
  rw [e, sum_pair h2, e1, e2, sum_singleton, sum_singleton, angX_swap ⟪v b, v c⟫, real_inner_comm (v a) (v c)]
  ring

/-- the angles at a point add to `2π` -/
theorem ang_sum (b : Fin 12) : ∑ d : Dart T with d.1.1 = b, ang1 hv hT d = 2 * π := by
  rw [← hT.angle_sum b]
  refine sum_bij (fun d _ => {d.1.1, d.1.2, (rot hv hT d).1.2}) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    exact mem_filter.2 ⟨(rot_ori hv hT d).1, by simp [hd]⟩
  · intro d hd d' hd' e
    simp only [mem_filter, mem_univ, true_and] at hd hd'
    have o := rot_ori hv hT d
    have o' := rot_ori hv hT d'
    generalize (rot hv hT d).1.2 = c at *
    generalize (rot hv hT d').1.2 = c' at *
    obtain ⟨⟨x, a⟩, h⟩ := d
    obtain ⟨⟨x', a'⟩, h'⟩ := d'
    simp only at hd hd' e o o'
    subst hd; subst hd'
    have n := o.1.ne
    have m : a' ∈ ({x', a, c} : Finset (Fin 12)) := by rw [e]; simp
    have m' : c' ∈ ({x', a, c} : Finset (Fin 12)) := by rw [e]; simp
    have n' := o'.1.ne
    simp only [mem_insert, mem_singleton] at m m'
    rcases m with m | m | m
    · exact absurd m.symm n'.1
    · subst m; rfl
    · rcases m' with m' | m' | m'
      · exact absurd m'.symm n'.2.2
      · exfalso; subst m; subst m'
        have := o'.2; rw [cr_anti] at this; linarith [o.2]
      · exact absurd (m.trans m'.symm) n'.2.1
  · intro f hf
    obtain ⟨hf, hb⟩ := mem_filter.1 hf
    obtain ⟨a, ha, hab⟩ := exists_mem_ne (by rw [T.card_face f hf]; norm_num) b
    obtain ⟨c, -, -, rfl⟩ := T.face_eq_of_mem hf hb ha hab
    have key : ∀ a c, Ori v T b a c → ∃ d : Dart T, ∃ _ : d ∈ univ.filter fun d : Dart T => d.1.1 = b,
        ({d.1.1, d.1.2, (rot hv hT d).1.2} : Finset (Fin 12)) = {b, a, c} := by
      intro a c o
      refine ⟨⟨(b, a), o.1.adj⟩, by simp, ?_⟩
      rw [ori_unique hv hT (rot_ori hv hT ⟨(b, a), o.1.adj⟩) o]
    rcases ori_or hv hT hf with o | o
    · exact key a c o
    · obtain ⟨d, h1, h2⟩ := key c a o
      exact ⟨d, h1, by rw [h2, pair_comm]⟩
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    subst hd
    exact (angFace_ori (rot_ori hv hT d).1).symm

/-! ### The gaps between successive contacts -/

theorem side_rh {a b c : V3} (h : 0 < ⟪c, cr b a⟫) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hc : ⟪c, c⟫ = 1) : 0 < rh b a ∧ 0 < rh b c := by
  have e := (turn_ang ha hb hc h).1.2
  rw [e] at h
  constructor <;> refine lt_of_le_of_ne (sqrt_nonneg _) fun z => ?_ <;>
    · change 0 = rh _ _ at z
      rw [← z] at h; simp at h

include hv hT in
theorem dart_rh (d : Dart T) : 0 < rh (v d.1.1) (v d.1.2) :=
  (side_rh (rot_ori hv hT d).2 (self_one hv _) (self_one hv _) (self_one hv _)).1

theorem pow_turn (d : Dart T) (n : ℕ) : Turn (v d.1.1) (v d.1.2)
    (∑ j ∈ range n, ang1 hv hT ((rot hv hT ^ j) d)) (v ((rot hv hT ^ n) d).1.2) := by
  induction n with
  | zero => simpa using turn_zero (self_one hv _) (self_one hv _)
  | succ n ih =>
    rw [sum_range_succ, pow_succ', Equiv.Perm.mul_apply]
    have h := (ang1_turn hv hT ((rot hv hT ^ n) d)).1
    have r := dart_rh hv hT ((rot hv hT ^ n) d)
    rw [rot_pow_fst] at h r
    exact ih.add (self_one hv _) (self_one hv _) r h

/-- the edge is a contact -/
def Cn (v : Fin 12 → V3) (d : Dart T) : Prop := ⟪v d.1.1, v d.1.2⟫ = 1 / 2
/-- the contacts, with one end chosen -/
abbrev CD (v : Fin 12 → V3) (T : SphereTri 12) : Type := {d : Dart T // Cn v d}
noncomputable instance : Fintype (CD v T) := by classical exact Fintype.ofFinite _

/-- the next contact at the same point -/
noncomputable def nx : Equiv.Perm (CD v T) := nxt (rot hv hT) (Cn v)
/-- the gap between a contact and the next -/
noncomputable def gap (x : CD v T) : ℝ :=
  ∑ j ∈ range (ret (rot hv hT) (Cn v) x), ang1 hv hT ((rot hv hT ^ j) x)

theorem nx_fst (x : CD v T) : (nx hv hT x).1.1.1 = x.1.1.1 := by
  unfold nx; rw [nxt_val, rot_pow_fst]
theorem gap_turn (x : CD v T) :
    Turn (v x.1.1.1) (v x.1.1.2) (gap hv hT x) (v (nx hv hT x).1.1.2) := by
  unfold nx gap; rw [nxt_val]; exact pow_turn hv hT x _
theorem gap_pos (x : CD v T) : 0 < gap hv hT x :=
  sum_pos (fun j _ => (ang1_turn hv hT _).2.1) ⟨0, by simpa using ret_pos x⟩

/-- Every edge at a point with a contact is followed by a contact. -/
theorem hits (hc : ∀ b, ∃ a, b ≠ a ∧ ⟪v b, v a⟫ = 1 / 2) (d : Dart T) :
    ∃ n, Cn v ((rot hv hT ^ n) d) := by
  classical
  obtain ⟨⟨b, a⟩, h⟩ := d
  let P : Fin 12 → Prop := fun a => ∀ h : T.Adj b a, ∃ n, Cn v ((rot hv hT ^ n) ⟨(b, a), h⟩)
  have step : ∀ x y, Ori v T b x y → (P x ↔ P y) := by
    intro x y o
    have e : rot hv hT ⟨(b, x), o.1.adj⟩ = ⟨(b, y), o.1.swap.adj⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl (ori_unique hv hT (rot_ori hv hT ⟨(b, x), o.1.adj⟩) o)
    constructor
    · intro p _
      obtain ⟨n, hn⟩ := p o.1.adj
      refine ⟨n + (orderOf (rot hv hT) - 1), ?_⟩
      rw [← e, ← Equiv.Perm.mul_apply, ← pow_succ, add_assoc,
        Nat.sub_add_cancel (orderOf_pos _), pow_add, pow_orderOf_eq_one, mul_one]
      exact hn
    · intro p _
      obtain ⟨n, hn⟩ := p o.1.swap.adj
      exact ⟨n + 1, by rw [pow_succ, Equiv.Perm.mul_apply, e]; exact hn⟩
  have tri : ∀ x y, T.Tri b x y → (P x ↔ P y) := fun x y t => by
    rcases ori_or hv hT t with o | o
    · exact step x y o
    · exact (step y x o).symm
  let G := univ.filter fun f : Finset (Fin 12) => ∀ a ∈ f, a ≠ b → P a
  have mk : ∀ f ∈ T.faces, b ∈ f → ∀ x ∈ f, x ≠ b → P x → f ∈ G := by
    intro f hf hb x hx hxb p
    obtain ⟨y, h1, h2, rfl⟩ := T.face_eq_of_mem hf hb hx hxb
    refine mem_filter.2 ⟨mem_univ _, fun z hz hzb => ?_⟩
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact absurd rfl hzb
    · exact p
    · exact (tri x z hf).1 p
  obtain ⟨a₀, h0, h1⟩ := hc b
  have adj0 := hT.contact_edge b a₀ h0 h1
  obtain ⟨_, f₀, hf0, hb0, ha0⟩ := adj0
  have G0 : f₀ ∈ G := mk f₀ hf0 hb0 a₀ ha0 h0.symm fun _ => ⟨0, h1⟩
  have all := T.faces_at_mem (G := G) (v := b) (fun f hf a ha hab hb g hg hbg hag =>
    mk g hg hbg a hag hab ((mem_filter.1 hf).2 a ha hab)) G0 hf0 hb0
  obtain ⟨hne, f, hf, hb, ha⟩ := id h
  exact (mem_filter.1 (all f hf hb)).2 a ha (Ne.symm hne) h

/-- The gaps at a point add to `2π`. -/
theorem gap_sum (hc : ∀ b, ∃ a, b ≠ a ∧ ⟪v b, v a⟫ = 1 / 2) (b : Fin 12) :
    ∑ x : CD v T with x.1.1.1 = b, gap hv hT x = 2 * π := by
  rw [← ang_sum hv hT b, sum_filter, sum_filter, ← sum_ret (hits hv hT hc)]
  refine sum_congr rfl fun x _ => ?_
  simp only [rot_pow_fst]
  split_ifs
  · rfl
  · simp

/-- In the interior of a gap no contact occurs, and the ends turn as they should: from the edge
`rot ^ j` to the next contact the angle is the rest of the gap. -/
theorem gap_rest (x : CD v T) {j : ℕ} (hj : j < ret (rot hv hT) (Cn v) x) : ∃ ψ, 0 < ψ ∧ ψ ≤ gap hv hT x ∧
    Turn (v x.1.1.1) (v ((rot hv hT ^ j) x).1.2) ψ (v (nx hv hT x).1.1.2) := by
  have h := pow_turn hv hT ((rot hv hT ^ j) x) (ret (rot hv hT) (Cn v) x - j)
  rw [rot_pow_fst] at h
  simp only [← Equiv.Perm.mul_apply, ← pow_add] at h
  rw [Nat.sub_add_cancel hj.le] at h
  refine ⟨_, ?_, ?_, h⟩
  · exact sum_pos (fun j _ => (ang1_turn hv hT _).2.1) ⟨0, by simpa using hj⟩
  · unfold gap
    rw [← Finset.sum_range_add_sum_Ico _ hj.le, sum_Ico_eq_sum_range]
    simp only [add_comm j]
    exact le_add_of_nonneg_left (sum_nonneg fun j _ => (ang1_turn hv hT _).2.1.le)
end KeplerHand.Shell.W
