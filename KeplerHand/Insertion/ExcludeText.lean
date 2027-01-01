module

public import KeplerHand.Insertion.Exclude
public import KeplerHand.Insertion.Marked

/-! Chapter 7, section 1: the summation that excludes the insertion, as printed.

`t` is the inserted vertex `T`, `P` its three neighbors, `M` the three marked vertices `F`. Labels, weights,
coefficients, prices and transfers are given by `t`, `P`, `M` alone. The counts of triangles at a vertex come from
`Base.marked`, `Base.one_base` and `Base.at_six`. No list of faces is used.
* `Marks`: what the summation uses. `kinds`: a face is a base face at `T`, an exterior base face, or ordinary.
* `price_T`, `price_P`, `price_F`, `price_L`: the prices in `M_i`, `3(.916)`, `2(1.06+.925+.763)`,
  `2.50+4(.536)`, `5(.763)`. `transfers`: opposite transfers cancel.
* `insertion_impossible`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ins.Text
open Ch2 Lab Classical

variable {T : SphereTri 13} {p : Fin 13 → V3} {t : Fin 13} {P M : Finset (Fin 13)}

/-- The inserted vertex, its neighbors `P` and the marked vertices `M`. -/
structure Marks (T : SphereTri 13) (t : Fin 13) (P M : Finset (Fin 13)) : Prop where
  nbr : ∀ v, T.Adj t v → v ∈ P
  tP : t ∉ P
  tM : t ∉ M
  dis : ∀ v ∈ P, v ∉ M
  opp : ∀ i j k, T.Tri i j k → j ∈ P → k ∈ P → i = t ∨ i ∈ M
  apart : ∀ u ∈ M, ∀ v ∈ M, ¬ T.Adj u v

/-- marked vertices are `F`, all others `L` -/
noncomputable def lb (M : Finset (Fin 13)) (v : Fin 13) : Lab := if v ∈ M then F else L
/-- the weights, with `W_T = .26 + .87 u` -/
noncomputable def wT (t : Fin 13) (M : Finset (Fin 13)) (v : Fin 13) (u : ℝ) : ℝ :=
  if v = t then 0.26 + 0.87 * u else W (lb M v) u
/-- a face with two vertices in the old triangle -/
def IsBaseF (P f : Finset (Fin 13)) : Prop := 2 ≤ (f ∩ P).card
/-- the prices (I1) on the base faces, those of Chapter 2 elsewhere -/
noncomputable def prT (t : Fin 13) (P M : Finset (Fin 13)) (v : Fin 13) (f : Finset (Fin 13)) : ℝ :=
  if t ∈ f then (if v = t then 0.916 else 1.06)
  else if IsBaseF P f then (if v ∈ M then 2.50 else 0.925) else facePrice (lb M) v f
/-- `+D_e` at `T`, `-D_e` at the marked vertex -/
noncomputable def trT (p : Fin 13 → V3) (t : Fin 13) (P M : Finset (Fin 13)) (v : Fin 13)
    (f : Finset (Fin 13)) : ℝ :=
  if t ∈ f then (if v = t then pairD p v f else 0)
  else if IsBaseF P f then (if v ∈ M then -pairD p v f else 0) else 0
/-- the edge coefficients: zero at `T`, `C` on a base, those of (3) elsewhere -/
noncomputable def cT (p : Fin 13 → V3) (t : Fin 13) (P M : Finset (Fin 13)) (a b : Fin 13) : ℝ :=
  if a = t ∨ b = t then 0
  else if a ∈ P ∧ b ∈ P then max (insC (lift p a) (lift p b) (dot p a b)) 0
  else Cedge (lb M a) (lb M b) (lift p a) (lift p b) (dot p a b)

theorem cT_nonneg (a b) : 0 ≤ cT p t P M a b := by
  unfold cT; split_ifs
  exacts [le_rfl, le_max_right _ _, le_max_right _ _]
theorem cT_symm (a b) : cT p t P M a b = cT p t P M b a := by
  unfold cT
  simp only [Cedge_symm (lb M a), dot_symm p a b, or_comm (a := a = t), and_comm (a := a ∈ P), insC,
    add_comm (lift p a)]

/-- the score of a face -/
noncomputable def qT (p : Fin 13 → V3) (t : Fin 13) (P M : Finset (Fin 13)) (i j k : Fin 13) : ℝ :=
  (wT t M i (lift p i) * (angAt p i j k - Astar)
      + (prT t P M i {i, j, k} * lift p i + trT p t P M i {i, j, k}) - cT p t P M j k * sgnAt p i j k)
    + (wT t M j (lift p j) * (angAt p j k i - Astar)
      + (prT t P M j {i, j, k} * lift p j + trT p t P M j {i, j, k}) - cT p t P M k i * sgnAt p j k i)
    + (wT t M k (lift p k) * (angAt p k i j - Astar)
      + (prT t P M k {i, j, k} * lift p k + trT p t P M k {i, j, k}) - cT p t P M i j * sgnAt p k i j)
theorem qT_rot (i j k : Fin 13) : qT p t P M i j k = qT p t P M j k i := by
  unfold qT; rw [← rot1 i j k]; ring

theorem isBase_of {i j k : Fin 13} (hj : j ∈ P) (hk : k ∈ P) (h : j ≠ k) : IsBaseF P {i, j, k} := by
  unfold IsBaseF
  rw [← Finset.card_pair h]
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [*]
theorem two_of_base {i j k : Fin 13} (h : IsBaseF P {i, j, k}) :
    (i ∈ P ∧ j ∈ P) ∨ (j ∈ P ∧ k ∈ P) ∨ (k ∈ P ∧ i ∈ P) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (h : 1 < _)
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
  obtain ⟨rfl | rfl | rfl, h1⟩ := hx <;> obtain ⟨rfl | rfl | rfl, h2⟩ := hy <;> tauto

/-- an ordinary face -/
def Ord (t : Fin 13) (P : Finset (Fin 13)) (i j k : Fin 13) : Prop :=
  i ≠ t ∧ j ≠ t ∧ k ≠ t ∧ ¬ (i ∈ P ∧ j ∈ P) ∧ ¬ (j ∈ P ∧ k ∈ P) ∧ ¬ (k ∈ P ∧ i ∈ P)

/-- the three kinds of faces, up to rotation -/
theorem kinds (H : Marks T t P M) {i j k : Fin 13} (h : T.Tri i j k) :
    ((i = t ∧ j ∈ P ∧ k ∈ P) ∨ (j = t ∧ k ∈ P ∧ i ∈ P) ∨ (k = t ∧ i ∈ P ∧ j ∈ P)) ∨
    ((i ∈ M ∧ j ∈ P ∧ k ∈ P) ∨ (j ∈ M ∧ k ∈ P ∧ i ∈ P) ∨ (k ∈ M ∧ i ∈ P ∧ j ∈ P)) ∨ Ord t P i j k := by
  have key : ∀ {i j k}, T.Tri i j k → i = t → j ∈ P ∧ k ∈ P := by
    rintro i j k h rfl; exact ⟨H.nbr _ h.adj, H.nbr _ h.swap.adj⟩
  by_cases h1 : i = t
  · exact .inl (.inl ⟨h1, key h h1⟩)
  by_cases h2 : j = t
  · exact .inl (.inr (.inl ⟨h2, key h.rot h2⟩))
  by_cases h3 : k = t
  · exact .inl (.inr (.inr ⟨h3, key h.rot.rot h3⟩))
  by_cases a1 : j ∈ P ∧ k ∈ P
  · exact .inr (.inl (.inl ⟨(H.opp i j k h a1.1 a1.2).resolve_left h1, a1⟩))
  by_cases a2 : k ∈ P ∧ i ∈ P
  · exact .inr (.inl (.inr (.inl ⟨(H.opp j k i h.rot a2.1 a2.2).resolve_left h2, a2⟩)))
  by_cases a3 : i ∈ P ∧ j ∈ P
  · exact .inr (.inl (.inr (.inr ⟨(H.opp k i j h.rot.rot a3.1 a3.2).resolve_left h3, a3⟩)))
  exact .inr (.inr ⟨h1, h2, h3, a3, a1, a2⟩)

theorem allowed (H : Marks T t P M) {i j k : Fin 13} (h : T.Tri i j k) :
    Allowed (lb M i) (lb M j) (lb M k) := by
  have h1 : ¬ (i ∈ M ∧ j ∈ M) := fun e => H.apart i e.1 j e.2 h.adj
  have h2 : ¬ (j ∈ M ∧ k ∈ M) := fun e => H.apart j e.1 k e.2 h.rot.adj
  have h3 : ¬ (k ∈ M ∧ i ∈ M) := fun e => H.apart k e.1 i e.2 h.rot.rot.adj
  unfold lb Allowed
  by_cases a : i ∈ M <;> by_cases b : j ∈ M <;> by_cases c : k ∈ M <;> simp_all

/-! ### The estimate on each face -/

theorem face_T (H : Marks T t P M) (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) {y z : Fin 13}
    (hf : T.Tri t y z) (hy : y ∈ P) (hz : z ∈ P) (h0 : 0 < dot p z t) (h1 : 0 < dot p t y)
    (h2 : 2 * π - 4 * 1.174 ≤ angAt p t y z) (ht : dot p y z < 0.39) : 0 ≤ qT p t P M t y z := by
  obtain ⟨ij, jk, ik⟩ := hf.ne
  have hF := insFace_of hp hT hU ij jk ik hf ht
  have key := interiorFace _ _ _ _ _ _ hF h0 h1 h2
  have ly : lb M y = L := by simp [lb, H.dis y hy]
  have lz : lb M z = L := by simp [lb, H.dis z hz]
  have hC := insC_pos hF.b0 hF.c0 (by linarith [hF.t_lo]) ht
  have m0 : t ∈ ({t, y, z} : Finset (Fin 13)) := by simp
  unfold insScoreIn at key
  unfold qT prT trT cT wT
  simp only [hy, hz, ij.symm, ik.symm, ly, lz, m0, ite_true, ite_false, or_true, or_false, and_true,
    max_eq_left hC, pairD_eq p ij ik jk, W, wt, sl]
  unfold angAt sgnAt
  linarith

theorem face_F (H : Marks T t P M) (hext : ExteriorFace) (hp : IsLocal p) (hT : IsHullTri p T)
    (hU : U p ≤ 0.26) {x y z : Fin 13} (hf : T.Tri x y z) (hx : x ∈ M) (hy : y ∈ P) (hz : z ∈ P)
    (ht : dot p y z < 0.39) : 0 ≤ qT p t P M x y z := by
  obtain ⟨ij, jk, ik⟩ := hf.ne
  have hF := insFace_of hp hT hU ij jk ik hf ht
  have key := hext _ _ _ _ _ _ hF
  have lx : lb M x = F := by simp [lb, hx]
  have ly : lb M y = L := by simp [lb, H.dis y hy]
  have lz : lb M z = L := by simp [lb, H.dis z hz]
  have x0 : x ≠ t := by rintro rfl; exact H.tM hx
  have y0 : y ≠ t := by rintro rfl; exact H.tP hy
  have z0 : z ≠ t := by rintro rfl; exact H.tP hz
  have xP : x ∉ P := fun h => H.dis x h hx
  have hC := insC_pos hF.b0 hF.c0 (by linarith [hF.t_lo]) ht
  have m0 : t ∉ ({x, y, z} : Finset (Fin 13)) := by simp [x0.symm, y0.symm, z0.symm]
  have hb : IsBaseF P {x, y, z} := isBase_of hy hz jk
  unfold insScoreOut coefFL at key
  unfold qT prT trT cT wT
  rw [dot_symm p z x] at *
  simp only [hx, hy, hz, H.dis y hy, H.dis z hz, x0, y0, z0, xP, lx, ly, lz, m0, hb, ite_true, ite_false,
    or_self, and_false, and_true, max_eq_left hC, pairD_eq p ij ik jk]
  rw [Cedge_symm L F]
  unfold angAt sgnAt Cedge
  simp only [W, wt, sl, lam]
  rw [dot_symm p z x]
  have e1 : ∀ c : ℝ, 1.46 + 0 * lift p x + (1 + 0.46 * c) = 2.46 + 0.46 * c := fun c => by ring
  simp only [e1]
  linarith

theorem face_O (H : Marks T t P M) (hloc : TriangleIneq) (hp : IsLocal p) (hT : IsHullTri p T)
    (hU : U p ≤ 0.26) {x y z : Fin 13} (hf : T.Tri x y z) (h : Ord t P x y z) : 0 ≤ qT p t P M x y z := by
  obtain ⟨x0, y0, z0, p1, p2, p3⟩ := h
  obtain ⟨ij, jk, ik⟩ := hf.ne
  obtain ⟨hD, hh, -⟩ := face_facts hp hT hU ij jk ik hf
  have h3 := lift3 hp ij jk ik
  have key := hloc _ _ _ (lift p x) (lift p y) (lift p z) _ _ _ (allowed H hf)
    ⟨lift_nonneg hp _, lift_le hp _, lift_nonneg hp _, lift_le hp _, lift_nonneg hp _,
      lift_le hp _, by linarith⟩ hD.lo₁ hD.lo₂ hD.lo₃
    (dot_le_ct hp jk) (dot_le_ct hp ik.symm) (dot_le_ct hp ij) hh
  have m0 : t ∉ ({x, y, z} : Finset (Fin 13)) := by simp [x0.symm, y0.symm, z0.symm]
  have hb : ¬ IsBaseF P {x, y, z} := fun h => by have := two_of_base h; tauto
  have q1 := facePrice_eq (lb M) ij ik jk
  have q2 : facePrice (lb M) y {x, y, z} = price (lb M y) (lb M z) (lb M x) := by rw [rot1]; exact facePrice_eq (lb M) jk ij.symm ik.symm
  have q3 : facePrice (lb M) z {x, y, z} = price (lb M z) (lb M x) (lb M y) := by rw [rot2]; exact facePrice_eq (lb M) ik.symm jk.symm ij
  unfold R term at key
  unfold qT prT trT cT wT
  simp only [x0, y0, z0, p1, p2, p3, m0, hb, ite_false, or_self, q1, q2, q3]
  unfold angAt sgnAt
  linarith

/-! ### The angles at `T` -/

theorem filter_eq {v : Fin 13} {s : Finset (Finset (Fin 13))} (h : ∀ f ∈ s, f ∈ T.faces ∧ v ∈ f)
    (hc : T.deg v ≤ s.card) : T.faces.filter (v ∈ ·) = s :=
  (Finset.eq_of_subset_of_card_le (fun f hf => Finset.mem_filter.2 (h f hf)) (by
    unfold SphereTri.deg at hc; convert hc)).symm

variable {a b c x y z : Fin 13}

/-- the three faces at `T` -/
theorem faces_t (h : Base T t a b c x y z) : T.faces.filter (t ∈ ·) = {{t, a, b}, {t, a, c}, {t, b, c}} ∧
    ({t, a, b} : Finset (Fin 13)) ∉ ({{t, a, c}, {t, b, c}} : Finset (Finset (Fin 13))) ∧
    ({t, a, c} : Finset (Fin 13)) ∉ ({{t, b, c}} : Finset (Finset (Fin 13))) := by
  obtain ⟨ta, ab, tb⟩ := h.ab.ne
  obtain ⟨-, bc, tc⟩ := h.bc.ne
  obtain ⟨-, ca, -⟩ := h.ca.ne
  have mem : ∀ {u v w : Fin 13}, w ≠ t → w ≠ u → w ≠ v → w ∉ ({t, u, v} : Finset (Fin 13)) := by
    intro u v w h1 h2 h3; simp [h1, h2, h3]
  have n1 : ({t, a, b} : Finset (Fin 13)) ≠ {t, a, c} := fun e =>
    mem tb.symm ab.symm bc (e ▸ (by simp : b ∈ ({t, a, b} : Finset (Fin 13))))
  have n2 : ({t, a, b} : Finset (Fin 13)) ≠ {t, b, c} := fun e =>
    mem ta.symm ab ca.symm (e ▸ (by simp : a ∈ ({t, a, b} : Finset (Fin 13))))
  have n3 : ({t, a, c} : Finset (Fin 13)) ≠ {t, b, c} := fun e =>
    mem ta.symm ab ca.symm (e ▸ (by simp : a ∈ ({t, a, c} : Finset (Fin 13))))
  refine ⟨filter_eq ?_ ?_, by simp [n1, n2], by simp [n3]⟩
  · intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    exacts [⟨h.ab, by simp⟩, ⟨h.ca.swap, by simp⟩, ⟨h.bc, by simp⟩]
  · rw [h.deg, Finset.card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩]

theorem sum_t (h : Base T t a b c x y z) (G : Finset (Fin 13) → ℝ) :
    ∑ f ∈ T.faces.filter (t ∈ ·), G f = G {t, a, b} + G {t, a, c} + G {t, b, c} := by
  obtain ⟨h1, h2, h3⟩ := faces_t h
  rw [h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]; ring

/-- the consequences of `∑ Z = 2π` at `T`, on the base `ab` -/
theorem at_t (h : Base T t a b c x y z) (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) :
    0 < dot p a t ∧ 0 < dot p b t ∧ 2 * π - 4 * 1.174 ≤ angAt p t a b ∧ dot p a b < 0.39 := by
  obtain ⟨n01, n12, n02⟩ := h.ab.ne
  obtain ⟨-, n23, n03⟩ := h.bc.ne
  obtain ⟨-, n31, -⟩ := h.ca.ne
  have n13 := n31.symm
  have hs := hT.angle_sum t
  have e := sum_t h (faceAng p t)
  rw [faceAng_eq p n01 n02 n12, faceAng_eq p n01 n03 n13, faceAng_eq p n02 n03 n23] at e
  have hs : angAt p t a b + angAt p t a c + angAt p t b c = 2 * π := by rw [← e]; convert hs
  have f3 := face_facts hp hT hU n01 n12 n02 h.ab
  have f2 := face_facts hp hT hU n01 n13 n03 h.ca.swap
  have f1 := face_facts hp hT hU n02 n23 n03 h.bc
  unfold angAt at hs ⊢
  rw [dot_symm p t a] at hs f3 f2 ⊢
  rw [dot_symm p t b] at hs f1
  obtain ⟨d3, e3, -, b2, b1, -⟩ := f3
  obtain ⟨d2, e2, -, b3, -, -⟩ := f2
  obtain ⟨d1, e1, -, -, -, -⟩ := f1
  obtain ⟨x1, x2, x3, z1, z2, z3⟩ := ring3 d1 d2 d3 e1 e2 e3 b1 b2 b3 hs
  exact ⟨x1, x2, z3, base_lt d3 x2 x1 b2 b1 z3⟩

/-- the same on every base -/
theorem at_t_all (h : Base T t a b c x y z) (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) :
    ∀ u ∈ ({a, b, c} : Finset (Fin 13)), ∀ v ∈ ({a, b, c} : Finset (Fin 13)), u ≠ v →
      0 < dot p v t ∧ 0 < dot p t u ∧ 2 * π - 4 * 1.174 ≤ angAt p t u v ∧ dot p u v < 0.39 := by
  have key : ∀ {a b c x y z}, Base T t a b c x y z →
      (0 < dot p b t ∧ 0 < dot p t a ∧ 2 * π - 4 * 1.174 ≤ angAt p t a b ∧ dot p a b < 0.39) ∧
      (0 < dot p a t ∧ 0 < dot p t b ∧ 2 * π - 4 * 1.174 ≤ angAt p t b a ∧ dot p b a < 0.39) := by
    intro a b c x y z h
    obtain ⟨h1, h2, h3, h4⟩ := at_t h hp hT hU
    refine ⟨⟨h2, ?_, h3, h4⟩, h1, ?_, ?_, ?_⟩
    · rwa [dot_symm]
    · rwa [dot_symm]
    · rwa [angAt_symm]
    · rwa [dot_symm]
  have k1 := key h
  have k2 := key h.rot
  have k3 := key h.rot.rot
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  exacts [absurd rfl huv, k1.1, k3.2, k1.2, absurd rfl huv, k2.1, k3.1, k2.2, absurd rfl huv]

theorem face_all (H : Marks T t P M) (hloc : TriangleIneq) (hext : ExteriorFace) (hp : IsLocal p)
    (hT : IsHullTri p T) (hU : U p ≤ 0.26)
    (A : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      0 < dot p v t ∧ 0 < dot p t u ∧ 2 * π - 4 * 1.174 ≤ angAt p t u v ∧ dot p u v < 0.39)
    {i j k : Fin 13} (h : T.Tri i j k) : 0 ≤ qT p t P M i j k := by
  have tT : ∀ {i j k}, T.Tri i j k → i = t ∧ j ∈ P ∧ k ∈ P → 0 ≤ qT p t P M i j k := by
    rintro i j k h ⟨rfl, hj, hk⟩
    obtain ⟨a1, a2, a3, a4⟩ := A j hj k hk h.ne.2.1
    exact face_T H hp hT hU h hj hk a1 a2 a3 a4
  have tF : ∀ {i j k}, T.Tri i j k → i ∈ M ∧ j ∈ P ∧ k ∈ P → 0 ≤ qT p t P M i j k := by
    rintro i j k h ⟨hi, hj, hk⟩
    exact face_F H hext hp hT hU h hi hj hk (A j hj k hk h.ne.2.1).2.2.2
  rcases kinds H h with (e | e | e) | (e | e | e) | e
  · exact tT h e
  · rw [qT_rot]; exact tT h.rot e
  · rw [← qT_rot]; exact tT h.rot.rot e
  · exact tF h e
  · rw [qT_rot]; exact tF h.rot e
  · rw [← qT_rot]; exact tF h.rot.rot e
  · exact face_O H hloc hp hT hU h e

/-! ### The prices at each vertex -/

theorem marks (h : Base T t a b c x y z) : Marks T t {a, b, c} {x, y, z} := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩, h4⟩ := h.marked
  have na := h.ab.ne; have nb := h.bc.ne; have nc := h.ca.ne
  refine ⟨fun v hv => by simpa using h.nbr hv, ?_, ?_, ?_, ?_, ?_⟩
  · simp [na.1, nb.1, nc.1]
  · simp [h.xt.symm, h.yt.symm, h.zt.symm]
  · intro v hv hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
    have := h4 v hv'; tauto
  · have key : ∀ {a b c x y z}, Base T t a b c x y z → ∀ i, T.Tri i b c ∨ T.Tri i c b → i = t ∨ i = x := by
      intro a b c x y z h i hi
      have hi : T.Tri b c i := by
        rcases hi with e | e
        exacts [e.rot, e.swap.rot]
      by_contra hn
      push Not at hn
      exact h.bc.rot.no_three h.hx hi h.xt.symm hn.1.symm hn.2.symm
    have k1 := key h; have k2 := key h.rot; have k3 := key h.rot.rot
    intro i j k ht hj hk
    have hjk := ht.ne.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk ⊢
    rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
    · exact absurd rfl hjk
    · have := k3 i (.inl ht); tauto
    · have := k2 i (.inr ht); tauto
    · have := k3 i (.inr ht); tauto
    · exact absurd rfl hjk
    · have := k1 i (.inl ht); tauto
    · have := k2 i (.inl ht); tauto
    · have := k1 i (.inr ht); tauto
    · exact absurd rfl hjk
  · intro u hu v hv e
    have e' := e.symm4A
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact e.1 rfl | exact g1 e | exact g2 e | exact g3 e | exact g1 e' | exact g2 e' | exact g3 e'

theorem price_LL (i j : Fin 13) : price L (lb M i) (lb M j) ≤ 0.763 := by
  unfold lb; split_ifs <;> simp only [price] <;> norm_num

/-- a face without `T` that is not on a base: the price at an `L` vertex is at most `.763` -/
theorem ord_le {v i j : Fin 13} (hv : v ∉ M) (h : T.Tri v i j) (ht : t ∉ ({v, i, j} : Finset (Fin 13)))
    (hb : ¬ IsBaseF P {v, i, j}) : prT t P M v {v, i, j} ≤ 0.763 := by
  obtain ⟨n1, n2, n3⟩ := h.ne
  unfold prT
  rw [ite_eq_right ht, ite_eq_right hb, facePrice_eq _ n1 n3 n2, show lb M v = L by simp [lb, hv]]
  exact price_LL i j

/-- at `T`: `3(.916)` -/
theorem price_T (h : Base T t a b c x y z) : ∑ f ∈ T.faces.filter (t ∈ ·), prT t P M t f = 2.748 := by
  rw [sum_t h]; simp [prT]; norm_num

theorem ne_l {a i j k l : Fin 13} (h1 : i ≠ a) (h2 : i ≠ k) (h3 : i ≠ l) :
    ({a, i, j} : Finset (Fin 13)) ≠ {a, k, l} := fun e => by
  have hi : i ∈ ({a, k, l} : Finset (Fin 13)) := e ▸ (by simp)
  simp [h1, h2, h3] at hi
theorem ne_r {a i j k l : Fin 13} (h1 : j ≠ a) (h2 : j ≠ k) (h3 : j ≠ l) :
    ({a, i, j} : Finset (Fin 13)) ≠ {a, k, l} := by
  rw [Finset.pair_comm]; exact ne_l h1 h2 h3

/-- the six triangles at a degree-six vertex -/
theorem sum_a (h : Base T t a b c x y z) : ∃ w, (w ≠ t ∧ w ≠ a ∧ w ≠ b ∧ w ≠ c) ∧ T.Tri a z w ∧ T.Tri a y w ∧
    ∀ G : Finset (Fin 13) → ℝ, ∑ f ∈ T.faces.filter (a ∈ ·), G f =
      G {a, t, b} + G {a, t, c} + G {a, b, z} + G {a, c, y} + G {a, z, w} + G {a, y, w} := by
  obtain ⟨d, f1, f2, f3, f4, w, f5, f6, wt, wa, wb, wc, -, -, wz⟩ := h.at_six
  refine ⟨w, ⟨wt, wa, wb, wc⟩, f5, f6, fun G => ?_⟩
  obtain ⟨⟨-, h2, -⟩, -, h4⟩ := h.marked
  obtain ⟨ya, yb, yc, -⟩ := h4 y (.inr (.inl rfl))
  obtain ⟨za, zb, zc, -⟩ := h4 z (.inr (.inr rfl))
  obtain ⟨ta, ab, tb⟩ := h.ab.ne
  obtain ⟨-, bc, tc⟩ := h.bc.ne
  obtain ⟨-, ca, -⟩ := h.ca.ne
  have yt := h.yt; have zt := h.zt
  have m1 : ({a, t, b} : Finset (Fin 13)) ∉
      ({{a, t, c}, {a, b, z}, {a, c, y}, {a, z, w}, {a, y, w}} : Finset (Finset (Fin 13))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_r ab.symm tb.symm bc, ne_l ta tb zt.symm, ne_l ta tc yt.symm, ne_l ta zt.symm wt.symm,
      ne_l ta yt.symm wt.symm⟩
  have m2 : ({a, t, c} : Finset (Fin 13)) ∉
      ({{a, b, z}, {a, c, y}, {a, z, w}, {a, y, w}} : Finset (Finset (Fin 13))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_l ta tb zt.symm, ne_l ta tc yt.symm, ne_l ta zt.symm wt.symm, ne_l ta yt.symm wt.symm⟩
  have m3 : ({a, b, z} : Finset (Fin 13)) ∉
      ({{a, c, y}, {a, z, w}, {a, y, w}} : Finset (Finset (Fin 13))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_l ab.symm bc yb.symm, ne_l ab.symm zb.symm wb.symm, ne_l ab.symm yb.symm wb.symm⟩
  have m4 : ({a, c, y} : Finset (Fin 13)) ∉ ({{a, z, w}, {a, y, w}} : Finset (Finset (Fin 13))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_l ca zc.symm wc.symm, ne_l ca yc.symm wc.symm⟩
  have m5 : ({a, z, w} : Finset (Fin 13)) ∉ ({{a, y, w}} : Finset (Finset (Fin 13))) := by
    rw [Finset.mem_singleton]; exact ne_l za h2.symm wz.symm
  have hf : T.faces.filter (a ∈ ·) =
      {{a, t, b}, {a, t, c}, {a, b, z}, {a, c, y}, {a, z, w}, {a, y, w}} := by
    refine filter_eq ?_ ?_
    · intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨f1, by simp⟩, ⟨f2, by simp⟩, ⟨f3, by simp⟩, ⟨f4, by simp⟩, ⟨f5, by simp⟩, ⟨f6, by simp⟩]
    · rw [d, Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
        Finset.card_insert_of_notMem m3, Finset.card_insert_of_notMem m4,
        Finset.card_insert_of_notMem m5, Finset.card_singleton]
  rw [hf, Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_insert m4,
    Finset.sum_insert m5, Finset.sum_singleton]
  ring

/-- at degree six: `2(1.06 + .925 + .763)` -/
theorem price_P (h : Base T t a b c x y z) :
    ∑ f ∈ T.faces.filter (a ∈ ·), prT t {a, b, c} {x, y, z} a f ≤ 5.496 := by
  obtain ⟨w, ⟨wt, wa, wb, wc⟩, f5, f6, hs⟩ := sum_a h
  have aM : a ∉ ({x, y, z} : Finset (Fin 13)) := (marks h).dis a (by simp)
  obtain ⟨ya, yb, yc, -⟩ := h.marked.2.2 y (.inr (.inl rfl))
  obtain ⟨za, zb, zc, -⟩ := h.marked.2.2 z (.inr (.inr rfl))
  obtain ⟨ta, ab, tb⟩ := h.ab.ne
  obtain ⟨-, bc, tc⟩ := h.bc.ne
  obtain ⟨-, ca, -⟩ := h.ca.ne
  have atT : ∀ u, prT t {a, b, c} {x, y, z} a {a, t, u} = 1.06 := fun u => by
    unfold prT; rw [ite_eq_left (by simp), ite_eq_right ta.symm]
  have ext : ∀ u v, u ∈ ({a, b, c} : Finset (Fin 13)) → a ≠ u → u ≠ t → v ≠ t →
      prT t {a, b, c} {x, y, z} a {a, u, v} = 0.925 := fun u v hu h1 h2 h3 => by
    have hb : IsBaseF {a, b, c} {a, u, v} := by rw [rot2 a u v]; exact isBase_of (by simp) hu h1
    unfold prT
    rw [ite_eq_right (by simp [ta, h2.symm, h3.symm]), ite_eq_left hb, ite_eq_right aM]
  have ord : ∀ u, u ≠ t → u ≠ a → u ≠ b → u ≠ c → T.Tri a u w →
      prT t {a, b, c} {x, y, z} a {a, u, w} ≤ 0.763 := fun u h1 h2 h3 h4 h => by
    refine ord_le aM h (by simp [ta, h1.symm, wt.symm]) fun hb => ?_
    have := two_of_base hb
    simp [h2, h3, h4, wa, wb, wc] at this
  rw [hs, atT, atT, ext b z (by simp) ab tb.symm h.zt, ext c y (by simp) ca.symm tc.symm h.yt]
  have := ord z h.zt za zb zc f5
  have := ord y h.yt ya yb yc f6
  linarith

/-- the only base face at a marked vertex -/
theorem base_x (h : Base T t a b c x y z) {i j : Fin 13} (hf : T.Tri x i j)
    (hb : IsBaseF {a, b, c} {x, i, j}) : ({x, i, j} : Finset (Fin 13)) = {x, b, c} := by
  obtain ⟨-, n1, n2, -⟩ := h.one_base
  obtain ⟨xa, xb, xc, -⟩ := h.marked.2.2 x (by simp)
  have hij := hf.ne.2.1
  have := two_of_base hb
  simp only [Finset.mem_insert, Finset.mem_singleton, xa, xb, xc, or_self, false_and, and_false,
    false_or, or_false] at this
  obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := this
  · exact absurd rfl hij
  · exact absurd hf n1
  · exact absurd hf.swap n2
  · exact absurd hf.swap n1
  · exact absurd rfl hij
  · rfl
  · exact absurd hf n2
  · rw [Finset.pair_comm]
  · exact absurd rfl hij

theorem no_t (h : Base T t a b c x y z) {i j : Fin 13} (hf : T.Tri x i j) :
    t ∉ ({x, i, j} : Finset (Fin 13)) := by
  obtain ⟨n, -⟩ := h.one_base
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨h.xt.symm, ?_, ?_⟩
  · rintro rfl; exact n hf.adj
  · rintro rfl; exact n hf.swap.adj

/-- at `F`: `2.50 + 4(.536)` -/
theorem price_F (h : Base T t a b c x y z) :
    ∑ f ∈ T.faces.filter (x ∈ ·), prT t {a, b, c} {x, y, z} x f ≤ 4.644 := by
  have H := marks h
  have hx : T.Tri x b c := h.hx.rot.rot
  have d : T.deg x = 5 := (h.marked.2.2 x (by simp)).2.2.2
  have xM : x ∈ ({x, y, z} : Finset (Fin 13)) := by simp
  have m : ({x, b, c} : Finset (Fin 13)) ∈ T.faces.filter (x ∈ ·) := Finset.mem_filter.2 ⟨hx, by simp⟩
  rw [← Finset.add_sum_erase _ _ m]
  have e1 : prT t {a, b, c} {x, y, z} x {x, b, c} = 2.50 := by
    unfold prT
    rw [ite_eq_right (no_t h hx), ite_eq_left (isBase_of (by simp) (by simp) hx.ne.2.1), ite_eq_left xM]
  have e2 : ∑ f ∈ (T.faces.filter (x ∈ ·)).erase {x, b, c}, prT t {a, b, c} {x, y, z} x f ≤
      ((T.faces.filter (x ∈ ·)).erase {x, b, c}).card • (0.536 : ℝ) := by
    refine Finset.sum_le_card_nsmul _ _ _ fun f hf => ?_
    obtain ⟨hne, hf⟩ := Finset.mem_erase.1 hf
    obtain ⟨hf, hv⟩ := Finset.mem_filter.1 hf
    obtain ⟨i, j, h1, h2, h3, rfl⟩ := face_form T hf hv
    have hf : T.Tri x i j := hf
    unfold prT
    rw [ite_eq_right (no_t h hf), ite_eq_right fun hb => hne (base_x h hf hb), facePrice_eq _ h1 h2 h3,
      show lb {x, y, z} x = F by unfold lb; rw [ite_eq_left xM],
      show lb {x, y, z} i = L by unfold lb; rw [ite_eq_right fun e => H.apart _ xM _ e hf.adj],
      show lb {x, y, z} j = L by unfold lb; rw [ite_eq_right fun e => H.apart _ xM _ e hf.swap.adj]]
    simp only [price]; norm_num
  have e3 : ((T.faces.filter (x ∈ ·)).erase {x, b, c}).card = 4 := by
    rw [Finset.card_erase_of_mem m]
    have : (T.faces.filter (x ∈ ·)).card = 5 := by rw [← d]; unfold SphereTri.deg; congr
    omega
  rw [e3] at e2
  rw [e1]
  norm_num at e2 ⊢
  linarith

/-- at the remaining vertices: at most `5(.763)` -/
theorem price_L (H : Marks T t P M) {v : Fin 13} (h1 : v ≠ t) (h2 : v ∉ P) (h3 : v ∉ M)
    (d : T.deg v = 5) : (∀ f ∈ T.faces.filter (v ∈ ·), t ∉ f ∧ ¬ IsBaseF P f) ∧
      ∑ f ∈ T.faces.filter (v ∈ ·), prT t P M v f ≤ 3.815 := by
  have key : ∀ i j, T.Tri v i j → t ∉ ({v, i, j} : Finset (Fin 13)) ∧ ¬ IsBaseF P {v, i, j} := by
    intro i j hf
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨h1.symm, ?_, ?_⟩
      · rintro rfl; exact h2 (H.nbr _ hf.rot.swap.adj)
      · rintro rfl; exact h2 (H.nbr _ hf.rot.rot.adj)
    · intro hb
      have := two_of_base hb
      have := H.opp v i j hf
      tauto
  have hform : ∀ f ∈ T.faces.filter (v ∈ ·), ∃ i j, T.Tri v i j ∧ f = {v, i, j} := by
    intro f hf
    obtain ⟨hf, hv⟩ := Finset.mem_filter.1 hf
    obtain ⟨i, j, -, -, -, rfl⟩ := face_form T hf hv
    exact ⟨i, j, hf, rfl⟩
  constructor
  · intro f hf
    obtain ⟨i, j, hf', rfl⟩ := hform f hf
    exact key i j hf'
  · have e : (T.faces.filter (v ∈ ·)).card = 5 := by rw [← d]; unfold SphereTri.deg; congr
    refine (Finset.sum_le_card_nsmul _ _ 0.763 fun f hf => ?_).trans (by rw [e]; norm_num)
    obtain ⟨i, j, hf', rfl⟩ := hform f hf
    exact ord_le h3 hf' (key i j hf').1 (key i j hf').2

/-! ### The transfers -/

/-- the transfers received at a vertex -/
noncomputable def trS (p : Fin 13 → V3) (T : SphereTri 13) (t : Fin 13) (P M : Finset (Fin 13))
    (v : Fin 13) : ℝ := ∑ f ∈ T.faces.filter (v ∈ ·), trT p t P M v f

theorem trS_t (h : Base T t a b c x y z) :
    trS p T t P M t = insD (dot p a b) + insD (dot p a c) + insD (dot p b c) := by
  unfold trS
  rw [sum_t h]
  have na := h.ab.ne; have nb := h.bc.ne; have nc := h.ca.ne
  simp only [trT, Finset.mem_insert, true_or, ite_true]
  rw [pairD_eq p na.1 na.2.2 na.2.1, pairD_eq p na.1 nb.2.2 nc.2.1.symm, pairD_eq p na.2.2 nb.2.2 nb.2.1]

theorem trS_x (h : Base T t a b c x y z) : trS p T t {a, b, c} {x, y, z} x = -insD (dot p b c) := by
  have hx : T.Tri x b c := h.hx.rot.rot
  have m : ({x, b, c} : Finset (Fin 13)) ∈ T.faces.filter (x ∈ ·) := Finset.mem_filter.2 ⟨hx, by simp⟩
  unfold trS
  rw [Finset.sum_eq_single_of_mem _ m]
  · unfold trT
    rw [ite_eq_right (no_t h hx), ite_eq_left (isBase_of (by simp) (by simp) hx.ne.2.1), ite_eq_left (by simp),
      pairD_eq p hx.ne.1 hx.ne.2.2 hx.ne.2.1]
  · intro f hf hne
    obtain ⟨hf, hv⟩ := Finset.mem_filter.1 hf
    obtain ⟨i, j, -, -, -, rfl⟩ := face_form T hf hv
    unfold trT
    rw [ite_eq_right (no_t h hf), ite_eq_right fun hb => hne (base_x h hf hb)]

theorem trS_zero {v : Fin 13} (h1 : v ≠ t) (h2 : v ∉ M) : trS p T t P M v = 0 := by
  refine Finset.sum_eq_zero fun f _ => ?_
  simp [trT, h1, h2]

theorem base_perm :
    (({b, c, a} : Finset (Fin 13)) = {a, b, c} ∧ ({c, a, b} : Finset (Fin 13)) = {a, b, c}) ∧
    ({y, z, x} : Finset (Fin 13)) = {x, y, z} ∧ ({z, x, y} : Finset (Fin 13)) = {x, y, z} :=
  ⟨⟨(rot1 a b c).symm, (rot2 a b c).symm⟩, (rot1 x y z).symm, (rot2 x y z).symm⟩

/-- "opposite transfers cancel" -/
theorem transfers (h : Base T t a b c x y z) : ∑ v, trS p T t {a, b, c} {x, y, z} v = 0 := by
  obtain ⟨⟨p1, p2⟩, q1, q2⟩ := base_perm (a := a) (b := b) (c := c) (x := x) (y := y) (z := z)
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := h.marked
  have ey := trS_x (p := p) h.rot
  have ez := trS_x (p := p) h.rot.rot
  rw [p1, q1] at ey
  rw [p2, q2] at ez
  rw [← Finset.sum_subset (Finset.subset_univ {t, x, y, z}) fun v _ hv => by
      simp only [Finset.mem_insert, not_or] at hv
      exact trS_zero hv.1 (by simpa using hv.2),
    Finset.sum_insert (by simp [h.xt.symm, h.yt.symm, h.zt.symm]), Finset.sum_insert (by simp [h1, h3]),
    Finset.sum_pair h2, trS_t h, trS_x h, ey, ez, dot_symm p c a]
  ring

/-! ### The sum -/

/-- the part of the bound at a vertex without its lift -/
noncomputable def kT (t : Fin 13) (P M : Finset (Fin 13)) (v : Fin 13) : ℝ :=
  (2 * π - 5 * Astar) + (if v = t then 0.26 * (2 * π - 3 * Astar) - (2 * π - 5 * Astar) else 0)
    + (if v ∈ P then -Astar else 0) + (if v ∈ M then 0.46 * (2 * π - 5 * Astar) else 0)

theorem kT_sum (hP : P.card = 3) (hM : M.card = 3) :
    ∑ v, kT t P M v = 13.64 * (2 * π) - 70.68 * Astar := by
  unfold kT
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter]
  simp only [Finset.sum_const, hP, hM, Finset.card_univ, Fintype.card_fin, Finset.mem_univ, ite_true,
    nsmul_eq_mul]
  push_cast; ring

/-- `M_i < 5.006` at every vertex -/
theorem vertex (h : Base T t a b c x y z) (hp : IsLocal p) (v : Fin 13) :
    wT t {x, y, z} v (lift p v) * (2 * π - T.deg v * Astar)
      + (∑ f ∈ T.faces.filter (v ∈ ·), prT t {a, b, c} {x, y, z} v f) * lift p v ≤
        kT t {a, b, c} {x, y, z} v + 5.0055 * lift p v := by
  have H := marks h
  have a0 := Astar_gt
  have a1 := Astar_lt
  have p0 := pi_gt
  have p1 := pi_lt
  have u0 := lift_nonneg hp v
  generalize lift p v = u at u0
  obtain ⟨⟨r1, r2⟩, q1, q2⟩ := base_perm (a := a) (b := b) (c := c) (x := x) (y := y) (z := z)
  have hP : ∀ v ∈ ({a, b, c} : Finset (Fin 13)), T.deg v = 6 ∧
      ∑ f ∈ T.faces.filter (v ∈ ·), prT t {a, b, c} {x, y, z} v f ≤ 5.496 := by
    have k1 := price_P h
    have k2 := price_P h.rot
    have k3 := price_P h.rot.rot
    rw [r1, q1] at k2
    rw [r2, q2] at k3
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [⟨h.six, k1⟩, ⟨h.rot.six, k2⟩, ⟨h.rot.rot.six, k3⟩]
  have hM : ∀ v ∈ ({x, y, z} : Finset (Fin 13)), T.deg v = 5 ∧
      ∑ f ∈ T.faces.filter (v ∈ ·), prT t {a, b, c} {x, y, z} v f ≤ 4.644 := by
    have k1 := price_F h
    have k2 := price_F h.rot
    have k3 := price_F h.rot.rot
    rw [r1, q1] at k2
    rw [r2, q2] at k3
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine ⟨(h.marked.2.2 v hv).2.2.2, ?_⟩
    rcases hv with rfl | rfl | rfl
    exacts [k1, k2, k3]
  by_cases h0 : v = t
  · subst h0
    rw [price_T h, h.deg]
    simp only [wT, kT, H.tP, H.tM, ite_true, ite_false]
    have : 0 ≤ u * (5.0055 - 0.87 * (2 * π - 3 * Astar) - 2.748) := mul_nonneg u0 (by linarith)
    push_cast; linarith
  by_cases h1 : v ∈ ({a, b, c} : Finset (Fin 13))
  · obtain ⟨d, k⟩ := hP v h1
    have h2 := H.dis v h1
    have k := mul_le_mul_of_nonneg_right k u0
    simp only [wT, kT, lb, h0, h1, h2, ite_true, ite_false, d, W, wt, sl]
    have : 0 ≤ u * (5.0055 - 0.46 * (2 * π - 6 * Astar) - 5.496) := mul_nonneg u0 (by linarith)
    push_cast; linarith
  by_cases h2 : v ∈ ({x, y, z} : Finset (Fin 13))
  · obtain ⟨d, k⟩ := hM v h2
    have k := mul_le_mul_of_nonneg_right k u0
    simp only [wT, kT, lb, h0, h1, h2, ite_true, ite_false, d, W, wt, sl]
    push_cast; linarith
  · have d : T.deg v = 5 := (h.degs v h0).2 fun e => h1 (H.nbr v e)
    have k := mul_le_mul_of_nonneg_right (price_L H h0 h1 h2 d).2 u0
    simp only [wT, kT, lb, h0, h1, h2, ite_false, d, W, wt, sl]
    have : 0 ≤ u * (5.0055 - 0.46 * (2 * π - 5 * Astar) - 3.815) := mul_nonneg u0 (by linarith)
    push_cast; linarith

theorem impossible (h : Base T t a b c x y z) (hloc : TriangleIneq) (hext : ExteriorFace)
    (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) : False := by
  have hs := sphereSum 13 p T hT (fun v => wT t {x, y, z} v (lift p v))
    (fun v f => prT t {a, b, c} {x, y, z} v f * lift p v + trT p t {a, b, c} {x, y, z} v f)
    (cT p t {a, b, c} {x, y, z}) cT_nonneg cT_symm (fun i j k _ _ _ hf =>
      face_all (marks h) hloc hext hp hT hU (at_t_all h hp hT hU) hf)
  have e : ∀ v, wT t {x, y, z} v (lift p v) * (2 * π - T.deg v * Astar)
      + ∑ f ∈ T.faces.filter (v ∈ ·),
        (prT t {a, b, c} {x, y, z} v f * lift p v + trT p t {a, b, c} {x, y, z} v f) ≤
      kT t {a, b, c} {x, y, z} v + 5.0055 * lift p v + trS p T t {a, b, c} {x, y, z} v := by
    intro v
    have := vertex h hp v
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold trS
    linarith
  have h2 : 0 ≤ ∑ v, (kT t {a, b, c} {x, y, z} v + 5.0055 * lift p v + trS p T t {a, b, c} {x, y, z} v) := by
    refine le_trans ?_ (Finset.sum_le_sum fun v _ => e v)
    convert hs
  obtain ⟨⟨m1, m2, m3⟩, -, -⟩ := h.marked
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, transfers h, ← Finset.mul_sum,
    kT_sum (Finset.card_eq_three.2 ⟨a, b, c, h.ab.ne.2.1, h.ca.ne.2.1.symm, h.bc.ne.2.1, rfl⟩)
      (Finset.card_eq_three.2 ⟨x, y, z, m1, m3, m2, rfl⟩)] at h2
  unfold U at hU
  linarith [Astar_gt, Astar_lt, pi_gt, pi_lt]

end KeplerHand.Ins.Text

namespace KeplerHand

/-- Chapter 7: no triangulation with a degree-three insertion. -/
theorem insertion_impossible (hloc : Ch2.TriangleIneq) (hext : ExteriorFace) (p : Fin 13 → V3)
    (T : SphereTri 13) (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) : ¬ IsInsertion T := by
  intro h
  obtain ⟨t, a, b, c, x, y, z, hB⟩ := Ins.exists_base h
  exact Ins.Text.impossible hB hloc hext hp hT hU

end KeplerHand
