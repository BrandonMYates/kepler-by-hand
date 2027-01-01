module

public import KeplerHand.Contracts.Hexagon
public import KeplerHand.Ch3A.NewS
public import KeplerHand.Numerics

/-! Chapter 8 (Hexagon.tex), Section 1: labels, incidences and the global argument.

* `labFan`, `labEars1`, `labEars2`: the table of labels. Vertices `A,R₀..R₅,S₀..S₅` are `0,…,12`.
* `faceCounts_*`, `edgeCounts_*`: the printed face counts and edge counts.
* `Incid`, `incid_*`: the two itemized properties of the labels, with the prices at each vertex.
* `transfer_nonpos`, `edge_sum_nonneg`: the two sums of (R2) over the edges.
* `sum_faces`: the summed inequality `∑ w_v Y_{d_v} ≤ ∑ u_v M_v`.
* `left_fan`, `left_ears`: the left side divided by `.26` exceeds `5.07`.
* `price_lt`: all `M_v < 5.067`.
* `ringsImpossible`. -/

@[expose] public section

open Finset
namespace KeplerHand.Hex
open Lab FaceSum
open Supported (Adm)

/-! ### Labels -/
def labFan : Fin 13 → Lab := ![H, M, X, M, H, H, H, H, H, H, H, M, X]
def labEars1 : Fin 13 → Lab := ![H, H, M, H, H, M, H, H, H, H, H, X, M]
def labEars2 : Fin 13 → Lab := ![H, H, M, X, M, H, H, H, H, H, H, H, M]

/-! ### The printed counts -/
/-- the numbers of vertices of `s` labelled `H`, `M`, `X` -/
def labs (l : Fin 13 → Lab) (s : Finset (Fin 13)) : ℕ × ℕ × ℕ :=
  ((s.filter (l · = H)).card, (s.filter (l · = M)).card, (s.filter (l · = X)).card)
/-- the number of faces with the given labels -/
def faceCount (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (t : ℕ × ℕ × ℕ) : ℕ :=
  (F.filter (labs l · = t)).card
/-- the vertices opposite `e` in the faces -/
def oppF (F : Finset (Finset (Fin 13))) (e : Finset (Fin 13)) : Finset (Fin 13) :=
  univ.filter fun i => i ∉ e ∧ insert i e ∈ F
/-- the number of edges with given labels of the endpoints and of the two opposite corners -/
def edgeCount (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (t o : ℕ × ℕ × ℕ) : ℕ :=
  ((univ.powersetCard 2).filter fun e =>
    (oppF F e).card = 2 ∧ labs l e = t ∧ labs l (oppF F e) = o).card

/-- faces `HHH, HHM, HMX` -/
def faceCounts (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) : ℕ × ℕ × ℕ :=
  (faceCount l F (3, 0, 0), faceCount l F (2, 1, 0), faceCount l F (1, 1, 1))
/-- edges `HH/HH, HH/HM, HM/HH, HM/HX, HX/MM, MX/HH` -/
def edgeCounts (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) : List ℕ :=
  [edgeCount l F (2, 0, 0) (2, 0, 0), edgeCount l F (2, 0, 0) (1, 1, 0),
    edgeCount l F (1, 1, 0) (2, 0, 0), edgeCount l F (1, 1, 0) (1, 0, 1),
    edgeCount l F (1, 0, 1) (0, 2, 0), edgeCount l F (0, 1, 1) (2, 0, 0)]

theorem faceCounts_fan : faceCounts labFan ringFanFaces = (6, 8, 8) := by decide +kernel
theorem faceCounts_ears1 : faceCounts labEars1 ringEars1Faces = (8, 10, 4) := by decide +kernel
theorem faceCounts_ears2 : faceCounts labEars2 ringEars2Faces = (8, 10, 4) := by decide +kernel
theorem edgeCounts_fan : edgeCounts labFan ringFanFaces = [5, 8, 4, 8, 4, 4] := by decide +kernel
theorem edgeCounts_ears1 : edgeCounts labEars1 ringEars1Faces = [7, 10, 8, 4, 2, 2] := by
  decide +kernel
theorem edgeCounts_ears2 : edgeCounts labEars2 ringEars2Faces = [7, 10, 8, 4, 2, 2] := by
  decide +kernel

/-! ### Properties of the labels -/
/-- the labels of the faces that occur, in any order -/
def occ : Lab → Lab → Lab → Bool
  | H, H, H | M, H, H | H, M, H | H, H, M => true
  | H, M, X | H, X, M | M, H, X | M, X, H | X, H, M | X, M, H => true
  | _, _, _ => false

/-- `{i,j,k}` is a face of the list, in this order -/
def isL (F : Finset (Finset (Fin 13))) (i j k : Fin 13) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ({i, j, k} : Finset (Fin 13)) ∈ F
instance (F i j k) : Decidable (isL F i j k) := by unfold isL; infer_instance

/-- prices in units of `1/1000` -/
def prN : Lab → Lab → Lab → ℕ
  | H, H, H | H, H, M | H, M, H => 875
  | M, H, H => 1000
  | H, M, X | H, X, M => 890
  | M, H, X | M, X, H => 965
  | X, H, M | X, M, H => 940
  | _, _, _ => 0
/-- the degree in the list -/
def degL (F : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ := (F.filter (v ∈ ·)).card
/-- twice the total price at `i`, in units of `1/1000` -/
def prL (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (i : Fin 13) : ℕ :=
  ∑ j, ∑ k, if isL F i j k then prN (l i) (l j) (l k) else 0
/-- the number of neighbors labelled `X` -/
def nbX (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (i : Fin 13) : ℕ :=
  (univ.filter fun j => l j = X ∧ j ≠ i ∧ ∃ f ∈ F, i ∈ f ∧ j ∈ f).card

/-- The itemized properties of the labels. -/
structure Incid (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) : Prop where
  /-- the only face labels are `HHH, HHM, HMX` -/
  face : ∀ i j k, isL F i j k → occ (l i) (l j) (l k) = true
  /-- every `HH` edge sees an opposite `H` -/
  hh : ∀ j k, l j = H → l k = H → (∃ i, isL F i j k) → ∃ i, isL F i j k ∧ l i = H
  /-- for `HM` the two opposite labels are `H,H` or `H,X` -/
  hm : ∀ j k, l j = H → l k = M → (∃ i, isL F i j k) →
    (∃ i, isL F i j k ∧ l i = H) ∧ ∀ i, isL F i j k → l i ≠ M
  /-- `H` has degree five or six, and price at most `.89` per face -/
  atH : ∀ i, l i = H → (degL F i = 5 ∨ degL F i = 6) ∧ prL l F i ≤ 2 * (890 * degL F i)
  /-- `X` has degree four and price `.94` per face -/
  atX : ∀ i, l i = X → degL F i = 4 ∧ prL l F i = 2 * (940 * 4)
  /-- `M` has degree four, five or six and sees zero, one or two `X`, each costing `.07` -/
  atM : ∀ i, l i = M → (degL F i = 4 ∧ nbX l F i = 0 ∨ degL F i = 5 ∧ nbX l F i = 1 ∨
    degL F i = 6 ∧ nbX l F i = 2) ∧ prL l F i + 2 * (70 * nbX l F i) = 2 * (1000 * degL F i)

theorem incid_fan : Incid labFan ringFanFaces := by
  constructor <;> decide +kernel
theorem incid_ears1 : Incid labEars1 ringEars1Faces := by
  constructor <;> decide +kernel
theorem incid_ears2 : Incid labEars2 ringEars2Faces := by
  constructor <;> decide +kernel

/-- the degrees at the `M`'s and `X`'s -/
theorem degrees_fan : (univ.filter (labFan · = M)).val.map (degL ringFanFaces) = {6, 5, 5} ∧
    (univ.filter (labFan · = X)).val.map (degL ringFanFaces) = {4, 4} := by decide +kernel
theorem degrees_ears1 : (univ.filter (labEars1 · = M)).val.map (degL ringEars1Faces) = {4, 5, 5} ∧
    (univ.filter (labEars1 · = X)).val.map (degL ringEars1Faces) = {4} := by decide +kernel
theorem degrees_ears2 : (univ.filter (labEars2 · = M)).val.map (degL ringEars2Faces) = {4, 5, 5} ∧
    (univ.filter (labEars2 · = X)).val.map (degL ringEars2Faces) = {4} := by decide +kernel

/-! ### All orders of (R2) -/
theorem R2.all (h : R2) {l₁ l₂ l₃ : Lab} (ho : occ l₁ l₂ l₃ = true) : Face l₁ l₂ l₃ := by
  have rot : ∀ {a b c}, Face a b c → Face b c a := by
    intro a b c hf u₁ u₂ u₃ t₁ t₂ t₃ ha
    have hr : Adm u₃ u₁ u₂ t₃ t₁ t₂ :=
      { h₁ := ha.h₃, h₂ := ha.h₁, h₃ := ha.h₂, sum := by linarith [ha.sum]
        lo₁ := ha.lo₃, lo₂ := ha.lo₁, lo₃ := ha.lo₂, le₁ := ha.le₃, le₂ := ha.le₁, le₃ := ha.le₂
        height := by
          obtain ⟨h1, h2⟩ := ha.height
          have e : gramD t₃ t₁ t₂ = gramD t₁ t₂ t₃ := by unfold gramD; ring
          exact ⟨by rwa [e], by rw [e]; linarith⟩ }
    rw [score_rot a b c]
    exact hf _ _ _ _ _ _ hr
  have swap : ∀ {a b c}, Face a b c → Face a c b := by
    intro a b c hf u₁ u₂ u₃ t₁ t₂ t₃ ha
    have cc : ∀ x y : ℝ, contact x y = contact y x := fun x y => by unfold contact; ring
    have hr : Adm u₁ u₃ u₂ t₁ t₃ t₂ :=
      { h₁ := ha.h₁, h₂ := ha.h₃, h₃ := ha.h₂, sum := by linarith [ha.sum]
        lo₁ := ha.lo₁, lo₂ := ha.lo₃, lo₃ := ha.lo₂
        le₁ := by rw [cc]; exact ha.le₁
        le₂ := by rw [cc]; exact ha.le₃
        le₃ := by rw [cc]; exact ha.le₂
        height := by
          obtain ⟨h1, h2⟩ := ha.height
          have e : gramD t₁ t₃ t₂ = gramD t₁ t₂ t₃ := by unfold gramD; ring
          exact ⟨by rwa [e], by rw [e]; linarith⟩ }
    rw [← score_swap a c b]
    exact hf _ _ _ _ _ _ hr
  obtain ⟨h1, h2, h3⟩ := h
  match l₁, l₂, l₃, ho with
  | H, H, H, _ => exact h1
  | M, H, H, _ => exact h2
  | H, H, M, _ => exact rot h2
  | H, M, H, _ => exact rot (rot h2)
  | X, H, M, _ => exact h3
  | H, M, X, _ => exact rot h3
  | M, X, H, _ => exact rot (rot h3)
  | X, M, H, _ => exact swap h3
  | M, H, X, _ => exact rot (swap h3)
  | H, X, M, _ => exact rot (rot (swap h3))

theorem C_nonneg (j k : Lab) (b c t : ℝ) : 0 ≤ C j k b c t := le_max_right _ _
theorem pr_eq (i j k : Lab) : pr i j k = (prN i j k : ℝ) / 1000 := by
  cases i <;> cases j <;> cases k <;> norm_num [pr, prN]

/-! ### Moving the list to the triangulation -/
section
variable {T : SphereTri 13} {F : Finset (Finset (Fin 13))} {σ : Equiv.Perm (Fin 13)}

theorem isF_iff (h : T.faces = F.image (·.image σ)) (i j k : Fin 13) :
    IsF T (σ i) (σ j) (σ k) ↔ isL F i j k := by
  unfold IsF isL
  have e : ({σ i, σ j, σ k} : Finset (Fin 13)) = ({i, j, k} : Finset (Fin 13)).image σ := by
    simp [image_insert]
  rw [e, h, (image_injective σ.injective).mem_finset_image]
  simp only [ne_eq, σ.injective.eq_iff]

theorem deg_iff (h : T.faces = F.image (·.image σ)) (v : Fin 13) : T.deg (σ v) = degL F v := by
  unfold SphereTri.deg degL
  rw [h, filter_image, card_image_of_injective _ (image_injective σ.injective)]
  simp

/-- The transfers have nonpositive total. -/
theorem transfer_nonpos {l : Fin 13 → Lab} (h : T.faces = F.image (·.image σ)) (hl : Incid l F)
    {p : Fin 13 → V3} (hp : IsLocal p) :
    0 ≤ osum T (fun i j k => -(eps (l (σ.symm i)) (l (σ.symm j)) (l (σ.symm k)) *
      (contact (1 + lift p j) (1 + lift p k) - dot p j k))) := by
  refine osum_nonneg_of_edge T _ fun j k c d hcd hc hd hall => ?_
  obtain ⟨j, rfl⟩ := σ.surjective j
  obtain ⟨k, rfl⟩ := σ.surjective k
  obtain ⟨c, rfl⟩ := σ.surjective c
  obtain ⟨d, rfl⟩ := σ.surjective d
  simp only [Equiv.symm_apply_apply]
  have hD : 0 ≤ contact (1 + lift p (σ j)) (1 + lift p (σ k)) - dot p (σ j) (σ k) :=
    sub_nonneg.2 (dot_le_contact hp hc.2.1)
  rw [← neg_add, ← add_mul, ← neg_mul]
  refine mul_nonneg ?_ hD
  have hall' : ∀ i, isL F i j k → i = c ∨ i = d := fun i hi => by
    simpa using hall (σ i) ((isF_iff h _ _ _).2 hi)
  rw [isF_iff h] at hc hd
  have fc := hl.face _ _ _ hc
  have fd := hl.face _ _ _ hd
  have flip : ∀ i, isL F i j k → isL F i k j := fun i hi =>
    ⟨hi.2.2.1, hi.2.1.symm, hi.1, by rw [pair_comm]; exact hi.2.2.2⟩
  -- the opposite labels, for `HH`, `HM`, `MH`
  have key : (l j = H → l k = H → l c = H ∨ l d = H) ∧
      (l j = H → l k = M → (l c = H ∨ l d = H) ∧ l c ≠ M ∧ l d ≠ M) ∧
      (l j = M → l k = H → (l c = H ∨ l d = H) ∧ l c ≠ M ∧ l d ≠ M) := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · obtain ⟨i, hi, e⟩ := hl.hh j k a b ⟨c, hc⟩
      rcases hall' i hi with rfl | rfl
      exacts [.inl e, .inr e]
    · obtain ⟨⟨i, hi, e⟩, h2⟩ := hl.hm j k a b ⟨c, hc⟩
      refine ⟨?_, h2 c hc, h2 d hd⟩
      rcases hall' i hi with rfl | rfl
      exacts [.inl e, .inr e]
    · obtain ⟨⟨i, hi, e⟩, h2⟩ := hl.hm k j b a ⟨c, flip c hc⟩
      refine ⟨?_, h2 c (flip c hc), h2 d (flip d hd)⟩
      have hi' : isL F i j k := ⟨hi.2.2.1, hi.2.1.symm, hi.1, by rw [pair_comm]; exact hi.2.2.2⟩
      rcases hall' i hi' with rfl | rfl
      exacts [.inl e, .inr e]
  generalize l j = lj at *
  generalize l k = lk at *
  generalize l c = lc at *
  generalize l d = ld at *
  clear hc hd hall hall' flip
  cases lj <;> cases lk <;> cases lc <;> cases ld <;>
    first
      | (exact absurd fc (by decide))
      | (exact absurd fd (by decide))
      | (exact absurd key (by decide))
      | (norm_num [eps])

/-- (R2) summed over the faces: `∑ W_v Y_{d_v} ≤ ∑ u_v ∑_f p_{fv}`. -/
theorem sum_faces (h2 : R2) {l : Fin 13 → Lab} (h : T.faces = F.image (·.image σ))
    (hl : Incid l F) {p : Fin 13 → V3} (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) :
    ∑ i, W (l i) (lift p (σ i)) * Y (degL F i) ≤
      ∑ i, (prL l F i : ℝ) / 2000 * lift p (σ i) := by
  set m : Fin 13 → Lab := fun v => l (σ.symm v) with hm
  have h1 := osum_nonneg_of_cyc T (fun i j k =>
    ((W (m i) (lift p i) * (angAt p i j k - Astar) + 0) + pr (m i) (m j) (m k) * lift p i)
      + (-(C (m j) (m k) (lift p j) (lift p k) (dot p j k) * sgnAt p i j k)
      + eps (m i) (m j) (m k) * (contact (1 + lift p j) (1 + lift p k) - dot p j k)))
    (fun i j k hf => by
      have ho : occ (m i) (m j) (m k) = true := by
        refine hl.face _ _ _ ((isF_iff h _ _ _).1 ?_)
        simpa using hf
      have := h2.all ho _ _ _ _ _ _ (adm_of_face hp hT hU hf)
      unfold score term at this
      unfold angAt sgnAt
      linarith)
  rw [osum_add, osum_add, osum_vertex hT (fun i => W (m i) (lift p i)) (fun _ => 0), osum_add] at h1
  have he := edge_sum_nonneg hT
    (fun j k => C (m j) (m k) (lift p j) (lift p k) (dot p j k)) (fun j k => C_nonneg _ _ _ _ _)
  have ht := transfer_nonpos h hl hp
  have hneg : ∀ g : Fin 13 → Fin 13 → Fin 13 → ℝ, osum T (fun i j k => -g i j k) = -osum T g := by
    intro g
    have := osum_add T g (fun i j k => -g i j k)
    simp only [add_neg_cancel] at this
    have h0 : osum T (fun _ _ _ => (0 : ℝ)) = 0 := by unfold osum; simp
    linarith
  rw [hneg] at h1 ht
  have hpr : osum T (fun i j k => pr (m i) (m j) (m k) * lift p i) =
      ∑ i, (prL l F i : ℝ) / 1000 * lift p (σ i) := by
    unfold osum
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]
    simp_rw [← Equiv.sum_comp σ (fun k => ite (IsF T (σ i) (σ _) k) _ _), isF_iff h]
    unfold prL
    push_cast
    rw [sum_div, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_div, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    simp only [hm, Equiv.symm_apply_apply, pr_eq]
    split_ifs <;> simp
  rw [hpr] at h1
  have hY : ∑ i, (-(W (m i) (lift p i) * Y (T.deg i)) + (T.deg i : ℝ) * 0) =
      -∑ i, W (l i) (lift p (σ i)) * Y (degL F i) := by
    rw [← Equiv.sum_comp σ, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [hm, Equiv.symm_apply_apply, deg_iff h]; ring
  rw [hY] at h1
  have e : ∑ i, (prL l F i : ℝ) / 1000 * lift p (σ i) =
      2 * ∑ i, (prL l F i : ℝ) / 2000 * lift p (σ i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  linarith
end

/-! ### The numbers -/
/-- `M_v = ∑_f p_{fv} - s_v Y_{d_v}` -/
noncomputable def Mv (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (i : Fin 13) : ℝ :=
  (prL l F i : ℝ) / 2000 - sl (l i) * Y (degL F i)

/-- All prices `M_v` are less than `5.067`. -/
theorem price_lt {l : Fin 13 → Lab} {F : Finset (Finset (Fin 13))} (hl : Incid l F) (i : Fin 13) :
    Mv l F i < 5.067 := by
  have y4 := Y4_gt; have y5 := Y5_gt; have y6 := Y6_gt
  have hH := hl.atH i; have hX := hl.atX i; have hM := hl.atM i
  unfold Mv
  generalize prL l F i = q at *
  generalize degL F i = d at *
  generalize nbX l F i = x at *
  cases hi : l i with
  | H =>
    obtain ⟨hd, hq⟩ := hH hi
    have hq' : (q : ℝ) ≤ 2 * (890 * d) := by exact_mod_cast hq
    -- at most `.89 d - .26 Y_d`
    have : (q : ℝ) / 2000 ≤ 0.89 * d := by linarith
    rcases hd with hd | hd <;> rw [hd] at this ⊢ <;> norm_num [sl] at this ⊢ <;> linarith
  | X =>
    obtain ⟨hd, hq⟩ := hX hi
    rw [hd, hq]; norm_num [sl]; linarith
  | M =>
    obtain ⟨hd, hq⟩ := hM hi
    have hq' : (q : ℝ) + 2 * (70 * x) = 2 * (1000 * d) := by
      exact_mod_cast hq
    -- `d - .72 Y_d` less `.07` per neighbor `X`
    have : (q : ℝ) / 2000 = d - 0.07 * x := by linarith
    rw [this]
    rcases hd with ⟨hd, hx⟩ | ⟨hd, hx⟩ | ⟨hd, hx⟩ <;> rw [hd, hx] <;> norm_num [sl] <;> linarith

/-- `1.46 B₁₃` less `.48 Y_d` for each `M` and `.87 Y_d` for each `X` -/
theorem left_fan : 5.07 * 0.26 < ∑ i, wt (labFan i) * Y (degL ringFanFaces i) ∧
    ∑ i, wt (labFan i) * Y (degL ringFanFaces i) =
      1.46 * B 13 - 0.48 * (Y 6 + 2 * Y 5) - 0.87 * (2 * Y 4) := by
  have hd : ∀ i, degL ringFanFaces i = (![6, 6, 4, 5, 5, 5, 5, 6, 5, 5, 5, 5, 4] : Fin 13 → ℕ) i := by
    decide +kernel
  have e : ∑ i, wt (labFan i) * Y (degL ringFanFaces i) =
      1.46 * B 13 - 0.48 * (Y 6 + 2 * Y 5) - 0.87 * (2 * Y 4) := by
    simp only [hd]
    simp [Fin.sum_univ_succ, labFan, wt, Y, B]
    ring
  refine ⟨?_, e⟩
  rw [e]; linarith [B13_gt, Y6_lt, Y5_lt, Y4_lt]

theorem left_ears1 : 5.07 * 0.26 < ∑ i, wt (labEars1 i) * Y (degL ringEars1Faces i) ∧
    ∑ i, wt (labEars1 i) * Y (degL ringEars1Faces i) =
      1.46 * B 13 - 0.48 * (Y 4 + 2 * Y 5) - 0.87 * Y 4 := by
  have hd : ∀ i, degL ringEars1Faces i =
      (![6, 6, 4, 5, 5, 5, 5, 5, 5, 5, 6, 4, 5] : Fin 13 → ℕ) i := by decide +kernel
  have e : ∑ i, wt (labEars1 i) * Y (degL ringEars1Faces i) =
      1.46 * B 13 - 0.48 * (Y 4 + 2 * Y 5) - 0.87 * Y 4 := by
    simp only [hd]
    simp [Fin.sum_univ_succ, labEars1, wt, Y, B]
    ring
  refine ⟨?_, e⟩
  rw [e]; linarith [B13_gt, Y5_lt, Y4_lt]

theorem left_ears2 : 5.07 * 0.26 < ∑ i, wt (labEars2 i) * Y (degL ringEars2Faces i) ∧
    ∑ i, wt (labEars2 i) * Y (degL ringEars2Faces i) =
      1.46 * B 13 - 0.48 * (Y 4 + 2 * Y 5) - 0.87 * Y 4 := by
  have hd : ∀ i, degL ringEars2Faces i =
      (![6, 6, 5, 4, 5, 5, 5, 5, 5, 5, 6, 5, 4] : Fin 13 → ℕ) i := by decide +kernel
  have e : ∑ i, wt (labEars2 i) * Y (degL ringEars2Faces i) =
      1.46 * B 13 - 0.48 * (Y 4 + 2 * Y 5) - 0.87 * Y 4 := by
    simp only [hd]
    simp [Fin.sum_univ_succ, labEars2, wt, Y, B]
    ring
  refine ⟨?_, e⟩
  rw [e]; linarith [B13_gt, Y5_lt, Y4_lt]

/-- `∑ w_v Y_{d_v} ≤ ∑ u_v M_v`, and the contradiction. -/
theorem ring_absurd (h2 : R2) {l : Fin 13 → Lab} {F : Finset (Finset (Fin 13))} (hl : Incid l F)
    (hw : 5.07 * 0.26 < ∑ i, wt (l i) * Y (degL F i)) {p : Fin 13 → V3} {T : SphereTri 13}
    (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) : ¬ T.IsoTo F := by
  rintro ⟨σ, h⟩
  have h1 := sum_faces h2 h hl hp hT hU
  have h3 : ∑ i, wt (l i) * Y (degL F i) ≤ ∑ i, lift p (σ i) * Mv l F i := by
    have e : ∑ i, W (l i) (lift p (σ i)) * Y (degL F i) =
        ∑ i, wt (l i) * Y (degL F i) + ∑ i, sl (l i) * lift p (σ i) * Y (degL F i) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by unfold W; ring
    have e' : ∑ i, lift p (σ i) * Mv l F i = ∑ i, (prL l F i : ℝ) / 2000 * lift p (σ i) -
        ∑ i, sl (l i) * lift p (σ i) * Y (degL F i) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by unfold Mv; ring
    linarith
  have h4 : ∑ i, lift p (σ i) * Mv l F i ≤ ∑ i, lift p (σ i) * 5.067 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (price_lt hl i).le
      (by have := hp.one_le (σ i); unfold lift; linarith)
  rw [← sum_mul, Equiv.sum_comp σ (lift p)] at h4
  unfold U at hU
  linarith

/-- **Section 1.** (R2) excludes the three rings. -/
theorem ringsImpossible (h : R2) : RingsImpossible := by
  rintro p T hp hT hU (hc | hc | hc)
  · exact ring_absurd h incid_fan left_fan.1 hp hT hU hc
  · exact ring_absurd h incid_ears1 left_ears1.1 hp hT hU hc
  · exact ring_absurd h incid_ears2 left_ears2.1 hp hT hU hc

end KeplerHand.Hex

