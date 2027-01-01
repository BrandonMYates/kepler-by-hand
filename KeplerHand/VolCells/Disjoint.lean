module

public import KeplerHand.VolCells.Defs

/-! Chapter 23, Section 1, "Cutting the union": the cells are disjoint, measurable, lie in the
union of the balls, and a cell stays away from every site which is not one of its corners and from
the midpoint of every short bond which is not one of its edges.

Argument. A cell has a centre `q` and a number `r ≤ 2`: the apex and `2` for a join cell, the
circumcentre and the squared radius `r < 2` for a tetrahedron. The function `|p - q|² - r` on the
sites, `|y - q|² + 2 - r` on the points `y` in no open ball, is nonnegative and vanishes at the
corners of the cell; for a tetrahedron this is the paper's lemma `|w - q|² ≥ 4 - r > 2`
(`simp_far`), proved from the negative inner products of the centred vectors. The difference of two
such functions is affine (`Rep.pow`). Evaluating it at a common point of two cells shows that each
function vanishes at the corners of the other cell, so the cells coincide. Comparing with
the functions centred at a site, or at the midpoint of a bond, gives explicit distances for the
last two statements. (The paper instead cones the clipped Voronoi regions; only its lemma on
circumcentres is used here.) Cells are continuous images of locally closed sets, so they are countable unions of
compact sets and are Borel. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

/-! ### Two positive combinations of vectors at obtuse angles -/

/-- `|∑ a⁺ u|² = ∑∑ a⁺ a⁻ ⟪u, u'⟫` when `∑ a u = 0`. -/
lemma split_sq (I : Finset V3) (a : V3 → ℝ) (u : V3 → V3) (h : ∑ w ∈ I, a w • u w = 0) :
    ∑ w ∈ I, max (a w) 0 • u w = ∑ w ∈ I, max (-a w) 0 • u w ∧
    ‖∑ w ∈ I, max (a w) 0 • u w‖ ^ 2 =
      ∑ w ∈ I, ∑ w' ∈ I, max (a w) 0 * max (-a w') 0 * inner ℝ (u w) (u w') := by
  have e : ∑ w ∈ I, max (a w) 0 • u w = ∑ w ∈ I, max (-a w) 0 • u w := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← sub_smul]
    congr 1
    rcases le_total 0 (a w) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  refine ⟨e, ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 2 [e]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

lemma max_mul_max (x : ℝ) : max x 0 * max (-x) 0 = 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right (a := -x) (by linarith), mul_zero]
  · rw [max_eq_right h, zero_mul]

lemma inner_of_dist {a b q : V3} : inner ℝ (a - q) (b - q) =
    (‖a - q‖ ^ 2 + ‖b - q‖ ^ 2 - ‖a - b‖ ^ 2) / 2 := by
  have h := norm_sub_sq_real (a - q) (b - q)
  rw [sub_sub_sub_cancel_right] at h
  linarith

lemma sep_sq {S : Finset V3} (hS : Separated (S : Set V3)) {a b : V3} (ha : a ∈ S) (hb : b ∈ S)
    (h : a ≠ b) : 4 ≤ ‖a - b‖ ^ 2 := by
  have := hS ha hb h
  simp only [dist_eq_norm] at this
  nlinarith

/-- The circumcentre of a small tetrahedron is farther than `√2` from every other site. -/
lemma simp_far {S T : Finset V3} (hS : Separated (S : Set V3)) (hT : T ⊆ S)
    (h4 : T.card = 4) (hA : AffineIndependent ℝ (fun w : T => (w : V3))) {o : V3} {r : ℝ}
    (hr : r < 2) (ho : ∀ w ∈ T, ‖w - o‖ ^ 2 = r) {p : V3} (hp : p ∈ S) (hpT : p ∉ T) :
    2 < ‖p - o‖ ^ 2 := by
  have top : affineSpan ℝ (Set.range (fun w : T => (w : V3))) = ⊤ := by
    apply hA.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
    simp [h4]
  have hmem : o ∈ affineSpan ℝ (Set.range (fun w : T => (w : V3))) := by rw [top]; trivial
  obtain ⟨l, hl1, hl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hmem
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hl1] at hl
  -- weights as a function on V3
  let a : V3 → ℝ := fun w => if h : w ∈ T then l ⟨w, h⟩ else 0
  have a1 : ∑ w ∈ T, a w = 1 := by
    rw [← hl1, ← Finset.sum_coe_sort T a]
    exact Finset.sum_congr rfl fun w _ => by simp [a]
  have ao : ∑ w ∈ T, a w • w = o := by
    rw [hl, ← Finset.sum_coe_sort T (fun w => a w • w)]
    exact Finset.sum_congr rfl fun w _ => by simp [a]
  have az : ∑ w ∈ T, a w • (w - o) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, a1, ao, one_smul, sub_self]
  obtain ⟨-, hsq⟩ := split_sq T a (fun w => w - o) az
  have hterm : ∀ w ∈ T, ∀ w' ∈ T,
      max (a w) 0 * max (-a w') 0 * inner ℝ (w - o) (w' - o) ≤ 0 := by
    intro w hw w' hw'
    by_cases e : w = w'
    · subst e; rw [max_mul_max, zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      rw [inner_of_dist, ho w hw, ho w' hw']
      linarith [sep_sq hS (hT hw) (hT hw') e]
  have hall : ∀ w ∈ T, ∀ w' ∈ T, max (a w) 0 * max (-a w') 0 * inner ℝ (w - o) (w' - o) = 0 := by
    have h0 : ∑ w ∈ T, ∑ w' ∈ T, max (a w) 0 * max (-a w') 0 * inner ℝ (w - o) (w' - o) = 0 :=
      le_antisymm (Finset.sum_nonpos fun w hw => Finset.sum_nonpos (hterm w hw))
        (hsq ▸ sq_nonneg _)
    intro w hw
    have := (Finset.sum_eq_zero_iff_of_nonpos
      (fun w hw => Finset.sum_nonpos (hterm w hw))).1 h0 w hw
    exact (Finset.sum_eq_zero_iff_of_nonpos (hterm w hw)).1 this
  have hpos : ∀ w ∈ T, 0 ≤ a w := by
    intro w' hw'
    by_contra hn
    push Not at hn
    have : ∀ w ∈ T, a w ≤ 0 := by
      intro w hw
      by_contra hw0
      push Not at hw0
      have ne : w ≠ w' := by rintro rfl; linarith
      have h := hall w hw w' hw'
      rw [max_eq_left hw0.le, max_eq_left (by linarith : (0 : ℝ) ≤ -a w'), inner_of_dist,
        ho w hw, ho w' hw'] at h
      have := sep_sq hS (hT hw) (hT hw') ne
      have h2 : 0 < a w * -a w' := by nlinarith
      nlinarith
    linarith [Finset.sum_nonpos this]
  -- the distance from `p`
  have key : ∑ w ∈ T, a w * ‖w - p‖ ^ 2 = r + ‖p - o‖ ^ 2 := by
    have e : ∀ w ∈ T, a w * ‖w - p‖ ^ 2 =
        a w * (r + ‖p - o‖ ^ 2) - 2 * inner ℝ (a w • (w - o)) (p - o) := by
      intro w hw
      rw [real_inner_smul_left, inner_of_dist, ho w hw]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, a1, ← Finset.mul_sum,
      ← sum_inner, az, inner_zero_left]
    ring
  have : (4 : ℝ) ≤ ∑ w ∈ T, a w * ‖w - p‖ ^ 2 := by
    calc (4 : ℝ) = ∑ w ∈ T, a w * 4 := by rw [← Finset.sum_mul, a1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
        (sep_sq hS (hT hw) hp (by rintro rfl; exact hpT hw)) (hpos w hw)
  linarith

/-! ### Cells with their centres -/

/-- `z` in the cell on `T` with centre `q`, number `r`, weights `c` at the corners in `T` and
weight `d` at the centre (`d = 0` for a tetrahedron). -/
structure Rep (S T : Finset V3) (z q : V3) (r : ℝ) (c : V3 → ℝ) (d : ℝ) : Prop where
  pos : ∀ w ∈ T, 0 < c w
  sum : ∑ w ∈ T, c w + d = 1
  eq : z = ∑ w ∈ T, c w • w + d • q
  corner : ∀ w ∈ T, ‖w - q‖ ^ 2 = r
  site : ∀ p ∈ S, r ≤ ‖p - q‖ ^ 2
  type : (0 < d ∧ r = 2 ∧ q ∈ Kset S ∧ LinearIndependent ℝ (fun w : T => (w : V3) - q)) ∨
    (d = 0 ∧ r < 2 ∧ ∀ p ∈ S, ‖p - q‖ ^ 2 = r → p ∈ T)

lemma Kset_sq {S : Finset V3} {y : V3} (hy : y ∈ Kset S) {w : V3} (hw : w ∈ S) :
    2 ≤ ‖w - y‖ ^ 2 := by
  have h := hy w hw
  rw [dist_comm, dist_eq_norm] at h
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

lemma tile_exists_rep {S T : Finset V3} (hS : Separated (S : Set V3)) (hT : T ⊆ S) {z : V3}
    (hz : z ∈ tile S T) : ∃ q r c d, Rep S T z q r c d := by
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rcases hz with ⟨y, ⟨hyK, hyT⟩, li, c, hc, hc1, rfl⟩ | ⟨⟨h4, hA, o, ρ, hρ, ho⟩, c, hc, hc1, rfl⟩
  · refine ⟨y, 2, c, 1 - ∑ w ∈ T, c w, hc, by ring, ?_, ?_, fun p hp => Kset_sq hyK hp,
      Or.inl ⟨by linarith, rfl, hyK, li⟩⟩
    · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
      abel
    · intro w hw
      rw [← dist_eq_norm, dist_comm, hyT w hw, s2]
  · have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨w₀, hw₀⟩ := hne
    have hρ0 : 0 ≤ ρ := ho w₀ hw₀ ▸ dist_nonneg
    have hr : ρ ^ 2 < 2 := by nlinarith
    have hco : ∀ w ∈ T, ‖w - o‖ ^ 2 = ρ ^ 2 := fun w hw => by rw [← dist_eq_norm, ho w hw]
    have far := fun {p} hp hpT => simp_far (p := p) hS hT h4 hA hr hco hp hpT
    refine ⟨o, ρ ^ 2, c, 0, hc, by linarith, by simp, hco, ?_, Or.inr ⟨rfl, hr, ?_⟩⟩
    · intro p hp
      by_cases hpT : p ∈ T
      · exact (hco p hpT).ge
      · linarith [far hp hpT]
    · intro p hp e
      by_contra hpT
      linarith [far hp hpT]

namespace Rep
variable {S T : Finset V3} {z q : V3} {r : ℝ} {c : V3 → ℝ} {d : ℝ}

lemma d_nonneg (R : Rep S T z q r c d) : 0 ≤ d := by
  rcases R.type with h | h
  · exact h.1.le
  · exact h.1.ge

lemma r_le (R : Rep S T z q r c d) : r ≤ 2 := by
  rcases R.type with h | h
  · exact h.2.1.le
  · exact h.2.1.le

lemma d_mul (R : Rep S T z q r c d) : d * (2 - r) = 0 := by
  rcases R.type with h | h
  · rw [h.2.1]; ring
  · rw [h.1]; ring

/-- The difference of two height functions is affine. -/
lemma pow (R : Rep S T z q r c d) (p : V3) (s : ℝ) :
    ∑ w ∈ T, c w * (‖w - p‖ ^ 2 - s) + d * (‖q - p‖ ^ 2 + 2 - s) =
      ‖p‖ ^ 2 - s - 2 * inner ℝ z p - (‖q‖ ^ 2 - r - 2 * inner ℝ z q) := by
  have e : ∀ w ∈ T, c w * (‖w - p‖ ^ 2 - s) =
      c w * (‖p‖ ^ 2 - s - (‖q‖ ^ 2 - r)) - 2 * inner ℝ (c w • w) (p - q) := by
    intro w hw
    have h := R.corner w hw
    rw [norm_sub_sq_real] at h
    rw [norm_sub_sq_real, real_inner_smul_left, inner_sub_right]
    linear_combination c w * h
  have hz : inner ℝ (∑ w ∈ T, c w • w) (p - q) = inner ℝ z (p - q) - d * inner ℝ q (p - q) := by
    rw [R.eq, inner_add_left, real_inner_smul_left]; ring
  have hs : ∑ w ∈ T, c w = 1 - d := by linarith [R.sum]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← sum_inner, hz, hs, norm_sub_sq_real q p, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq]
  linear_combination R.d_mul

/-- A second height function is nonnegative at the corners of the cell. -/
lemma nonneg_of (R : Rep S T z q r c d) (hT : T ⊆ S) {T' : Finset V3} {z' q' : V3} {r' : ℝ}
    {c' : V3 → ℝ} {d' : ℝ} (R' : Rep S T' z' q' r' c' d') :
    (∀ w ∈ T, 0 ≤ c w * (‖w - q'‖ ^ 2 - r')) ∧ 0 ≤ d * (‖q - q'‖ ^ 2 + 2 - r') := by
  refine ⟨fun w hw => mul_nonneg (R.pos w hw).le (by linarith [R'.site w (hT hw)]), ?_⟩
  exact mul_nonneg R.d_nonneg (by linarith [R'.r_le, sq_nonneg ‖q - q'‖])

/-- At a common point of two cells, the height function of the second vanishes at the corners of
the first. -/
lemma vanish (R : Rep S T z q r c d) (hT : T ⊆ S) {T' : Finset V3} (hT' : T' ⊆ S) {q' : V3}
    {r' : ℝ} {c' : V3 → ℝ} {d' : ℝ} (R' : Rep S T' z q' r' c' d') :
    (∀ w ∈ T, ‖w - q'‖ ^ 2 = r') ∧ d * (‖q - q'‖ ^ 2 + 2 - r') = 0 := by
  obtain ⟨h1, h2⟩ := R.nonneg_of hT R'
  obtain ⟨h1', h2'⟩ := R'.nonneg_of hT' R
  have e := R.pow q' r'
  have e' := R'.pow q r
  have s1 := Finset.sum_nonneg h1
  have s1' := Finset.sum_nonneg h1'
  refine ⟨fun w hw => ?_, by linarith⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (by linarith) w hw
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (R.pos w hw).ne'
  · linarith

end Rep

/-- Two join cells with one apex and a common point have the same corners. -/
lemma join_inj {S T T' : Finset V3} (hS : Separated (S : Set V3)) (hT : T ⊆ S) (hT' : T' ⊆ S)
    {z q : V3} {c c' : V3 → ℝ} {d d' : ℝ} (R : Rep S T z q 2 c d) (R' : Rep S T' z q 2 c' d')
    (li : LinearIndependent ℝ (fun w : T => (w : V3) - q))
    (li' : LinearIndependent ℝ (fun w : T' => (w : V3) - q)) : T = T' := by
  let b : V3 → ℝ := fun w => if w ∈ T then c w else 0
  let b' : V3 → ℝ := fun w => if w ∈ T' then c' w else 0
  let a : V3 → ℝ := fun w => b w - b' w
  have ext1 : ∑ w ∈ T ∪ T', b w • (w - q) = z - q := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun w _ hw => by simp [b, hw]),
      Finset.sum_congr rfl (fun w hw => by simp only [b, ite_eq_left hw] :
        ∀ w ∈ T, b w • (w - q) = c w • (w - q))]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show ∑ w ∈ T, c w = 1 - d by linarith [R.sum], R.eq]
    module
  have ext2 : ∑ w ∈ T ∪ T', b' w • (w - q) = z - q := by
    rw [← Finset.sum_subset Finset.subset_union_right (fun w _ hw => by simp [b', hw]),
      Finset.sum_congr rfl (fun w hw => by simp only [b', ite_eq_left hw] :
        ∀ w ∈ T', b' w • (w - q) = c' w • (w - q))]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show ∑ w ∈ T', c' w = 1 - d' by linarith [R'.sum], R'.eq]
    module
  have az : ∑ w ∈ T ∪ T', a w • (w - q) = 0 := by
    simp only [a, sub_smul, Finset.sum_sub_distrib, ext1, ext2, sub_self]
  obtain ⟨heq, hsq⟩ := split_sq _ a (fun w => w - q) az
  have cor : ∀ w ∈ T ∪ T', w ∈ S ∧ ‖w - q‖ ^ 2 = 2 := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact ⟨hT h, R.corner w h⟩
    · exact ⟨hT' h, R'.corner w h⟩
  have hx : ∑ w ∈ T ∪ T', max (a w) 0 • (w - q) = 0 := by
    have : ‖∑ w ∈ T ∪ T', max (a w) 0 • (w - q)‖ ^ 2 ≤ 0 := by
      rw [hsq]
      refine Finset.sum_nonpos fun w hw => Finset.sum_nonpos fun w' hw' => ?_
      by_cases e : w = w'
      · subst e; rw [max_mul_max, zero_mul]
      · refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        rw [inner_of_dist, (cor w hw).2, (cor w' hw').2]
        linarith [sep_sq hS (cor w hw).1 (cor w' hw').1 e]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  have bnn : ∀ w, 0 ≤ b w := fun w => by
    by_cases h : w ∈ T
    · simpa [b, h] using (R.pos w h).le
    · simp [b, h]
  have bnn' : ∀ w, 0 ≤ b' w := fun w => by
    by_cases h : w ∈ T'
    · simpa [b', h] using (R'.pos w h).le
    · simp [b', h]
  have p1 : ∀ w ∈ T, a w ≤ 0 := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun w _ hw => by
      have : a w ≤ 0 := by simpa [a, b, hw] using bnn' w
      rw [max_eq_right this, zero_smul])] at hx
    intro w hw
    rw [← Finset.sum_coe_sort T (fun w => max (a w) 0 • (w - q))] at hx
    have := Fintype.linearIndependent_iff.1 li (fun w => max (a w) 0) hx ⟨w, hw⟩
    exact max_eq_right_iff.1 this
  have p2 : ∀ w ∈ T', 0 ≤ a w := by
    rw [heq, ← Finset.sum_subset Finset.subset_union_right (fun w _ hw => by
      have : -a w ≤ 0 := by simpa [a, b', hw] using bnn w
      rw [max_eq_right this, zero_smul])] at hx
    intro w hw
    rw [← Finset.sum_coe_sort T' (fun w => max (-a w) 0 • (w - q))] at hx
    have := Fintype.linearIndependent_iff.1 li' (fun w => max (-a w) 0) hx ⟨w, hw⟩
    linarith [max_eq_right_iff.1 this]
  ext w
  constructor
  · intro h
    by_contra h'
    have := p1 w h
    have h2 := R.pos w h
    simp only [a, b, b', ite_eq_left h, ite_eq_right h'] at this
    linarith
  · intro h
    by_contra h'
    have := p2 w h
    have h2 := R'.pos w h
    simp only [a, b, b', ite_eq_left h, ite_eq_right h'] at this
    linarith

theorem tileDisjoint : TileDisjoint := by
  intro S hS T hT T' hT' _ _ hne
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨q, r, c, d, R⟩ := tile_exists_rep hS hT hz
  obtain ⟨q', r', c', d', R'⟩ := tile_exists_rep hS hT' hz'
  obtain ⟨v1, v2⟩ := R.vanish hT hT' R'
  obtain ⟨v1', v2'⟩ := R'.vanish hT' hT R
  apply hne
  rcases R.type with ⟨hd, hr, -, li⟩ | ⟨hd, hr, hin⟩ <;>
    rcases R'.type with ⟨hd', hr', -, li'⟩ | ⟨hd', hr', hin'⟩
  · have h := (mul_eq_zero.1 v2).resolve_left hd.ne'
    have : ‖q - q'‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have : q = q' := sub_eq_zero.1 (norm_eq_zero.1 this)
    subst this hr hr'
    exact join_inj hS hT hT' R R' li li'
  · have h := (mul_eq_zero.1 v2).resolve_left hd.ne'
    nlinarith [sq_nonneg ‖q - q'‖]
  · have h := (mul_eq_zero.1 v2').resolve_left hd'.ne'
    nlinarith [sq_nonneg ‖q' - q‖]
  · exact Finset.Subset.antisymm (fun w hw => hin' w (hT hw) (v1 w hw))
      (fun w hw => hin w (hT' hw) (v1' w hw))

theorem tileSub : TileSub := by
  intro S hS T hT hne z hz
  obtain ⟨q, r, c, d, R⟩ := tile_exists_rep hS hT hz
  by_contra hout
  have far : ∀ w ∈ T, 2 ≤ ‖w - z‖ ^ 2 := by
    intro w hw
    have : z ∈ Kset S := by
      intro w hw
      by_contra h
      exact hout (Set.mem_iUnion₂.2 ⟨w, hw, Metric.mem_ball.2 (not_le.1 h)⟩)
    exact Kset_sq this (hT hw)
  have e := R.pow z 2
  have h1 : 0 ≤ ∑ w ∈ T, c w * (‖w - z‖ ^ 2 - 2) :=
    Finset.sum_nonneg fun w hw => mul_nonneg (R.pos w hw).le (by linarith [far w hw])
  have h2 : 0 ≤ d * (‖q - z‖ ^ 2 + 2 - 2) :=
    mul_nonneg R.d_nonneg (by linarith [sq_nonneg ‖q - z‖])
  have h3 := norm_sub_sq_real z q
  rw [real_inner_self_eq_norm_sq] at e
  have h4 := R.r_le
  have h5 := sq_nonneg ‖z - q‖
  rcases R.type with ⟨hd, hr, -, li⟩ | ⟨hd, hr, -⟩
  · have : ‖z - q‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hzq : z - q = 0 := norm_eq_zero.1 this
    have h0 : ∑ w ∈ T, c w • (w - q) = 0 := by
      rw [← hzq]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [show ∑ w ∈ T, c w = 1 - d by linarith [R.sum]]
      rw [R.eq]
      module
    rw [← Finset.sum_coe_sort T (fun w => c w • (w - q))] at h0
    obtain ⟨w, hw⟩ := hne
    exact (R.pos w hw).ne' (Fintype.linearIndependent_iff.1 li (fun w => c w) h0 ⟨w, hw⟩)
  · linarith

/-! ### Distances -/

lemma exists_bound (S : Finset V3) : ∃ D : ℝ, 0 ≤ D ∧ ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ ≤ D := by
  refine ⟨∑ a ∈ S, ∑ b ∈ S, ‖a - b‖, by positivity, fun a ha b hb => ?_⟩
  calc ‖a - b‖ ≤ ∑ b ∈ S, ‖a - b‖ :=
        Finset.single_le_sum (f := fun b => ‖a - b‖) (fun _ _ => norm_nonneg _) hb
    _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b ∈ S, ‖a - b‖)
        (fun _ _ => by positivity) ha

lemma Rep.centre_near {S T : Finset V3} {z q : V3} {r : ℝ} {c : V3 → ℝ} {d : ℝ}
    (R : Rep S T z q r c d) (hT : T ⊆ S) (hne : T.Nonempty) {D : ℝ}
    (hD : ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ ≤ D) {v : V3} (hv : v ∈ S) : ‖v - q‖ ≤ D + 2 := by
  obtain ⟨w, hw⟩ := hne
  have h1 : ‖w - q‖ ≤ 2 := by
    have := R.corner w hw
    nlinarith [R.r_le, norm_nonneg (w - q)]
  calc ‖v - q‖ = ‖(v - w) + (w - q)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖v - w‖ + ‖w - q‖ := norm_add_le _ _
    _ ≤ D + 2 := add_le_add (hD v hv w (hT hw)) h1

/-- The affine difference near the centre `p` of a second height function. -/
lemma affine_at (z p q : V3) (s r : ℝ) :
    ‖p‖ ^ 2 - s - 2 * inner ℝ z p - (‖q‖ ^ 2 - r - 2 * inner ℝ z q) =
      -(‖p - q‖ ^ 2 + s - r) - 2 * inner ℝ (z - p) (p - q) := by
  rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq]
  ring

theorem tileFarSite : TileFarSite := by
  intro S hS T hT hne v hv hvT
  obtain ⟨D, hD0, hD⟩ := exists_bound S
  refine ⟨1 / (D + 2), by positivity, ?_⟩
  rw [Set.disjoint_left]
  intro z hzb hz
  obtain ⟨q, r, c, d, R⟩ := tile_exists_rep hS hT hz
  have hq := R.centre_near hT hne hD hv
  have e := R.pow v 0
  rw [affine_at] at e
  have lo : (2 : ℝ) ≤ ∑ w ∈ T, c w * (‖w - v‖ ^ 2 - 0) + d * (‖q - v‖ ^ 2 + 2 - 0) := by
    have h1 : ∑ w ∈ T, c w * 2 ≤ ∑ w ∈ T, c w * (‖w - v‖ ^ 2 - 0) :=
      Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
        (by linarith [sep_sq hS (hT hw) hv (by rintro rfl; exact hvT hw)]) (R.pos w hw).le
    have h2 : d * 2 ≤ d * (‖q - v‖ ^ 2 + 2 - 0) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖q - v‖]) R.d_nonneg
    rw [← Finset.sum_mul] at h1
    linarith [R.sum]
  have hsite := R.site v hv
  have cs : -inner ℝ (z - v) (v - q) ≤ ‖z - v‖ * ‖v - q‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hz1 : ‖z - v‖ < 1 / (D + 2) := by rw [← dist_eq_norm]; exact hzb
  have : ‖z - v‖ * ‖v - q‖ < 1 := by
    calc ‖z - v‖ * ‖v - q‖ ≤ ‖z - v‖ * (D + 2) :=
          mul_le_mul_of_nonneg_left hq (norm_nonneg _)
      _ < 1 / (D + 2) * (D + 2) := mul_lt_mul_of_pos_right hz1 (by positivity)
      _ = 1 := by field_simp
  linarith

lemma mid_sq (p u v : V3) : ‖p - midpoint ℝ u v‖ ^ 2 =
    ‖p - u‖ ^ 2 / 2 + ‖p - v‖ ^ 2 / 2 - ‖u - v‖ ^ 2 / 4 := by
  have e : p - midpoint ℝ u v = (1 / 2 : ℝ) • ((p - u) + (p - v)) := by
    rw [midpoint_eq_smul_add]
    simp only [invOf_eq_inv]
    module
  have h := parallelogram_law_with_norm ℝ (p - u) (p - v)
  rw [sub_sub_sub_cancel_left, norm_sub_rev v u] at h
  rw [e, norm_smul, mul_pow]
  norm_num
  linarith

/-- The case where the second end of the bond is not a corner. -/
lemma far_bond_aux {S : Finset V3} (hS : Separated (S : Set V3)) {T : Finset V3} (hT : T ⊆ S)
    (hne : T.Nonempty) {u v : V3} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hlt : dist u v < 2 * Real.sqrt 2) (hvT : v ∉ T) :
    ∃ ε > 0, Disjoint (Metric.ball (midpoint ℝ u v) ε) (tile S T) := by
  obtain ⟨D, hD0, hD⟩ := exists_bound S
  set m := midpoint ℝ u v with hm
  set s := ‖u - v‖ ^ 2 / 4 with hs
  have s1 : 1 ≤ s := by have := sep_sq hS hu hv huv; rw [hs]; linarith
  have s2 : s < 2 := by
    rw [dist_eq_norm] at hlt
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have : ‖u - v‖ ^ 2 < 8 := by nlinarith [norm_nonneg (u - v), Real.sqrt_nonneg 2]
    rw [hs]; linarith
  have hmu : ‖u - m‖ ^ 2 = s := by
    rw [hm, mid_sq, sub_self, norm_zero, hs]; ring
  have hmv : ‖v - m‖ ^ 2 = s := by
    rw [hm, mid_sq, sub_self, norm_zero, norm_sub_rev v u, hs]; ring
  have hmu1 : 1 ≤ ‖u - m‖ := by nlinarith [norm_nonneg (u - m)]
  have hmu2 : ‖u - m‖ ≤ 2 := by nlinarith [norm_nonneg (u - m)]
  set M := D + 4 with hM
  have hM0 : 0 < M := by positivity
  set δ := 4 - 2 * s with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨min (1 / 2) (δ / (4 * M ^ 2)), by positivity, ?_⟩
  rw [Set.disjoint_left]
  intro z hzb hz
  obtain ⟨q, r, c, d, R⟩ := tile_exists_rep hS hT hz
  rw [Metric.mem_ball, dist_eq_norm] at hzb
  have hz1 := hzb.trans_le (min_le_left _ _)
  have hz2 := hzb.trans_le (min_le_right _ _)
  have huq : ‖u - q‖ ≤ D + 2 := R.centre_near hT hne hD hu
  -- the weight off `u`
  set t := ∑ w ∈ T.erase u, c w + d with ht
  have t0 : 0 ≤ t := add_nonneg
    (Finset.sum_nonneg fun w hw => (R.pos w (Finset.mem_of_mem_erase hw)).le) R.d_nonneg
  have zu : ‖z - u‖ ≤ t * M := by
    have e : z - u = ∑ w ∈ T.erase u, c w • (w - u) + d • (q - u) := by
      rw [Finset.sum_erase _ (by simp)]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [show ∑ w ∈ T, c w = 1 - d by linarith [R.sum], R.eq]
      module
    rw [e, ht, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun w hw => ?_)) ?_)
    · have hw' := Finset.mem_of_mem_erase hw
      rw [norm_smul, Real.norm_of_nonneg (R.pos w hw').le]
      exact mul_le_mul_of_nonneg_left (by linarith [hD w (hT hw') u hu]) (R.pos w hw').le
    · rw [norm_smul, Real.norm_of_nonneg R.d_nonneg, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (by linarith) R.d_nonneg
  have zu' : 1 / 2 ≤ t * M := by
    have : ‖u - m‖ ≤ ‖z - u‖ + ‖z - m‖ := by
      calc ‖u - m‖ = ‖(z - m) - (z - u)‖ := by rw [sub_sub_sub_cancel_left]
        _ ≤ ‖z - m‖ + ‖z - u‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith
  -- lower bound for the height function of the midpoint
  have e := R.pow m s
  rw [affine_at] at e
  have lo : t * δ ≤ ∑ w ∈ T, c w * (‖w - m‖ ^ 2 - s) + d * (‖q - m‖ ^ 2 + 2 - s) := by
    have h1 : ∑ w ∈ T.erase u, c w * δ ≤ ∑ w ∈ T, c w * (‖w - m‖ ^ 2 - s) := by
      rw [← Finset.sum_erase T (a := u) (f := fun w => c w * (‖w - m‖ ^ 2 - s))
        (by simp [hmu])]
      refine Finset.sum_le_sum fun w hw => ?_
      have hw' := Finset.mem_of_mem_erase hw
      refine mul_le_mul_of_nonneg_left ?_ (R.pos w hw').le
      have a1 := sep_sq hS (hT hw') hu (Finset.ne_of_mem_erase hw)
      have a2 := sep_sq hS (hT hw') hv (by rintro rfl; exact hvT hw')
      rw [hm, mid_sq, hδ]; linarith
    have h2 : d * δ ≤ d * (‖q - m‖ ^ 2 + 2 - s) := by
      rcases R.type with ⟨-, -, hK, -⟩ | ⟨hd, -⟩
      · refine mul_le_mul_of_nonneg_left ?_ R.d_nonneg
        have a1 := Kset_sq hK hu
        have a2 := Kset_sq hK hv
        rw [norm_sub_rev] at a1 a2
        rw [hm, mid_sq, hδ]; linarith
      · rw [hd]; simp
    rw [ht, add_mul, Finset.sum_mul]
    exact add_le_add h1 h2
  have hneg : 0 ≤ ‖m - q‖ ^ 2 + s - r := by
    have h1 := R.site u hu
    have h2 := R.site v hv
    have := mid_sq q u v
    rw [← hm, norm_sub_rev q m, norm_sub_rev q u, norm_sub_rev q v] at this
    linarith
  have hmq : ‖m - q‖ ≤ M := by
    calc ‖m - q‖ = ‖(u - q) - (u - m)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ ‖u - q‖ + ‖u - m‖ := norm_sub_le _ _
      _ ≤ M := by linarith
  have cs : -inner ℝ (z - m) (m - q) ≤ ‖z - m‖ * ‖m - q‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have up : t * δ ≤ 2 * (‖z - m‖ * M) := by
    have := mul_le_mul_of_nonneg_left hmq (norm_nonneg (z - m))
    linarith
  have h3 : ‖z - m‖ * (4 * M ^ 2) < δ := (lt_div_iff₀ (by positivity)).1 hz2
  have h4 : t * δ * M ≤ 2 * (‖z - m‖ * M) * M := mul_le_mul_of_nonneg_right up hM0.le
  have h5 : 1 / 2 * δ ≤ t * M * δ := mul_le_mul_of_nonneg_right zu' hδ0.le
  nlinarith

theorem tileFarBond : TileFarBond := by
  intro S hS T hT hne u hu v hv huv hlt hnot
  by_cases h : v ∈ T
  · have h' : u ∉ T := fun h' => hnot ⟨h', h⟩
    rw [midpoint_comm]
    exact far_bond_aux hS hT hne hv hu huv.symm (by rwa [dist_comm]) h'
  · exact far_bond_aux hS hT hne hu hv huv hlt h

/-! ### Measurability -/

/-- A continuous image of a locally closed set in a finite dimensional space is Borel. -/
lemma meas_image {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {s : Set X} (hs : IsLocallyClosed s) {f : X → V3}
    (hf : Continuous f) : MeasurableSet (f '' s) := by
  have := hs.locallyCompactSpace
  have h1 : IsSigmaCompact s := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  obtain ⟨K, hK, e⟩ := h1.image hf
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

lemma sum_ext_fun {M : Type*} [AddCommMonoid M] (T : Finset V3) (c : T → ℝ) (F : ℝ → V3 → M) :
    ∑ w ∈ T, F (if h : w ∈ T then c ⟨w, h⟩ else 0) w = ∑ w : T, F (c w) w := by
  rw [← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun w _ => by simp

lemma meas_join (S T : Finset V3) : MeasurableSet (joinCell S T) := by
  let f : V3 × (T → ℝ) → V3 := fun x => x.1 + ∑ w : T, x.2 w • ((w : V3) - x.1)
  let A : Set (V3 × (T → ℝ)) := {x | x.1 ∈ Apex S T}
  let O : Set (V3 × (T → ℝ)) := {x | LinearIndependent ℝ (fun w : T => (w : V3) - x.1)} ∩
    ({x | ∀ w, 0 < x.2 w} ∩ {x | ∑ w, x.2 w < 1})
  have hA : IsClosed A := by
    have : IsClosed (Apex S T) := by
      have e : Apex S T = (⋂ w ∈ S, {y | Real.sqrt 2 ≤ dist y w}) ∩
          ⋂ w ∈ T, {y | dist y w = Real.sqrt 2} := by
        ext y; simp [Apex, Kset]
      rw [e]
      exact (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_biInter fun w _ => isClosed_eq (by fun_prop) continuous_const)
    exact this.preimage continuous_fst
  have hO : IsOpen O := by
    have h3 : IsOpen {x : V3 × (T → ℝ) | ∑ w, x.2 w < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    refine IsOpen.inter ?_ (IsOpen.inter ?_ h3)
    · exact (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (ι := T) (E := V3)).preimage
        (f := fun x : V3 × (T → ℝ) => fun w : T => (w : V3) - x.1) (by fun_prop)
    · have : {x : V3 × (T → ℝ) | ∀ w, 0 < x.2 w} = ⋂ w, {x | 0 < x.2 w} := by ext; simp
      exact this ▸ isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (by fun_prop)
  have e : joinCell S T = f '' (O ∩ A) := by
    ext z
    constructor
    · rintro ⟨y, hy, li, c, hc, hc1, rfl⟩
      refine ⟨(y, fun w => c w), ⟨⟨li, fun w => hc w w.2, ?_⟩, hy⟩, ?_⟩
      · simpa only [Set.mem_ofPred_eq, Finset.sum_coe_sort T c] using hc1
      · simp only [f]
        rw [Finset.sum_coe_sort T (fun w => c w • (w - y))]
    · rintro ⟨⟨y, c⟩, ⟨⟨li, hc, hc1⟩, hy⟩, rfl⟩
      refine ⟨y, hy, li, fun w => if h : w ∈ T then c ⟨w, h⟩ else 0, fun w hw => ?_, ?_, ?_⟩
      · simpa [hw] using hc ⟨w, hw⟩
      · rw [sum_ext_fun T c (fun a _ => a)]; exact hc1
      · rw [sum_ext_fun T c (fun a w => a • (w - y))]
  rw [e]
  exact meas_image (hO.isLocallyClosed.inter hA.isLocallyClosed) (by fun_prop)

lemma meas_simp (T : Finset V3) : MeasurableSet (simpCell T) := by
  by_cases h4 : Small4 T
  swap
  · have : simpCell T = ∅ := by ext z; simp [simpCell, h4]
    rw [this]; exact MeasurableSet.empty
  let f : (T → ℝ) → V3 := fun x => ∑ w : T, x w • (w : V3)
  have hO : IsOpen {x : T → ℝ | ∀ w, 0 < x w} := by
    have : {x : T → ℝ | ∀ w, 0 < x w} = ⋂ w, {x | 0 < x w} := by ext; simp
    exact this ▸ isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (by fun_prop)
  have hA : IsClosed {x : T → ℝ | ∑ w, x w = 1} := isClosed_eq (by fun_prop) continuous_const
  have e : simpCell T = f '' ({x : T → ℝ | ∀ w, 0 < x w} ∩ {x : T → ℝ | ∑ w, x w = 1}) := by
    ext z
    constructor
    · rintro ⟨-, c, hc, hc1, rfl⟩
      refine ⟨fun w => c w, ⟨fun w => hc w w.2, ?_⟩, ?_⟩
      · simpa only [Set.mem_ofPred_eq, Finset.sum_coe_sort T c] using hc1
      · simp only [f]
        rw [Finset.sum_coe_sort T (fun w => c w • w)]
    · rintro ⟨c, ⟨hc, hc1⟩, rfl⟩
      refine ⟨h4, fun w => if h : w ∈ T then c ⟨w, h⟩ else 0, fun w hw => ?_, ?_, ?_⟩
      · simpa [hw] using hc ⟨w, hw⟩
      · rw [sum_ext_fun T c (fun a _ => a)]; exact hc1
      · rw [sum_ext_fun T c (fun a w => a • w)]
  rw [e]
  exact meas_image (hO.isLocallyClosed.inter hA.isLocallyClosed) (by fun_prop)

theorem tileMeas : TileMeas := fun S _ T _ _ => (meas_join S T).union (meas_simp T)

end
end KeplerHand.Vol
