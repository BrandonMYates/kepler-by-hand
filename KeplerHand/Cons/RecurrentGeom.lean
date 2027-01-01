/-
The steps of the proof of Corollary 24.3 that concern convergence and the periodic Barlow packings `W_j`.

* `Conv`            : `V_j → V` in the sense `d_L(V_j, V) → 0` for every `L`, written with inequalities;
* `Conv.unique`, `Conv.shift`, `Conv.const_shift` : uniqueness of limits, and translates by convergent vectors;
* `Frame.per j`     : the layers of `W` from `-j` to `j` with "their `2j` successive offsets" repeated periodically;
* `Frame.per_conv`  : `W_j → W`;
* `Frame.per_period`: `W_j` is preserved by `a`, `b` and "the sum of the offsets over one period, together with the
  vertical displacement";
* `limit_of_periodic` : "The limits of a periodic packing are its translates".
-/
module

public import KeplerHand.Cons.BarlowCount
public import KeplerHand.Contracts.Cons

@[expose] public section

open Real Metric Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace KeplerHand.Cons

noncomputable section

theorem rec_mem_shift {V : Set V3} {x w : V3} : w ∈ shift V x ↔ w + x ∈ V := Iff.rfl

theorem rec_shift_eq_image (V : Set V3) (x : V3) : shift V x = (IsometryEquiv.subRight x) '' V := by
  ext w
  constructor
  · intro h; exact ⟨w + x, h, by simp⟩
  · rintro ⟨v, hv, rfl⟩; simpa [rec_mem_shift] using hv

theorem rec_shift_shift (V : Set V3) (x y : V3) : shift (shift V x) y = shift V (x + y) := by
  ext w; simp only [rec_mem_shift]; rw [show w + y + x = w + (x + y) by abel]

theorem rec_shift_zero (V : Set V3) : shift V 0 = V := by ext w; simp [rec_mem_shift]

theorem rec_infDist_shift (V : Set V3) (x z : V3) : infDist z (shift V x) = infDist (z + x) V := by
  rw [rec_shift_eq_image, ← infDist_image (IsometryEquiv.subRight x).isometry (x := z + x)]
  simp

theorem rec_shift_nonempty {V : Set V3} (h : V.Nonempty) (x : V3) : (shift V x).Nonempty := by
  rw [rec_shift_eq_image]; exact h.image _

theorem rec_shift_closed {V : Set V3} (h : IsClosed V) (x : V3) : IsClosed (shift V x) := by
  rw [rec_shift_eq_image]; exact (IsometryEquiv.subRight x).toHomeomorph.isClosedMap V h

theorem rec_shift_separated {V : Set V3} (h : Separated V) (x : V3) : Separated (shift V x) := by
  intro u hu v hv hne
  have := h hu hv (fun e => hne (add_right_cancel e))
  simpa using this

theorem rec_closed_of_separated {V : Set V3} (h : Separated V) : IsClosed V :=
  Metric.isClosed_of_pairwise_le_dist two_pos h

/-- `d_L(V_j, V) → 0` for every `L`. -/
def Conv (V : ℕ → Set V3) (W : Set V3) : Prop :=
  ∀ L ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z : V3, ‖z‖ ≤ L → |infDist z (V j) - infDist z W| ≤ ε

/-- `Conv` is the convergence of the text. -/
theorem converges_iff_conv {V : ℕ → Set V3} {W : Set V3} : Converges V W ↔ Conv V W := by
  have bdd : ∀ (L : ℝ) (A B : Set V3),
      BddAbove (Set.range fun z : closedBall (0 : V3) L => |infDist (z : V3) A - infDist (z : V3) B|) := by
    intro L A B
    have := (isCompact_closedBall (0 : V3) L).bddAbove_image (f := fun z => |infDist z A - infDist z B|)
      (by fun_prop)
    rwa [Set.image_eq_range] at this
  have nn : ∀ (L : ℝ) (A B : Set V3), 0 ≤ dL L A B := fun L A B => Real.iSup_nonneg fun z => abs_nonneg _
  constructor
  · intro h L ε hε
    have h1 := h (max L 1) (by positivity)
    filter_upwards [(Metric.tendsto_nhds.1 h1) ε hε] with j hj z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (nn _ _ _)] at hj
    exact (le_ciSup (bdd (max L 1) (V j) W) ⟨z, mem_closedBall_zero_iff.2 (hz.trans (le_max_left _ _))⟩).trans hj.le
  · intro h L hL
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h L (ε / 2) (by linarith)] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (nn _ _ _)]
    have : Nonempty (closedBall (0 : V3) L) := ⟨⟨0, by simp [hL.le]⟩⟩
    have : dL L (V j) W ≤ ε / 2 := ciSup_le fun z => hj z (mem_closedBall_zero_iff.1 z.2)
    linarith

theorem Conv.tendsto {V : ℕ → Set V3} {W : Set V3} (h : Conv V W) (z : V3) :
    Tendsto (fun j => infDist z (V j)) atTop (𝓝 (infDist z W)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h ‖z‖ (ε / 2) (by linarith))
  exact ⟨N, fun j hj => by rw [Real.dist_eq]; linarith [hN j hj.le z le_rfl]⟩

theorem Conv.unique {V : ℕ → Set V3} {W W' : Set V3} (h : Conv V W) (h' : Conv V W')
    (hW : IsClosed W) (hW' : IsClosed W') (nW : W.Nonempty) (nW' : W'.Nonempty) : W = W' := by
  have e : ∀ z, infDist z W = infDist z W' := fun z => tendsto_nhds_unique (h.tendsto z) (h'.tendsto z)
  ext z
  rw [hW.mem_iff_infDist_zero nW, hW'.mem_iff_infDist_zero nW', e]

theorem Conv.sub {V : ℕ → Set V3} {W : Set V3} (h : Conv V W) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Conv (fun j => V (φ j)) W := fun L ε hε => hφ.tendsto_atTop.eventually (h L ε hε)

/-- "after bounded translations": if `V_j → W` and `c_j → c` then `V_j - c_j → W - c`. -/
theorem Conv.shift {V : ℕ → Set V3} {W : Set V3} (h : Conv V W) {c : ℕ → V3} {c₀ : V3}
    (hc : Tendsto c atTop (𝓝 c₀)) : Conv (fun j => shift (V j) (c j)) (shift W c₀) := by
  intro L ε hε
  filter_upwards [h (L + ‖c₀‖ + 1) (ε / 2) (by linarith),
    Metric.tendsto_nhds.1 hc (min (ε / 2) 1) (by positivity)] with j h1 h2 z hz
  rw [rec_infDist_shift, rec_infDist_shift]
  have h2a := h2.trans_le (min_le_left _ _)
  have h2b := h2.trans_le (min_le_right _ _)
  have hcj : ‖c j‖ ≤ ‖c₀‖ + 1 := by
    have := norm_sub_norm_le (c j) c₀
    rw [dist_eq_norm] at h2b; linarith
  have h3 := h1 (z + c j) (by linarith [norm_add_le z (c j)])
  have h4 : |infDist (z + c j) W - infDist (z + c₀) W| ≤ ε / 2 := by
    have := (lipschitz_infDist_pt W).dist_le_mul (z + c j) (z + c₀)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_add_left] at this
    linarith
  calc _ = |(infDist (z + c j) (V j) - infDist (z + c j) W) + (infDist (z + c j) W - infDist (z + c₀) W)| := by
        congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ ε := by linarith

theorem Conv.const (V : Set V3) : Conv (fun _ => V) V := by
  intro L ε hε; exact Eventually.of_forall fun j z _ => by simp [hε.le]

/-- `W` is a limit of `V`: the limit of a sequence of translates of `V`. -/
def LimitOf (V W : Set V3) : Prop := ∃ x : ℕ → V3, Conv (fun j => Cons.shift V (x j)) W

/-- Sets that agree on a large ball and have centers near every point have the same distance functions. -/
theorem infDist_eq_of_agree {V W : Set V3} {L : ℝ}
    (hV : ∀ z, ∃ v ∈ V, dist z v ≤ √2) (hW : ∀ z, ∃ v ∈ W, dist z v ≤ √2)
    (h : ∀ v, ‖v‖ ≤ L + 3 → (v ∈ V ↔ v ∈ W)) {z : V3} (hz : ‖z‖ ≤ L) : infDist z V = infDist z W := by
  have s2 : √2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have key : ∀ A B : Set V3, (∀ z, ∃ v ∈ A, dist z v ≤ √2) → (∀ v, ‖v‖ ≤ L + 3 → v ∈ A → v ∈ B) →
      infDist z B ≤ infDist z A := by
    intro A B hA hAB
    obtain ⟨v₀, hv₀, hd⟩ := hA z
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have : infDist z A < min 3 (infDist z A + ε) :=
      lt_min (by linarith [infDist_le_dist_of_mem (x := z) hv₀]) (by linarith)
    obtain ⟨v, hv, hvd⟩ := (infDist_lt_iff ⟨v₀, hv₀⟩).1 this
    have h3 := hvd.trans_le (min_le_left _ _)
    have h4 := hvd.trans_le (min_le_right _ _)
    refine (infDist_le_dist_of_mem (hAB v ?_ hv)).trans_lt h4
    have := norm_sub_norm_le v z
    rw [dist_comm, dist_eq_norm] at h3
    linarith
  exact le_antisymm (key W V hW fun v hv => (h v hv).2) (key V W hV fun v hv => (h v hv).1)

namespace Frame

variable (F : Frame)

/-- Translates of Barlow packings are Barlow packings. -/
def translate (x : V3) : Frame := { F with p := F.p - x }

theorem centers_translate (x : V3) : (F.translate x).centers = Cons.shift F.centers x := by
  ext w
  simp only [rec_mem_shift, centers, Set.mem_range]
  refine exists_congr fun q => ?_
  have : (F.translate x).pt q = F.pt q - x := by simp only [pt, translate, T]; abel
  rw [this, sub_eq_iff_eq_add]

/-- The offsets of the layers `-j, …, j`, repeated with period `2j`. -/
def perT (j : ℕ) (k : ℤ) : ℤ :=
  F.t ((k + j) % (2 * j) - j) + (k + j) / (2 * j) * (F.t j - F.t (-j))

theorem perT_step {j : ℕ} (hj : 0 < j) (k : ℤ) :
    F.perT j (k + 1) = F.perT j k + 1 ∨ F.perT j (k + 1) = F.perT j k - 1 := by
  have h2 : (0 : ℤ) < 2 * j := by omega
  have e := Int.emod_add_mul_ediv (k + j) (2 * j)
  have r0 := Int.emod_nonneg (k + j) h2.ne'
  have r1 := Int.emod_lt_of_pos (k + j) h2
  set r := (k + j) % (2 * j)
  set q := (k + j) / (2 * j)
  have hk : F.perT j k = F.t (r - j) + q * (F.t j - F.t (-j)) := rfl
  by_cases h : r + 1 < 2 * j
  · have h1 : (k + 1 + j) / (2 * j) = q ∧ (k + 1 + j) % (2 * j) = r + 1 :=
      (Int.ediv_emod_unique h2).2 ⟨by linarith, by omega, h⟩
    have : F.perT j (k + 1) = F.t (r - j + 1) + q * (F.t j - F.t (-j)) := by
      rw [perT, h1.1, h1.2]; congr 2; ring
    rw [this, hk]
    rcases F.ht (r - j) with h | h <;> rw [h] <;> omega
  · have hr : r = 2 * j - 1 := by omega
    have h1 : (k + 1 + j) / (2 * j) = q + 1 ∧ (k + 1 + j) % (2 * j) = 0 :=
      (Int.ediv_emod_unique h2).2 ⟨by linarith, le_rfl, h2⟩
    have h3 : F.perT j (k + 1) = F.t (r - j + 1) + q * (F.t j - F.t (-j)) := by
      rw [perT, h1.1, h1.2, zero_sub, hr, show (2 * j - 1 - j + 1 : ℤ) = j by ring]; ring
    rw [h3, hk]
    rcases F.ht (r - j) with h | h <;> rw [h] <;> omega

/-- The Barlow packing `W_j`. -/
def per (j : ℕ) (hj : 0 < j) : Frame := { F with t := F.perT j, ht := F.perT_step hj }

theorem perT_eq {j : ℕ} (hj : 0 < j) {k : ℤ} (h1 : -j ≤ k) (h2 : k ≤ j) : F.perT j k = F.t k := by
  have h0 : (0 : ℤ) < 2 * j := by omega
  rcases h2.lt_or_eq with h | rfl
  · rw [perT, Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp
  · rw [perT, show (j + j : ℤ) = 2 * j by ring, Int.emod_self, Int.ediv_self h0.ne']
    simp

/-- "`W_j` agrees with `W` in the layers from `-j` to `j`". -/
theorem per_pt {j : ℕ} (hj : 0 < j) (m l : ℤ) {k : ℤ} (h1 : -j ≤ k) (h2 : k ≤ j) :
    (F.per j hj).pt (m, l, k) = F.pt (m, l, k) := by
  simp only [pt, per, T, F.perT_eq hj h1 h2]

/-- A center close to the base point lies in a layer with small number. -/
theorem layer_le (q : ℤ × ℤ × ℤ) : |(q.2.2 : ℝ)| ≤ ‖F.pt q - F.p‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg _)
  rw [pt, add_sub_cancel_left, norm_T_sq]
  set x : ℝ := q.1 + F.t q.2.2 / 3
  set y : ℝ := q.2.1 + F.t q.2.2 / 3
  nlinarith [sq_nonneg (2 * x + y), sq_nonneg y, sq_nonneg (q.2.2 : ℝ)]

/-- `W_j → W`. -/
theorem per_conv : Conv (fun j => (F.per (j + 1) j.succ_pos).centers) F.centers := by
  intro L ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (L + 3 + ‖F.p‖)
  filter_upwards [eventually_ge_atTop N] with j hj z hz
  have hjN : (N : ℝ) ≤ j := by exact_mod_cast hj
  have key : ∀ G : Frame, G.p = F.p → ∀ q : ℤ × ℤ × ℤ, ‖G.pt q‖ ≤ L + 3 →
      -((j + 1 : ℕ) : ℤ) ≤ q.2.2 ∧ q.2.2 ≤ ((j + 1 : ℕ) : ℤ) := by
    intro G hG q hq
    have h1 := G.layer_le q
    have h2 := norm_sub_le (G.pt q) G.p
    rw [hG] at h1 h2
    have h3 := abs_le.1 (h1.trans h2)
    have h4 : (q.2.2 : ℝ) ≤ ((j + 1 : ℕ) : ℤ) := by push_cast; linarith [h3.2]
    have h5 : ((-((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ q.2.2 := by push_cast; linarith [h3.1]
    exact ⟨by exact_mod_cast h5, by exact_mod_cast h4⟩
  rw [infDist_eq_of_agree (Frame.exists_near _) F.exists_near _ hz, sub_self, abs_zero]
  · exact hε.le
  · intro v hv
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨h1, h2⟩ := key (F.per (j + 1) j.succ_pos) rfl q hv
      exact ⟨q, (F.per_pt j.succ_pos q.1 q.2.1 h1 h2).symm⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨h1, h2⟩ := key F rfl q hv
      exact ⟨q, F.per_pt j.succ_pos q.1 q.2.1 h1 h2⟩

/-- The sum of the offsets over one period, together with the vertical displacement. -/
def perVec (j : ℕ) : V3 := F.T ((F.t j - F.t (-j)) / 3) ((F.t j - F.t (-j)) / 3) (2 * j)

theorem perT_add {j : ℕ} (hj : 0 < j) (k : ℤ) :
    F.perT j (k + 2 * j) = F.perT j k + (F.t j - F.t (-j)) := by
  have h0 : (2 * j : ℤ) ≠ 0 := by omega
  rw [perT, perT, show k + 2 * j + j = (k + j) + 2 * j by ring, Int.add_emod_right,
    Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self h0]
  ring

theorem per_a (v : V3) : v + F.a ∈ F.centers ↔ v ∈ F.centers := by
  constructor
  · rintro ⟨⟨m, l, k⟩, h⟩
    refine ⟨(m - 1, l, k), ?_⟩
    rw [← sub_eq_iff_eq_add] at h
    rw [← h]; simp only [pt, T]; push_cast; module
  · rintro ⟨⟨m, l, k⟩, rfl⟩
    refine ⟨(m + 1, l, k), ?_⟩
    simp only [pt, T]; push_cast; module

theorem per_b (v : V3) : v + F.b ∈ F.centers ↔ v ∈ F.centers := by
  constructor
  · rintro ⟨⟨m, l, k⟩, h⟩
    refine ⟨(m, l - 1, k), ?_⟩
    rw [← sub_eq_iff_eq_add] at h
    rw [← h]; simp only [pt, T]; push_cast; module
  · rintro ⟨⟨m, l, k⟩, rfl⟩
    refine ⟨(m, l + 1, k), ?_⟩
    simp only [pt, T]; push_cast; module

theorem per_c {j : ℕ} (hj : 0 < j) (v : V3) :
    v + F.perVec j ∈ (F.per j hj).centers ↔ v ∈ (F.per j hj).centers := by
  have e : ∀ m l k : ℤ, (F.per j hj).pt (m, l, k + 2 * j) = (F.per j hj).pt (m, l, k) + F.perVec j := by
    intro m l k
    have := F.perT_add hj k
    simp only [pt, T, per, perVec, this]
    push_cast; module
  constructor
  · rintro ⟨⟨m, l, k⟩, h⟩
    refine ⟨(m, l, k - 2 * j), ?_⟩
    have := e m l (k - 2 * j)
    rw [sub_add_cancel, h] at this
    exact (add_right_cancel this).symm
  · rintro ⟨⟨m, l, k⟩, rfl⟩
    exact ⟨(m, l, k + 2 * j), e m l k⟩

/-- The three periods are independent. -/
theorem per_indep {j : ℕ} (hj : 0 < j) : LinearIndependent ℝ ![F.a, F.b, F.perVec j] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ((F.t j : ℝ) - F.t (-j)) / 3 := ⟨_, rfl⟩
  have h0 : F.T (g 0 + g 2 * s) (g 1 + g 2 * s) (g 2 * (2 * j)) = F.T 0 0 0 := by
    have : F.T 0 0 0 = 0 := by simp [T]
    rw [this, ← hg, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, perVec, T, ← hs]
    module
  obtain ⟨h1, h2, h3⟩ := F.T_inj h0
  have hj' : (2 * j : ℝ) ≠ 0 := by positivity
  have g2 : g 2 = 0 := (mul_eq_zero.1 h3).resolve_right hj'
  rw [g2] at h1 h2
  intro i; fin_cases i
  · simpa using h1
  · simpa using h2
  · exact g2

end Frame

/-- Invariance under a translation gives invariance under its multiples. -/
theorem rec_shift_zsmul {V : Set V3} {u : V3} (h : ∀ v, v + u ∈ V ↔ v ∈ V) (n : ℤ) (v : V3) :
    v + n • u ∈ V ↔ v ∈ V := by
  induction n using Int.induction_on generalizing v with
  | zero => simp
  | succ i ih => rw [add_smul, one_smul, ← add_assoc, h, ih]
  | pred i ih => rw [← ih v, ← h (v + (-(i : ℤ) - 1) • u)]; congr! 1; module

/-- "The limits of a periodic packing are its translates." -/
theorem limit_of_periodic {V W : Set V3} (hV : V.Nonempty) (cV : IsClosed V) (hW : W.Nonempty) (cW : IsClosed W)
    {u : Fin 3 → V3} (hu : LinearIndependent ℝ u) (hp : ∀ i v, v + u i ∈ V ↔ v ∈ V) (h : LimitOf V W) :
    ∃ x, W = shift V x := by
  obtain ⟨x, hx⟩ := h
  let B : Module.Basis (Fin 3) ℝ V3 := basisOfLinearIndependentOfCardEqFinrank hu (by simp)
  have hB : ∀ i, B i = u i := fun i => by simp [B]
  -- reduce `x_j` modulo the periods
  let y : ℕ → V3 := fun j => ∑ i, Int.fract (B.repr (x j) i) • u i
  have hxy : ∀ j, shift V (x j) = shift V (y j) := by
    intro j
    have e : x j = y j + ∑ i, ⌊B.repr (x j) i⌋ • u i := by
      conv_lhs => rw [← B.sum_repr (x j)]
      simp only [y, hB]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, Int.fract_add_floor]
    ext w
    rw [rec_mem_shift, rec_mem_shift, e, Fin.sum_univ_three]
    rw [show w + (y j + (⌊B.repr (x j) 0⌋ • u 0 + ⌊B.repr (x j) 1⌋ • u 1 + ⌊B.repr (x j) 2⌋ • u 2)) =
      w + y j + ⌊B.repr (x j) 0⌋ • u 0 + ⌊B.repr (x j) 1⌋ • u 1 + ⌊B.repr (x j) 2⌋ • u 2 by abel]
    rw [rec_shift_zsmul (hp 2), rec_shift_zsmul (hp 1), rec_shift_zsmul (hp 0)]
  have hb : ∀ j, y j ∈ closedBall (0 : V3) (∑ i, ‖u i‖) := by
    intro j
    rw [mem_closedBall_zero_iff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  obtain ⟨c, -, φ, hφ, hc⟩ := (isCompact_closedBall (0 : V3) _).tendsto_subseq hb
  refine ⟨c, ?_⟩
  have h1 : Conv (fun j => shift V (y (φ j))) W := by
    have := hx.sub hφ
    simpa only [hxy] using this
  have h2 : Conv (fun j => shift V (y (φ j))) (shift V c) := (Conv.const V).shift hc
  refine h1.unique h2 cW ?_ hW (rec_shift_nonempty hV c)
  exact rec_shift_closed cV c

/-- A periodic packing is a limit of each of its limits. -/
theorem recurrent_of_periodic {V W : Set V3} (hV : V.Nonempty) (cV : IsClosed V) (hW : W.Nonempty)
    (cW : IsClosed W) {u : Fin 3 → V3} (hu : LinearIndependent ℝ u) (hp : ∀ i v, v + u i ∈ V ↔ v ∈ V)
    (h : LimitOf V W) : LimitOf W V := by
  obtain ⟨x, rfl⟩ := limit_of_periodic hV cV hW cW hu hp h
  refine ⟨fun _ => -x, ?_⟩
  simp only [rec_shift_shift, add_neg_cancel, rec_shift_zero]
  exact Conv.const V

/-! ### `Frame` and `IsBarlow` -/

theorem Frame.isBarlow (F : Frame) : IsBarlow F.centers := by
  refine ⟨F.p, F.a, F.b, F.n, F.t, F.ha, F.hb, F.hab, F.hn, F.han, F.hbn, F.ht, ?_⟩
  ext x
  simp only [Frame.centers, Set.mem_range, Prod.exists, Set.mem_ofPred_eq, Frame.pt, Frame.T]
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k => ?_
  rw [eq_comm]
  refine Eq.congr_right ?_
  module

theorem exists_frame {V : Set V3} (h : IsBarlow V) : ∃ F : Frame, F.centers = V := by
  obtain ⟨o, a, b, n, s, ha, hb, hab, hn, han, hbn, hs, rfl⟩ := h
  refine ⟨⟨o, a, b, n, s, ha, hb, hab, hn, han, hbn, hs⟩, ?_⟩
  ext x
  simp only [Frame.centers, Set.mem_range, Prod.exists, Set.mem_ofPred_eq, Frame.pt, Frame.T]
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k => ?_
  rw [eq_comm]
  refine Eq.congr_right ?_
  module

theorem barlow_shift {V : Set V3} (h : IsBarlow V) (x : V3) : IsBarlow (shift V x) := by
  obtain ⟨F, rfl⟩ := exists_frame h
  rw [← F.centers_translate]; exact Frame.isBarlow _

/-- A limit of Barlow packings is a Barlow packing: "Translates of `W` are Barlow packings with a center within
`√2` of the origin, so Lemma 24.2, after bounded translations, shows that `V` is a Barlow packing." -/
theorem barlow_of_conv (compact : Compact3) (G : ℕ → Set V3) (hG : ∀ j, IsBarlow (G j)) {V : Set V3}
    (hV : V.Nonempty) (cV : IsClosed V) (h : Conv G V) : IsBarlow V := by
  have near : ∀ j, ∃ v ∈ G j, dist 0 v ≤ √2 := fun j => by
    obtain ⟨F, hF⟩ := exists_frame (hG j)
    rw [← hF]; exact F.exists_near 0
  choose c hc hd using near
  have hb : ∀ j, c j ∈ closedBall (0 : V3) √2 := fun j => by
    rw [mem_closedBall, dist_comm]; exact hd j
  obtain ⟨c₀, -, φ, hφ, hl⟩ := (isCompact_closedBall (0 : V3) _).tendsto_subseq hb
  have h1 : Conv (fun j => shift (G (φ j)) (c (φ j))) (shift V c₀) := (h.sub hφ).shift hl
  have h2 := compact _ (shift V c₀)
    (fun j => ⟨barlow_shift (hG (φ j)) _, by rw [rec_mem_shift, zero_add]; exact hc _⟩) (rec_shift_nonempty hV _)
    (rec_shift_closed cV _) (converges_iff_conv.2 h1)
  have h3 := barlow_shift h2 (-c₀)
  rwa [rec_shift_shift, add_neg_cancel, rec_shift_zero] at h3

end

end KeplerHand.Cons
