module

public import KeplerHand.VolLong.Tangent
public import KeplerHand.VolLong.Corners
public import KeplerHand.VolLong.RegionDefs

/-! Chapter 23, section 7: (perW), and the three regions from their corners.

* `perW`: identity (perW), the score divided by `W`.
* `superlevel`: the lower bound is concave ("both terms are concave"), so a set where it is positive is convex.
* `simplex`: a region cut out by `s ≥ β` and one moment inequality is the convex hull of `β` and the corners.
* `regionA2`, `regionStar`, `regionPath`: columns `A₂` and `A₃`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Vol.Long

theorem k₁_pos : 0 < k₁ := by unfold k₁; num_bound
theorem mm_pos : 0 < mm := by unfold mm k₂; num_bound

/-- Identity (perW). -/
theorem perW {s : E6} (hs : s ∈ Box) (g e : ℝ) :
    Gs s + e * th 0 s - g = Ws s * (1 / 6 - k₁ * solid s - g / Ws s
      + mm * ∑ i, max (2.52 - √(s i)) 0 * (De i s / √(s i)) + e * (th 0 s / Ws s)) := by
  have hW := Ws_pos hs
  simp only [← th_div _ hs]
  unfold Gs solid cc
  simp only [Fin.sum_univ_six]
  field_simp
  ring

theorem gs_gt {s : E6} (hs : s ∈ Box) {g e : ℝ}
    (h : 0 < 1 / 6 - k₁ * solid s - g / Ws s
      + mm * ∑ i, max (2.52 - √(s i)) 0 * (De i s / √(s i)) + e * (th 0 s / Ws s)) :
    g < Gs s + e * th 0 s := by
  have := mul_pos (Ws_pos hs) h
  rw [← perW hs] at this
  linarith

def Aff (f : E6 → ℝ) : Prop := ∀ x y : E6, ∀ a b : ℝ, a + b = 1 → f (a • x + b • y) = a * f x + b * f y

theorem sub_split {x y β : E6} {a b : ℝ} (h : a + b = 1) :
    a • x + b • y - β = a • (x - β) + b • (y - β) := by
  have : b = 1 - a := by linarith
  subst this; funext j; simp; ring

theorem aff_shortBd (i : Fin 6) (β : E6) : Aff (shortBd i β) := by
  intro x y a b h
  unfold shortBd
  rw [sub_split h, dDe_lin]
  have : b = 1 - a := by linarith
  subst this; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem aff_tanTh (β : E6) : Aff (tanTh β) := by
  intro x y a b h
  unfold tanTh
  rw [sub_split h, dDe_lin]
  have : b = 1 - a := by linarith
  subst this; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem superlevel {g : ℝ} (hg : 0 ≤ g) {A : E6 → ℝ} (hA : Aff A) :
    Convex ℝ {s : E6 | s ∈ Box ∧ 0 < 1 / 6 - k₁ * solid s - g / Ws s + A s} := by
  rintro x ⟨hx, h1⟩ y ⟨hy, h2⟩ a b ha hb hab
  refine ⟨convex_Box hx hy ha hb hab, ?_⟩
  have c1 := mul_le_mul_of_nonneg_left (solid_convex.2 hx hy ha hb hab) k₁_pos.le
  have c2 := mul_le_mul_of_nonneg_left (invW_convex.2 hx hy ha hb hab) hg
  have c3 : 0 < a * (1 / 6 - k₁ * solid x - g / Ws x + A x)
      + b * (1 / 6 - k₁ * solid y - g / Ws y + A y) := convex_Ioi (0:ℝ) h1 h2 ha hb hab
  simp only [smul_eq_mul] at c1 c2
  rw [hA _ _ _ _ hab]
  have e : ∀ v : E6, g / Ws v = g * (1 / Ws v) := fun v => by ring
  simp only [e] at c3 ⊢
  have : b = 1 - a := by linarith
  subst this
  nlinarith

theorem simplex {S : Set E6} (hS : Convex ℝ S) {β m : E6} {B : ℝ} (hB : 0 < B) (hm : ∀ i, 0 < m i)
    (h0 : β ∈ S) (hc : ∀ j, β + Pi.single j (B / m j) ∈ S) {s : E6} (hs : ∀ i, β i ≤ s i)
    (hb : ∑ i, m i * s i - ∑ i, m i * β i ≤ B) : s ∈ S := by
  let l : Fin 6 → ℝ := fun j => m j * (s j - β j) / B
  have l0 : ∀ j, 0 ≤ l j := fun j =>
    div_nonneg (mul_nonneg (hm j).le (sub_nonneg.2 (hs j))) hB.le
  have l1 : ∑ j, l j ≤ 1 := by
    simp only [l]
    rw [← Finset.sum_div, div_le_one hB]
    simpa only [mul_sub, Finset.sum_sub_distrib] using hb
  have h := hS.sum_mem (t := (Finset.univ : Finset (Option (Fin 6))))
    (w := fun o => o.elim (1 - ∑ j, l j) l)
    (z := fun o => o.elim β (fun j => β + Pi.single j (B / m j)))
    (by rintro (_ | j) -
        · exact sub_nonneg.2 l1
        · exact l0 j)
    (by simp [Fintype.sum_option])
    (by rintro (_ | j) -
        · exact h0
        · exact hc j)
  convert h using 1
  funext i
  have hi := (hm i).ne'
  have e : l i * (B / m i) = s i - β i := by simp only [l]; field_simp
  simp only [Fintype.sum_option, Option.elim, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul]
  rw [e]; ring

/-! ### Column `A₃` -/

theorem long3 {s : E6} (hs : s ∈ Box) (hsum : ∑ i, s i ≤ 32) (i : Fin 6) (hi : 2.463 ^ 2 ≤ s i) :
    0.12 * (2.52 ^ 2 - s i) / (2 * 2.52) ≤ max (2.52 - √(s i)) 0 * (De i s / √(s i)) := by
  have h := long_le i hs (μ := 8 - 2.463 ^ 2 / 2 - 5 / 3) (κ := 0.12) (by norm_num) (by norm_num)
    (by norm_num) (by
      have b := fun j => (hs j).1
      have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5
      rw [Fin.sum_univ_six] at hsum
      fin_cases i <;> simp only [rot, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;> linarith)
  refine le_trans ?_ h
  have := le_max_left (2.52 ^ 2 - s i) 0
  gcongr

theorem budStar_val : budStar = 50 - (6 * 2.463 ^ 2 + 12) := by
  unfold budStar; simp [Fin.sum_univ_six, massStar, βStar]; ring
theorem budPath_val : budPath = 200 - (21 * 2.463 ^ 2 + 64) := by
  unfold budPath; simp [Fin.sum_univ_six, massPath, βPath]; ring

theorem βStar_box : βStar ∈ Box := by
  intro i; fin_cases i <;> simp [βStar] <;> norm_num
theorem βPath_box : βPath ∈ Box := by
  intro i; fin_cases i <;> simp [βPath] <;> norm_num
theorem cornerStar_box (j : Fin 6) : cornerStar j ∈ Box := by
  intro i; unfold cornerStar; rw [budStar_val]
  fin_cases j <;> fin_cases i <;> simp [βStar, massStar] <;> norm_num
theorem cornerPath_box (j : Fin 6) : cornerPath j ∈ Box := by
  intro i; unfold cornerPath; rw [budPath_val]
  fin_cases j <;> fin_cases i <;> simp [βPath, massPath] <;> norm_num

theorem aff_star : Aff (fun s => mm * (shortBd 2 βStar s + shortBd 4 βStar s + shortBd 5 βStar s
      + 0.12 * (2.52 ^ 2 - s 0) / (2 * 2.52) + 0.12 * (2.52 ^ 2 - s 1) / (2 * 2.52)
      + 0.12 * (2.52 ^ 2 - s 3) / (2 * 2.52))) := by
  intro x y a b h
  simp only [aff_shortBd _ _ x y a b h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this; ring
theorem aff_path : Aff (fun s => mm * (shortBd 0 βPath s + shortBd 3 βPath s + shortBd 5 βPath s
      + 0.12 * (2.52 ^ 2 - s 1) / (2 * 2.52) + 0.12 * (2.52 ^ 2 - s 2) / (2 * 2.52)
      + 0.12 * (2.52 ^ 2 - s 4) / (2 * 2.52))) := by
  intro x y a b h
  simp only [aff_shortBd _ _ x y a b h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this; ring

theorem regionStar : RegionStar := by
  intro s h1 h2 h3
  have hB : 0 < budStar := by rw [budStar_val]; norm_num
  have hS := simplex (superlevel (g := 0.0534) (by norm_num) aff_star) (β := βStar) (m := massStar) hB
    (by intro i; fin_cases i <;> simp [massStar])
    ⟨βStar_box, lt_trans (by norm_num) cornersStar.1⟩
    (fun j => ⟨cornerStar_box j, lt_trans (by norm_num) (cornersStar.2 j)⟩) h1
    (by unfold budStar; linarith)
  obtain ⟨hs, hp⟩ := hS
  have g0 := h1 0; have g1 := h1 1; have g2 := h1 2; have g3 := h1 3; have g4 := h1 4; have g5 := h1 5
  simp only [βStar, Matrix.cons_val] at g0 g1 g2 g3 g4 g5
  simp only [Fin.sum_univ_six, massStar, Matrix.cons_val] at h3
  have t0 := long3 hs h2 0 g0
  have t1 := long3 hs h2 1 g1
  have t3 := long3 hs h2 3 g3
  have t2 := shortBd_le 2 βStar_box hs (by linarith)
  have t4 := shortBd_le 4 βStar_box hs (by linarith)
  have t5 := shortBd_le 5 βStar_box hs (by linarith)
  have := gs_gt hs (g := 0.0534) (e := 0) (by
    refine lt_of_lt_of_le hp ?_
    rw [zero_mul, add_zero, Fin.sum_univ_six]
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add t0 t1) t2) t3) t4) t5) mm_pos.le
    linarith)
  linarith

theorem regionPath : RegionPath := by
  intro s h1 h2 h3
  have hB : 0 < budPath := by rw [budPath_val]; norm_num
  have hS := simplex (superlevel (g := 0.0534) (by norm_num) aff_path) (β := βPath) (m := massPath) hB
    (by intro i; fin_cases i <;> simp [massPath])
    ⟨βPath_box, lt_trans (by norm_num) cornersPath.1⟩
    (fun j => ⟨cornerPath_box j, lt_trans (by norm_num) (cornersPath.2 j)⟩) h1
    (by unfold budPath; linarith)
  obtain ⟨hs, hp⟩ := hS
  have g0 := h1 0; have g1 := h1 1; have g2 := h1 2; have g3 := h1 3; have g4 := h1 4; have g5 := h1 5
  simp only [βPath, Matrix.cons_val] at g0 g1 g2 g3 g4 g5
  simp only [Fin.sum_univ_six, massPath, Matrix.cons_val] at h3
  have t1 := long3 hs h2 1 g1
  have t2 := long3 hs h2 2 g2
  have t4 := long3 hs h2 4 g4
  have t0 := shortBd_le 0 βPath_box hs (by linarith)
  have t3 := shortBd_le 3 βPath_box hs (by linarith)
  have t5 := shortBd_le 5 βPath_box hs (by linarith)
  have := gs_gt hs (g := 0.0534) (e := 0) (by
    refine lt_of_lt_of_le hp ?_
    rw [zero_mul, add_zero, Fin.sum_univ_six]
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add t0 t1) t2) t3) t4) t5) mm_pos.le
    linarith)
  linarith

/-! ### Column `A₂` -/

theorem βA2_box : βA2 ∈ Box := by
  intro i; fin_cases i <;> simp [βA2] <;> norm_num

theorem ptA2_box {u v : ℝ} (h1 : 4 ≤ u) (h2 : u ≤ 7.6) (h3 : 4 ≤ v) (h4 : v ≤ 7.6) : ptA2 u v ∈ Box := by
  intro i; fin_cases i <;> simp only [ptA2, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    constructor <;> first | assumption | norm_num

/-- A rectangle is in a convex set as soon as its corners are. -/
theorem rect {S : Set E6} (hS : Convex ℝ S) {u₀ u₁ v₀ v₁ u v : ℝ} (h00 : ptA2 u₀ v₀ ∈ S)
    (h01 : ptA2 u₀ v₁ ∈ S) (h10 : ptA2 u₁ v₀ ∈ S) (h11 : ptA2 u₁ v₁ ∈ S)
    (hu : u ∈ Icc u₀ u₁) (hv : v ∈ Icc v₀ v₁) : ptA2 u v ∈ S := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := Icc_subset_segment hu
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := Icc_subset_segment hv
  have e : b = 1 - a := by linarith
  have e' : d = 1 - c := by linarith
  convert hS (hS h00 h01 hc hd hcd) (hS h10 h11 hc hd hcd) ha hb hab using 1
  subst e e'
  funext i
  fin_cases i <;> simp [ptA2] <;> ring

/-- `lowA2` with each `max (P²-s) 0` replaced by `c (P²-s)`, `c = 1` or `0`, and `e θ₀/W` added. -/
noncomputable def affA2 (c d e : ℝ) (s : E6) : ℝ :=
  mm * (shortBd 1 βA2 s + shortBd 3 βA2 s + shortBd 4 βA2 s + shortBd 5 βA2 s
      + 0.145 * (c * (2.52 ^ 2 - s 0)) / (2 * 2.52) + 0.145 * (d * (2.52 ^ 2 - s 2)) / (2 * 2.52))
    + e * tanTh βA2 s

theorem aff_A2 (c d e : ℝ) : Aff (affA2 c d e) := by
  intro x y a b h
  simp only [affA2, aff_shortBd _ _ x y a b h, aff_tanTh _ x y a b h, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this; ring

theorem max_ge {c t : ℝ} (h : c = 0 ∨ c = 1) : c * t ≤ max t 0 := by
  rcases h with rfl | rfl <;> simp

theorem region_piece {g e c d x₀ x₁ q₀ q₁ x q : ℝ} (hg : 0 ≤ g) (he : 0 ≤ e) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1)
    (hcor : ∀ y ∈ ({2.463, 2.52, 2.726} : Set ℝ), ∀ y' ∈ ({2.463, 2.52, 2.726} : Set ℝ),
      0 < lowA2 g (ptA2 (y ^ 2) (y' ^ 2)) + e * tanTh βA2 (ptA2 (y ^ 2) (y' ^ 2)))
    (mx₀ : x₀ ∈ ({2.463, 2.52, 2.726} : Set ℝ)) (mx₁ : x₁ ∈ ({2.463, 2.52, 2.726} : Set ℝ))
    (mq₀ : q₀ ∈ ({2.463, 2.52, 2.726} : Set ℝ)) (mq₁ : q₁ ∈ ({2.463, 2.52, 2.726} : Set ℝ))
    (ex₀ : c * (2.52 ^ 2 - x₀ ^ 2) = max (2.52 ^ 2 - x₀ ^ 2) 0)
    (ex₁ : c * (2.52 ^ 2 - x₁ ^ 2) = max (2.52 ^ 2 - x₁ ^ 2) 0)
    (eq₀ : d * (2.52 ^ 2 - q₀ ^ 2) = max (2.52 ^ 2 - q₀ ^ 2) 0)
    (eq₁ : d * (2.52 ^ 2 - q₁ ^ 2) = max (2.52 ^ 2 - q₁ ^ 2) 0)
    (hx : x ∈ Icc x₀ x₁) (hq : q ∈ Icc q₀ q₁) :
    g < Gs (ptA2 (x ^ 2) (q ^ 2)) + e * th 0 (ptA2 (x ^ 2) (q ^ 2)) := by
  have rg : ∀ {y : ℝ}, y ∈ ({2.463, 2.52, 2.726} : Set ℝ) → 2.463 ≤ y ∧ y ≤ 2.726 := by
    rintro y (rfl | rfl | rfl) <;> norm_num
  have sqr : ∀ {y : ℝ}, 2.463 ≤ y ∧ y ≤ 2.726 → 2.463 ^ 2 ≤ y ^ 2 ∧ y ^ 2 ≤ 2.726 ^ 2 := fun h =>
    ⟨pow_le_pow_left₀ (by norm_num) h.1 2, pow_le_pow_left₀ (by linarith [h.1]) h.2 2⟩
  have bx : ∀ {y y' : ℝ}, 2.463 ≤ y ∧ y ≤ 2.726 → 2.463 ≤ y' ∧ y' ≤ 2.726 →
      ptA2 (y ^ 2) (y' ^ 2) ∈ Box := fun h h' => by
    have a := sqr h; have b := sqr h'
    norm_num at a b
    exact ptA2_box (by linarith) (by linarith) (by linarith) (by linarith)
  have cor : ∀ {y y' : ℝ}, y ∈ ({2.463, 2.52, 2.726} : Set ℝ) → y' ∈ ({2.463, 2.52, 2.726} : Set ℝ) →
      c * (2.52 ^ 2 - y ^ 2) = max (2.52 ^ 2 - y ^ 2) 0 →
      d * (2.52 ^ 2 - y' ^ 2) = max (2.52 ^ 2 - y' ^ 2) 0 → ptA2 (y ^ 2) (y' ^ 2) ∈
      {s : E6 | s ∈ Box ∧ 0 < 1 / 6 - k₁ * solid s - g / Ws s + affA2 c d e s} := by
    intro y y' hy hy' h1 h2
    refine ⟨bx (rg hy) (rg hy'), ?_⟩
    have h := hcor y hy y' hy'
    unfold lowA2 at h
    unfold affA2
    have p0 : ptA2 (y ^ 2) (y' ^ 2) 0 = y ^ 2 := rfl
    have p2 : ptA2 (y ^ 2) (y' ^ 2) 2 = y' ^ 2 := rfl
    rw [p0, p2] at h ⊢
    rw [h1, h2]; linarith
  have mx : 2.463 ≤ x ∧ x ≤ 2.726 := ⟨(rg mx₀).1.trans hx.1, hx.2.trans (rg mx₁).2⟩
  have mq : 2.463 ≤ q ∧ q ≤ 2.726 := ⟨(rg mq₀).1.trans hq.1, hq.2.trans (rg mq₁).2⟩
  have x00 := (rg mx₀).1
  have q00 := (rg mq₀).1
  obtain ⟨hs, hp⟩ := rect (superlevel hg (aff_A2 c d e)) (cor mx₀ mq₀ ex₀ eq₀) (cor mx₀ mq₁ ex₀ eq₁)
    (cor mx₁ mq₀ ex₁ eq₀) (cor mx₁ mq₁ ex₁ eq₁) (u := x ^ 2) (v := q ^ 2)
    ⟨pow_le_pow_left₀ (by linarith) hx.1 2, pow_le_pow_left₀ (by linarith) hx.2 2⟩
    ⟨pow_le_pow_left₀ (by linarith) hq.1 2, pow_le_pow_left₀ (by linarith) hq.2 2⟩
  have sx := sqr mx
  have sq := sqr mq
  have t1 := shortBd_le 1 βA2_box hs (by change (4:ℝ) ≤ _; norm_num)
  have t3 := shortBd_le 3 βA2_box hs (by change (4:ℝ) ≤ _; norm_num)
  have t4 := shortBd_le 4 βA2_box hs (by change (4:ℝ) ≤ _; norm_num)
  have t5 := shortBd_le 5 βA2_box hs (by change (4:ℝ) ≤ _; norm_num)
  have t0 := long_le 0 hs (μ := (2.726 ^ 2 - 2.463 ^ 2) / 4 + 7 / 3) (κ := 0.145) (by norm_num)
    (by norm_num) (by norm_num) (by simp only [rot, ptA2, Matrix.cons_val]; linarith)
  have t2 := long_le 2 hs (μ := (2.726 ^ 2 - 2.463 ^ 2) / 4 + 7 / 3) (κ := 0.145) (by norm_num)
    (by norm_num) (by norm_num) (by simp only [rot, ptA2, Matrix.cons_val]; linarith)
  have t6 := mul_le_mul_of_nonneg_left (tanTh_le βA2_box hs) he
  have m0 := max_ge (t := 2.52 ^ 2 - ptA2 (x ^ 2) (q ^ 2) 0) hc
  have m2 := max_ge (t := 2.52 ^ 2 - ptA2 (x ^ 2) (q ^ 2) 2) hd
  refine gs_gt hs (lt_of_lt_of_le hp ?_)
  unfold affA2
  generalize ptA2 (x ^ 2) (q ^ 2) = s at *
  rw [Fin.sum_univ_six]
  have t0' : 0.145 * (c * (2.52 ^ 2 - s 0)) / (2 * 2.52) ≤ _ := le_trans (by gcongr) t0
  have t2' : 0.145 * (d * (2.52 ^ 2 - s 2)) / (2 * 2.52) ≤ _ := le_trans (by gcongr) t2
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add t0' t1) t2') t3) t4) t5) mm_pos.le
  linarith

theorem region_all {g e : ℝ} (hg : 0 ≤ g) (he : 0 ≤ e)
    (hcor : ∀ y ∈ ({2.463, 2.52, 2.726} : Set ℝ), ∀ y' ∈ ({2.463, 2.52, 2.726} : Set ℝ),
      0 < lowA2 g (ptA2 (y ^ 2) (y' ^ 2)) + e * tanTh βA2 (ptA2 (y ^ 2) (y' ^ 2)))
    {x q : ℝ} (h1 : 2.463 ≤ x) (h2 : x ≤ 2.726) (h3 : 2.463 ≤ q) (h4 : q ≤ 2.726) :
    g < Gs (ptA2 (x ^ 2) (q ^ 2)) + e * th 0 (ptA2 (x ^ 2) (q ^ 2)) := by
  have ma : (2.463:ℝ) ∈ ({2.463, 2.52, 2.726} : Set ℝ) := by simp
  have mb : (2.52:ℝ) ∈ ({2.463, 2.52, 2.726} : Set ℝ) := by simp
  have mc : (2.726:ℝ) ∈ ({2.463, 2.52, 2.726} : Set ℝ) := by simp
  have ea : (1:ℝ) * (2.52 ^ 2 - 2.463 ^ 2) = max (2.52 ^ 2 - 2.463 ^ 2) 0 := by
    rw [max_eq_left (by norm_num), one_mul]
  have eb : ∀ c : ℝ, c * (2.52 ^ 2 - 2.52 ^ 2) = max (2.52 ^ 2 - 2.52 ^ 2) 0 := by intro c; simp
  have ec : (0:ℝ) * (2.52 ^ 2 - 2.726 ^ 2) = max (2.52 ^ 2 - 2.726 ^ 2) 0 := by
    rw [max_eq_right (by norm_num), zero_mul]
  rcases le_total x 2.52 with hx | hx <;> rcases le_total q 2.52 with hq | hq
  · exact region_piece hg he (.inr rfl) (.inr rfl) hcor ma mb ma mb ea (eb 1) ea (eb 1) ⟨h1, hx⟩ ⟨h3, hq⟩
  · exact region_piece hg he (.inr rfl) (.inl rfl) hcor ma mb mb mc ea (eb 1) (eb 0) ec ⟨h1, hx⟩ ⟨hq, h4⟩
  · exact region_piece hg he (.inl rfl) (.inr rfl) hcor mb mc ma mb (eb 0) ec ea (eb 1) ⟨hx, h2⟩ ⟨h3, hq⟩
  · exact region_piece hg he (.inl rfl) (.inl rfl) hcor mb mc mb mc (eb 0) ec (eb 0) ec ⟨hx, h2⟩ ⟨hq, h4⟩

theorem regionA2 : RegionA2 := by
  intro x q h1 h2 h3 h4
  constructor
  · have := region_all (g := 0.0138) (e := 0) (by norm_num) le_rfl (fun y hy y' hy' => by
      have := (cornersA2 y hy y' hy').1
      linarith) h1 h2 h3 h4
    linarith
  · exact region_all (by norm_num) (by norm_num) (fun y hy y' hy' => by
      have := (cornersA2 y hy y' hy').2.1
      linarith) h1 h2 h3 h4

end KeplerHand.Vol.Long
