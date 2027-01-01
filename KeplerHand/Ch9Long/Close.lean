module

public import KeplerHand.Ch9Long.Final

/-! Chapter 9, section 9, the end: the eight terms of (8) are nonnegative, by the prices table. The seven hard
orders use (S) for each group; the eleven others use the endpoint chord. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck

/-! ### The columns of the table bound the entries of every ordered face -/

theorem theta_O : ∀ (j : Fin 4) (x y z : Lab), Gam (dat x y z) theta j 0 ≤ (dat x y z).Gu := by
  intro j x y z
  have h : theta 0 0 0 ≤ 128388220476 / 1000000000000 := by decide +kernel
  unfold Gam
  split_ifs with q
  · rw [q]; exact h
  · exact le_rfl

theorem slope6_pos : ∀ k : Fin 6, 0 < slope6 k := by decide +kernel
theorem slope_pos : ∀ k : Fin 8, 0 < slope k := by decide +kernel

theorem least2_le (x y z : Lab) (h : IsFace x y z) (n : Fin 3) (j : Fin 4) (k : Fin 6) :
    least2 x y z j k + (dat x y z).E * lam j * slope6 k ≤ ent6 (dat x y z) theta n j k := by
  obtain ⟨-, -, -, -, -, -, -, hgm, hm⟩ := all_cond x y z h
  have a : (dat x y z).EA ≤ eaP x y z j := by
    unfold eaP; split_ifs; exacts [le_max_left _ _, le_rfl]
  have b : ∀ n, (dat x y z).M n ≤ mmP x y z j n := fun n => by
    unfold mmP; split_ifs; exacts [le_max_left _ _, le_rfl]
  have p := pre_le (θ := theta) (j := j) a b rfl rfl hm hgm (theta_O j x y z) n k
  have q := least_le_pre (dat x y z) theta j (eaP x y z j) (mmP x y z j) n k
  have r : least2 x y z j k ≤ least (dat x y z) theta j (eaP x y z j) (mmP x y z j) k := min_le_left _ _
  linarith

theorem datK_eq (x y z : Lab) : datK x y z = { dat x y z with
    w := ![(dat x y z).w 0 - (dat x y z).g, (dat x y z).w 1, (dat x y z).w 2]
    s := ![(dat x y z).s 0 + (dat x y z).m, (dat x y z).s 1, (dat x y z).s 2]
    g := 0
    m := 0
    EA := (datK x y z).EA
    EB := (datK x y z).EB
    M := (datK x y z).M } := by
  simp only [datK, dat, Matrix.cons_val, Fin.isValue, Dat.mk.injEq, and_true, true_and]
  congr 1
  ring

theorem least2_leK (x y z : Lab) (h : IsFace x y z) (n : Fin 3) (k : Fin 6) :
    least2 x y z 0 k ≤ ent6 (datK x y z) theta n 0 k := by
  obtain ⟨-, -, -, -, -, -, -, hgm, hm⟩ := all_cond x y z h
  have a : (datK x y z).EA ≤ eaP x y z 0 := le_max_right _ _
  have b : ∀ n, (datK x y z).M n ≤ mmP x y z 0 n := fun n => le_max_right _ _
  have p := pre_leK (θ := theta) (datK_eq x y z) a b rfl rfl (by linarith) n k
  have q := least_le_pre (dat x y z) theta 0 (eaP x y z 0) (mmP x y z 0) n k
  exact ((min_le_left _ _).trans q).trans p

/-- the eight terms of (8), ordinary penalty -/
theorem term_le (x y z : Lab) (h : IsFace x y z) (n : Fin 3) (j : Fin 4) (k : Fin 8) :
    term x y z k j + (dat x y z).E * lam j * slope k ≤ col (dat x y z) theta n k j := by
  have e := least2_le x y z h n j
  have a : (dat x y z).EB ≤ eb2 x y z j := by
    refine le_trans ?_ (le_max_left _ _); unfold ebP; split_ifs; exacts [le_max_left _ _, le_rfl]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  fin_cases k <;> simp only [term, col, slope, slope6, Matrix.cons_val, Fin.isValue, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk] at * <;> linarith
/-- the eight terms of (8), adjusted penalty at `t = K` -/
theorem term_leK (x y z : Lab) (h : IsFace x y z) (n : Fin 3) (k : Fin 8) :
    term x y z k 0 ≤ col (datK x y z) theta n k 0 := by
  have e := least2_leK x y z h n
  have a : (datK x y z).EB ≤ eb2 x y z 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  fin_cases k <;> simp only [term, col, Matrix.cons_val, Fin.isValue, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk] at * <;> linarith

/-! ### The two orders of the last two letters -/

theorem term_swap (x y z : Lab) : term x y z = term x z y := by
  have a : ∀ j, least2 x y z j = least2 x z y j := fun j => funext fun k => min_comm _ _
  have b : ∀ j, eb2 x y z j = eb2 x z y j := fun j => max_comm _ _
  unfold term; simp only [a, b]
theorem nrm_swap (x y z : Lab) : nrm x y z = nrm x z y := by
  funext k j
  have p : (if x = .C ∧ y ≠ z ∧ y ≠ .X ∧ z ≠ .X ∧ j = 3 then (1 / 1000 : ℚ) else 0) =
      if x = .C ∧ z ≠ y ∧ z ≠ .X ∧ y ≠ .X ∧ j = 3 then 1 / 1000 else 0 :=
    ite_congr (propext ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b.symm, d, c, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b.symm, d, c, e⟩⟩)
      (fun _ => rfl) (fun _ => rfl)
  unfold nrm
  simp only [p, term_swap x y z]
theorem E_swap : ∀ x y z : Lab, IsFace x y z → (dat x y z).E = (dat x z y).E := by decide +kernel

/-- a normalized expression is at most each of its terms, divided by the factor of `.6 E₁ f` -/
theorem nrm_le (x y z : Lab) (k : Fin 8) (j : Fin 4) : nrm x y z (cls k) j ≤ term x y z k j / slope k := by
  have m1 : ∀ a b : ℚ, min a b ≤ a := min_le_left
  have m2 : ∀ a b : ℚ, min a b ≤ b := min_le_right
  fin_cases k
  · show term x y z 0 j / slope 0 - _ ≤ term x y z 0 j / slope 0
    have : (0 : ℚ) ≤ (if x = .C ∧ y ≠ z ∧ y ≠ .X ∧ z ≠ .X ∧ j = 3 then 1 / 1000 else 0) := by
      split_ifs <;> norm_num
    linarith
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact (m1 _ _).trans (m1 _ _)
  · exact (m1 _ _).trans (m2 _ _)
  · exact (m2 _ _).trans (m1 _ _)
  · exact (m2 _ _).trans (m2 _ _)

theorem col_ge (x y z : Lab) (h : IsFace x y z) (n : Fin 3) (j : Fin 4) (k : Fin 8) :
    slope k * (nrm x y z (cls k) j + (dat x y z).E * lam j) ≤ col (dat x y z) theta n k j := by
  have a := mul_le_mul_of_nonneg_left (nrm_le x y z k j) (slope_pos k).le
  rw [mul_div_cancel₀ _ (slope_pos k).ne'] at a
  linarith [term_le x y z h n j k]

/-! ### The seven hard orders -/

theorem hard_mem : ∀ r ∈ hardRows, ∀ k : Fin 5, ∃ g ∈ groups r.1.1 r.1.2.1 r.1.2.2, k ∈ g := by
  decide +kernel
theorem hard_pos : ∀ r ∈ hardRows, (0 : ℚ) ≤ r.2.1 / 1000000 ∧ (0 : ℚ) < r.2.2.1 / 1000000 := by
  decide +kernel
theorem Phi_cast (c : Fin 4 → ℚ) : ((Phi c : ℚ) : ℝ) = Phi (fun j => (c j : ℝ)) := by
  simp only [Phi, hS, aS, dS]; push_cast; rfl

/-- (S) for a group -/
theorem hard_group {r} (hr : r ∈ hardRows) {x y z : Lab} (hN : nrm x y z = nrm r.1.1 r.1.2.1 r.1.2.2)
    (hE : (dat x y z).E = (dat r.1.1 r.1.2.1 r.1.2.2).E) (h : IsFace x y z) (n : Fin 3) (k : Fin 8)
    {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : 0 ≤ bern (fun j => ((col (dat x y z) theta n k j : ℚ) : ℝ)) f := by
  obtain ⟨g, hg, hk⟩ := hard_mem r hr (cls k)
  obtain ⟨a, b, c, d⟩ := prices_hard r hr g hg
  obtain ⟨p, q⟩ := hard_pos r hr
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = gcol r.1.1 r.1.2.1 r.1.2.2 g := ⟨_, rfl⟩
  rw [← hφ] at a b c
  rw [← hE] at d
  have i0 : (0 : ℝ) ≤ φ 0 := by exact_mod_cast p.trans a
  have i1 : 0 < dS (fun j => (φ j : ℝ)) := by
    have : ((dS φ : ℚ) : ℝ) = dS (fun j => (φ j : ℝ)) := by simp only [dS]; push_cast; rfl
    rw [← this]; exact_mod_cast q.trans_le b
  have i2 : Phi (fun j => (φ j : ℝ)) ≤ 3 / 5 * ((dat x y z).E : ℝ) + φ 3 := by
    have : Phi φ ≤ 3 / 5 * (dat x y z).E + φ 3 := by
      have := c.trans d
      rw [div_le_iff₀ (by norm_num)] at this; linarith
    rw [← Phi_cast]
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
  have t := transfer_S i0 i1 i2 h0 h1
  have s0 : (0 : ℝ) < slope k := by exact_mod_cast slope_pos k
  have m : ∀ j, (slope k : ℝ) * (φ j + (dat x y z).E * lam j) ≤ ((col (dat x y z) theta n k j : ℚ) : ℝ) := by
    intro j
    have u : φ j ≤ nrm x y z (cls k) j := by
      rw [hφ, hN]; exact gmin_le (fun k => nrm r.1.1 r.1.2.1 r.1.2.2 k j) g (cls k) hk
    have v := mul_le_mul_of_nonneg_left (add_le_add_left u ((dat x y z).E * lam j)) (slope_pos k).le
    exact_mod_cast v.trans (col_ge x y z h n j k)
  refine le_trans ?_ (bern_mono m h0 h1)
  have e : bern (fun j => (slope k : ℝ) * (φ j + (dat x y z).E * lam j)) f =
      slope k * (bern (fun j => (φ j : ℝ)) f + 3 / 5 * (dat x y z).E * f) := by
    simp only [bern, lam, Matrix.cons_val, Fin.isValue]; push_cast; ring
  rw [e]
  exact mul_nonneg s0.le t

/-! ### The eleven endpoint orders -/

theorem fPQ_col (F : Dat ℚ) (n : Fin 3) (r : Fin 2) (δ : ℚ)
    (h : ∀ k, (if k = 0 then -δ else 0) ≤ fPQ r (fun j => ent6 F theta n j k)) (k : Fin 8) :
    (if k = 0 then -δ else 0) ≤ fPQ r (col F theta n k) := by
  have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3; have e4 := h 4; have e5 := h 5
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  all_goals
    clear h
    fin_cases r <;> simp only [fPQ, col, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, ite_false] at * <;> linarith

/-- the chord property, with a loss `δ f²(1-f)` for `O` -/
theorem chord_bern {c : Fin 4 → ℚ} {δ : ℚ} (h0 : 0 ≤ fPQ 0 c) (h1 : -δ ≤ fPQ 1 c) (d0 : 0 ≤ δ)
    (a : 0 ≤ c 0) (b : δ / 4 ≤ c 3) {f : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) :
    0 ≤ bern (fun j => (c j : ℝ)) f := by
  have q0 : (0 : ℝ) ≤ 3 * c 1 - 2 * c 0 - c 3 := by exact_mod_cast h0
  have q1 : -(δ : ℝ) ≤ 3 * c 2 - c 0 - 2 * c 3 := by exact_mod_cast h1
  have a' : (0 : ℝ) ≤ c 0 := by exact_mod_cast a
  have b' : (δ : ℝ) / 4 ≤ c 3 := by exact_mod_cast b
  have d' : (0 : ℝ) ≤ δ := by exact_mod_cast d0
  have g0 : 0 ≤ 1 - f := by linarith
  have k1 := mul_nonneg g0 a'
  have k2 := mul_le_mul_of_nonneg_left b' f0
  have k3 := mul_nonneg (mul_nonneg f0 (mul_nonneg g0 g0)) q0
  have k4 := mul_le_mul_of_nonneg_left q1 (mul_nonneg (mul_nonneg f0 f0) g0)
  have k5 := mul_nonneg (mul_nonneg f0 d') (sq_nonneg (f - 1 / 2))
  unfold bern
  linarith

theorem easy_pos : ∀ r ∈ easyRows, (0 : ℚ) ≤ r.2.1 / 1000000 := by decide +kernel
/-- the reduction `.001` of the right end, for the order `CAB` -/
theorem nrm_CAB (k : Fin 8) : nrm .C .A .B (cls k) 3 + (if k = 0 then 1 / 1000 else 0) ≤
    term .C .A .B k 3 / slope k := by
  have a := nrm_le .C .A .B k 3
  split_ifs with h
  · subst h
    show term .C .A .B 0 3 / slope 0 - 1 / 1000 + 1 / 1000 ≤ _
    linarith
  · linarith

theorem easy_ends {r} (hr : r ∈ easyRows) {x y z : Lab} (hN : nrm x y z = nrm r.1.1 r.1.2.1 r.1.2.2)
    (hE : (dat x y z).E = (dat r.1.1 r.1.2.1 r.1.2.2).E) (k : Fin 8) :
    0 ≤ nrm x y z (cls k) 0 ∧ 0 ≤ nrm x y z (cls k) 3 + (dat x y z).E * lam 3 := by
  obtain ⟨a, b, c⟩ := prices_easy r hr (cls k)
  rw [← hN] at a b
  rw [← hE] at c
  refine ⟨(easy_pos r hr).trans a, ?_⟩
  have := b.trans c
  rw [div_le_iff₀ (by norm_num)] at this
  simp only [lam, Matrix.cons_val, Fin.isValue]; linarith

/-- the two endpoints and the chord, for an order of the second half of the table -/
theorem easy_row {r} (hr : r ∈ easyRows) {x y z : Lab} (hxy : r.1 = (x, y, z) ∨ r.1 = (x, z, y))
    (hN : nrm x y z = nrm r.1.1 r.1.2.1 r.1.2.2)
    (hE : (dat x y z).E = (dat r.1.1 r.1.2.1 r.1.2.2).E) (h : IsFace x y z) (n : Fin 3) (k : Fin 8)
    {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : 0 ≤ bern (fun j => ((col (dat x y z) theta n k j : ℚ) : ℝ)) f := by
  obtain ⟨a, b⟩ := easy_ends hr hN hE k
  have sp := slope_pos k
  have c0 : 0 ≤ col (dat x y z) theta n k 0 := by
    refine le_trans (mul_nonneg sp.le ?_) (col_ge x y z h n 0 k)
    have : lam 0 = 0 := rfl
    rw [this]; linarith
  by_cases hC : r.1 = (.C, .A, .B)
  · -- `CAB`: the loss of `O` is covered by the reduced right end
    have hF : dat x y z ∈ [dat .C .A .B, dat .C .B .A] := by
      rw [hC] at hxy
      rcases hxy with q | q <;> simp only [Prod.mk.injEq] at q <;> obtain ⟨rfl, rfl, rfl⟩ := q <;> simp
    have hc := chord_CAB _ hF n
    have p0 := fPQ_col (dat x y z) n 0 0 (fun k => by rw [neg_zero, ite_self]; exact (hc k).1) k
    have p1 := fPQ_col (dat x y z) n 1 (4 / 1000) (fun k => (hc k).2) k
    rw [neg_zero, ite_self] at p0
    have t := nrm_CAB k
    have e1 : nrm x y z = nrm .C .A .B := by rw [hN, hC]
    have e2 : term x y z = term .C .A .B := by
      rw [hC] at hxy
      rcases hxy with q | q <;> simp only [Prod.mk.injEq] at q <;> obtain ⟨rfl, rfl, rfl⟩ := q
      · rfl
      · exact term_swap _ _ _
    rw [← e1, ← e2, le_div_iff₀ sp] at t
    have u := term_le x y z h n 3 k
    have v := mul_nonneg sp.le b
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl] at t p1
      have s1 : slope 0 = 1 := rfl
      rw [s1] at t u v
      exact chord_bern p0 p1 (by norm_num) c0 (by linarith) h0 h1
    · rw [if_neg hk] at t p1
      refine chord_bern (δ := 0) p0 (by simpa using p1) le_rfl c0 (by linarith) h0 h1
  · -- the other ten orders satisfy (W)
    have hW : condW (dat x y z) := by
      have q := condW_ten r hr hC
      rcases hxy with e | e <;> rw [e] at q
      exacts [q.1, q.2]
    obtain ⟨-, -, hw, hs, hA, -, -, -, -⟩ := all_cond x y z h
    have p := fun s => fPQ_col (dat x y z) n s 0
      (fun k => by rw [neg_zero, ite_self]; exact chord_of_W hw hs hA hW s n k) k
    simp only [neg_zero, ite_self] at p
    have c3 : 0 ≤ col (dat x y z) theta n k 3 := (mul_nonneg sp.le b).trans (col_ge x y z h n 3 k)
    exact chord_bern (δ := 0) (p 0) (by simpa using p 1) le_rfl c0 (by simpa using c3) h0 h1

/-- All eight terms of (8) are nonnegative on the whole long interval. -/
theorem cols_nonneg (x y z : Lab) (h : IsFace x y z) (n : Fin 3) (k : Fin 8) {f : ℝ} (h0 : 0 ≤ f)
    (h1 : f ≤ 1) : 0 ≤ bern (fun j => ((col (dat x y z) theta n k j : ℚ) : ℝ)) f := by
  have key : ∀ r : Lab × Lab × Lab, r = (x, y, z) ∨ r = (x, z, y) →
      nrm x y z = nrm r.1 r.2.1 r.2.2 ∧ (dat x y z).E = (dat r.1 r.2.1 r.2.2).E := by
    rintro r (rfl | rfl)
    exacts [⟨rfl, rfl⟩, ⟨nrm_swap x y z, E_swap x y z h⟩]
  rcases rows_cover x y z h with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
  · exact hard_group hr (key _ e).1 (key _ e).2 h n k h0 h1
  · exact easy_row hr e (key _ e).1 (key _ e).2 h n k h0 h1

theorem hard_mem' : ∀ r ∈ hardRows, ∀ k : Fin 5, 0 ≤ nrm r.1.1 r.1.2.1 r.1.2.2 k 0 := by
  intro r hr k
  obtain ⟨g, hg, hk⟩ := hard_mem r hr k
  exact ((hard_pos r hr).1.trans (prices_hard r hr g hg).1).trans
    (gmin_le (fun k => nrm r.1.1 r.1.2.1 r.1.2.2 k 0) g k hk)
/-- Column zero also gives the stronger test at `t = K`. -/
theorem cols_nonnegK (x y z : Lab) (h : IsFace x y z) (n : Fin 3) (k : Fin 8) :
    0 ≤ col (datK x y z) theta n k 0 := by
  have key : 0 ≤ nrm x y z (cls k) 0 := by
    rcases rows_cover x y z h with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · have := hard_mem' r hr (cls k)
      rcases e with e | e <;> rw [e] at this
      exacts [this, by rw [nrm_swap]; exact this]
    · have := (easy_pos r hr).trans (prices_easy r hr (cls k)).1
      rcases e with e | e <;> rw [e] at this
      exacts [this, by rw [nrm_swap]; exact this]
  have a := mul_nonneg (slope_pos k).le (key.trans (nrm_le x y z k 0))
  rw [mul_div_cancel₀ _ (slope_pos k).ne'] at a
  exact a.trans (term_leK x y z h n k)

/-! ### Three remarks of the text -/

/-- (7) is exactly (8), for any `μ` -/
theorem seven_eq_eight (O A B U V W H μ a b : ℝ) :
    let s := a + b
    let o := 1 - s
    let Y := B + 2 * V - H
    let Z := U + V + μ * W - H / 2
    o ^ 2 * O + a ^ 2 * A + b ^ 2 * B + 2 * o * a * U + 2 * o * b * V + 2 * a * b * W - s * o * b * H =
      o ^ 2 * O + a ^ 2 * A + s * b ^ 2 * B + 2 * a * b * (1 - μ * o) * W
        + 2 * o * a * (1 - b) * U + 2 * o ^ 2 * b * V + o * b ^ 2 * Y + 2 * o * a * b * Z := by
  intro s o Y Z; simp only [s, o, Y, Z]; ring

/-- the columns `E₁` of the printed table: the actual coefficients, in units of `10⁻⁶` -/
theorem prices_E : hardRows.map (fun r => 1000000 * (dat r.1.1 r.1.2.1 r.1.2.2).E) =
      [0, 213200, -213200, -332800, 188000, -188000, -245800] ∧
    easyRows.map (fun r => 1000000 * (dat r.1.1 r.1.2.1 r.1.2.2).E) =
      [0, -249900, 327900, 0, 249900, 245800, -327900, -58600, 58600, 0, 332800] := by decide +kernel

/-- the `BB` faces allow `|E_BB - .188| ≤ .000438`: both needed prices stay covered -/
theorem window_BB (E : ℚ) (h : |E - 188 / 1000| ≤ 438 / 1000000) :
    (∀ g ∈ groups .C .B .B, (Phi (gcol .C .B .B g) - gcol .C .B .B g 3) / (3 / 5) ≤ E) ∧
    ∀ g ∈ groups .D .B .B, (Phi (gcol .D .B .B g) - gcol .D .B .B g 3) / (3 / 5) ≤ -E := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have a := prices_hard ((.C, .B, .B), 2300, 65328, 187562) (by simp [hardRows])
  have b := prices_hard ((.D, .B, .B), 103, 172401, -188438) (by simp [hardRows])
  constructor
  · intro g hg
    have := (a g hg).2.2.1; norm_num at this ⊢; linarith
  · intro g hg
    have := (b g hg).2.2.1; norm_num at this ⊢; linarith

end KeplerHand.Ch9.LongCheck
