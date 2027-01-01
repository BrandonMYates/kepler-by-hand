module

public import KeplerHand.Ch20.Angles

/-! Chapter 20, subsection "The edge": the fourth derivative of the corrected edge term. -/

@[expose] public section

namespace KeplerHand.Ch20
open KeplerHand.Long Set

/-- `(∑ c_k p^k) / (p^m √p)` -/
noncomputable def Q5 (c : Fin 5 → ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  (c 0 + c 1 * p + c 2 * p ^ 2 + c 3 * p ^ 3 + c 4 * p ^ 4) / (p ^ m * √p)

theorem Q5_deriv (c : Fin 5 → ℝ) (m : ℕ) {l f p₀ : ℝ} (hp : 0 < p₀ + l * f) :
    HasDerivAt (fun f => Q5 c m (p₀ + l * f))
      (l * Q5 (fun k => c k * ((k : ℕ) - (m + 1 / 2))) (m + 1) (p₀ + l * f)) f := by
  have hi : HasDerivAt (fun f => p₀ + l * f) l f := by
    simpa using ((hasDerivAt_id f).const_mul l).const_add p₀
  suffices h : HasDerivAt (Q5 c m)
      (Q5 (fun k => c k * ((k : ℕ) - (m + 1 / 2))) (m + 1) (p₀ + l * f)) (p₀ + l * f) from
    (HasDerivAt.comp (h₂ := Q5 c m) f h hi).congr_deriv (by ring)
  obtain ⟨p, e⟩ : ∃ p, p = p₀ + l * f := ⟨_, rfl⟩
  rw [← e] at hp ⊢
  have d1 : HasDerivAt (fun p : ℝ => p) (p * (1 / p)) p :=
    (hasDerivAt_id p).congr_deriv (by field_simp)
  have hN : HasDerivAt (fun p => c 0 + c 1 * p + c 2 * p ^ 2 + c 3 * p ^ 3 + c 4 * p ^ 4)
      (c 1 + c 2 * (2 * p) + c 3 * (3 * p ^ 2) + c 4 * (4 * p ^ 3)) p := by
    have := (((((hasDerivAt_id p).const_mul (c 1)).const_add (c 0)).add
      ((hasDerivAt_pow 2 p).const_mul (c 2))).add ((hasDerivAt_pow 3 p).const_mul (c 3))).add
      ((hasDerivAt_pow 4 p).const_mul (c 4))
    exact this.congr_deriv (by norm_num)
  have hr := Real.sqrt_pos.2 hp
  refine (div_logd hN (mul_logd (pow_logd d1 m) (sqrt_logd (hasDerivAt_id p) hp))
    (mul_pos (pow_pos hp m) hr).ne').congr_deriv ?_
  unfold Q5
  simp only [id, Fin.val_zero, Fin.val_one, Fin.val_two, pow_succ,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
  push_cast
  field_simp
  ring

/-- `E` with `c = 16/27`, `p = c + .6 g f` -/
noncomputable def EE (g a b e f : ℝ) : ℝ :=
  √2 / g * (16 / 27 + 0.6 * g * f - 16 / 27) ^ 2 *
    (a * (16 / 27 + 0.6 * g * f) + b + e / (16 / 27 + 0.6 * g * f)) / √(16 / 27 + 0.6 * g * f)

/-- `15 a p⁴ + 9(2ca-b) p³ + 15(c²a-2cb+e) p² + 105(2ce-c²b) p - 945 c² e` -/
noncomputable def EQ (a b e p : ℝ) : ℝ :=
  15 * a * p ^ 4 + 9 * (2 * (16 / 27) * a - b) * p ^ 3
    + 15 * ((16 / 27) ^ 2 * a - 2 * (16 / 27) * b + e) * p ^ 2
    + 105 * (2 * (16 / 27) * e - (16 / 27) ^ 2 * b) * p - 945 * (16 / 27) ^ 2 * e
/-- the displayed formula for `E''''` -/
noncomputable def E4 (g a b e f : ℝ) : ℝ :=
  -(√2 * (0.6 * g) ^ 4 * EQ a b e (16 / 27 + 0.6 * g * f)) /
    (16 * g * ((16 / 27 + 0.6 * g * f) ^ 5 * √(16 / 27 + 0.6 * g * f)))

theorem EE_D4 {g : ℝ} (a b e : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    D4 (EE g a b e) (E4 g a b e) := by
  have hp : ∀ f : ℝ, -(1 / 2) < f → 0 < 16 / 27 + 0.6 * g * f := by intro f hf; nlinarith
  let c : Fin 5 → ℝ := ![(16 / 27) ^ 2 * e, (16 / 27) ^ 2 * b - 2 * (16 / 27) * e,
    (16 / 27) ^ 2 * a - 2 * (16 / 27) * b + e, b - 2 * (16 / 27) * a, a]
  have h : D4 (fun f => Q5 c 1 (16 / 27 + 0.6 * g * f)) (fun f => 0.6 * g * (0.6 * g * (0.6 * g *
      (0.6 * g * Q5 (fun k => c k * ((k : ℕ) - ((1 : ℕ) + 1 / 2)) * ((k : ℕ) - ((1 + 1 : ℕ) + 1 / 2))
        * ((k : ℕ) - ((1 + 1 + 1 : ℕ) + 1 / 2)) * ((k : ℕ) - ((1 + 1 + 1 + 1 : ℕ) + 1 / 2)))
        5 (16 / 27 + 0.6 * g * f))))) :=
    ⟨_, _, _, fun f hf => by
      have hf' := hp f (by linarith [hf.1])
      exact ⟨Q5_deriv c 1 hf', (Q5_deriv _ 2 hf').const_mul _,
        ((Q5_deriv _ 3 hf').const_mul _).const_mul _,
        (((Q5_deriv _ 4 hf').const_mul _).const_mul _).const_mul _⟩⟩
  refine ((h.smul (√2 / g)).congr' (F' := EE g a b e) fun f hf _ => ?_).congr (fun _ => rfl)
    fun f hf => ?_
  · have h0 := hp f hf
    have hr := Real.sqrt_pos.2 h0
    simp only [EE, Q5, c]
    obtain ⟨p, ep⟩ : ∃ p, p = 16 / 27 + 0.6 * g * f := ⟨_, rfl⟩
    rw [← ep] at h0 hr ⊢
    simp
    field_simp
    ring
  · have h0 := hp f (by linarith [hf.1])
    have hr := Real.sqrt_pos.2 h0
    simp only [E4, EQ, Q5, c]
    obtain ⟨p, ep⟩ : ∃ p, p = 16 / 27 + 0.6 * g * f := ⟨_, rfl⟩
    rw [← ep] at h0 hr ⊢
    simp [show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
    field_simp
    ring

/-- the common lower bound `12p⁴ + 15p³ + 18p² + 11p` -/
def Good (a b e : ℝ) : Prop := ∀ p : ℝ, 16 / 27 ≤ p →
  12 * p ^ 4 + 15 * p ^ 3 + 18 * p ^ 2 + 11 * p ≤ EQ a b e p

theorem good_of {a b e : ℝ} (he : 0 ≤ e) (h4 : 12 ≤ 15 * a)
    (h3 : 15 ≤ 9 * (2 * (16 / 27) * a - b))
    (h2 : 18 ≤ 15 * ((16 / 27) ^ 2 * a - 2 * (16 / 27) * b + e))
    (h1 : 11 ≤ 105 * (2 * (16 / 27) * e - (16 / 27) ^ 2 * b) - 945 * (16 / 27) * e) :
    Good a b e := by
  intro p hp
  have hp0 : 0 ≤ p := by linarith
  -- the last term is absorbed into the preceding one, `p ≥ c`
  have k0 : 945 * (16 / 27) ^ 2 * e ≤ 945 * (16 / 27) * e * p := by
    nlinarith [mul_le_mul_of_nonneg_left hp he]
  have k1 := mul_le_mul_of_nonneg_right h1 hp0
  have k2 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hp0 2)
  have k3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hp0 3)
  have k4 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hp0 4)
  unfold EQ
  linarith

theorem E4_nonpos {g a b e f : ℝ} (hg0 : 0 < g) (h : Good a b e) (hf : 0 ≤ f) :
    E4 g a b e f ≤ 0 := by
  have hp : 16 / 27 ≤ 16 / 27 + 0.6 * g * f := by
    have : 0 ≤ 0.6 * g * f := by positivity
    linarith
  have h0 : 0 < 16 / 27 + 0.6 * g * f := by linarith
  have := h _ hp
  have h1 : 0 ≤ EQ a b e (16 / 27 + 0.6 * g * f) := le_trans (by positivity) this
  unfold E4
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity)

/-- After division by `p^(11/2)` the bound decreases in `p`; so its value at `q = c + .6g` counts. -/
theorem E4_lt {g a b e f s : ℝ} (hg0 : 0 < g) (h : Good a b e) (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hs : 0 < s) (hs2 : 16 / 27 + 0.6 * g ≤ s ^ 2)
    (hv : 1 / 4 < 1.414 * (0.6 * g) ^ 4 / (16 * g) * ((12 * (16 / 27 + 0.6 * g) ^ 3
      + 15 * (16 / 27 + 0.6 * g) ^ 2 + 18 * (16 / 27 + 0.6 * g) + 11)
      / ((16 / 27 + 0.6 * g) ^ 4 * s))) :
    E4 g a b e f < -(1 / 4) := by
  have hle : 0.6 * g * f ≤ 0.6 * g := by nlinarith
  have hp : 16 / 27 ≤ 16 / 27 + 0.6 * g * f := by
    have : 0 ≤ 0.6 * g * f := by positivity
    linarith
  unfold E4
  obtain ⟨p, ep⟩ : ∃ p, p = 16 / 27 + 0.6 * g * f := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = 16 / 27 + 0.6 * g := ⟨_, rfl⟩
  rw [← ep] at hp ⊢
  rw [← eq] at hs2 hv
  have hpq : p ≤ q := by rw [ep, eq]; linarith
  have h0 : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hr := Real.sqrt_pos.2 h0
  have hrs : √p ≤ s := by
    rw [Real.sqrt_le_left hs.le]; linarith
  have hE := h p hp
  have h2 : 1.414 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have mono : (12 * q ^ 3 + 15 * q ^ 2 + 18 * q + 11) / (q ^ 4 * s) ≤
      (12 * p ^ 3 + 15 * p ^ 2 + 18 * p + 11) / (p ^ 4 * √p) := by
    have hi : 1 / q ≤ 1 / p := one_div_le_one_div_of_le h0 hpq
    have hj : 1 / s ≤ 1 / √p := one_div_le_one_div_of_le hr hrs
    have hq' : 0 ≤ 1 / q := by positivity
    calc _ = (12 * (1 / q) + 15 * (1 / q) ^ 2 + 18 * (1 / q) ^ 3 + 11 * (1 / q) ^ 4)
          * (1 / s) := by field_simp
      _ ≤ (12 * (1 / p) + 15 * (1 / p) ^ 2 + 18 * (1 / p) ^ 3 + 11 * (1 / p) ^ 4)
          * (1 / √p) := by gcongr
      _ = _ := by field_simp
  have key : 1 / 4 < √2 * (0.6 * g) ^ 4 * EQ a b e p / (16 * g * (p ^ 5 * √p)) :=
    calc _ < _ := hv
      _ ≤ √2 * (0.6 * g) ^ 4 / (16 * g) *
          ((12 * p ^ 3 + 15 * p ^ 2 + 18 * p + 11) / (p ^ 4 * √p)) := by gcongr
      _ = √2 * (0.6 * g) ^ 4 * (12 * p ^ 4 + 15 * p ^ 3 + 18 * p ^ 2 + 11 * p)
          / (16 * g * (p ^ 5 * √p)) := by field_simp
      _ ≤ _ := by gcongr
  rw [neg_div]
  linarith

/-! ### The five entries -/

theorem sqrt_split {p y s : ℝ} (hp : 0 < p) (hs : 0 < s) (h : 2 * y = s ^ 2) :
    √(2 * p * y) = √p * s := by
  rw [show 2 * p * y = p * s ^ 2 by rw [← h]; ring, Real.sqrt_mul hp.le, Real.sqrt_sq hs.le]

theorem edgeU_EE (a b g s : ℝ) (hg : g = 1 - 0.13 * (a + 2 * b)) (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hs : 0 < s) (h : 2 * ((1 - lX a b) * (1 - lY b)) = s ^ 2) {f : ℝ} (hf : -(1 / 2) < f) :
    edgeU a b f = g / (√2 * s) * EE g 1 (-g) 0 f := by
  have hp : 0 < 16 / 27 + 0.6 * g * f := by nlinarith
  have e1 : 1 - lt a b f = 16 / 27 + 0.6 * g * f := by unfold lt; rw [hg]; ring
  have e2 : 11 / 27 - lt a b f = 0.6 * g * f := by unfold lt; rw [hg]; ring
  have e3 : lX a b + lY b - 1 - lt a b f = 16 / 27 + 0.6 * g * f - g := by
    unfold lt lX lY; rw [hg]; ring
  unfold edgeU EE
  rw [mul_assoc (2 * (1 - lt a b f)), e1, sqrt_split hp hs h, e2, e3]
  have hr := Real.sqrt_pos.2 hp
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp
  ring

theorem s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem s2p : (0 : ℝ) < √2 := by positivity

theorem edge_O {f : ℝ} (hf : -(1 / 2) < f) : edgeU 0 0 f = EE 1 1 (-1) 0 f := by
  rw [edgeU_EE 0 0 1 (√2 / 2) (by norm_num) (by norm_num) le_rfl (by positivity)
    (by rw [div_pow, s2]; unfold lX lY; norm_num) hf]
  have h : 1 / (√2 * (√2 / 2)) = 1 := by
    rw [show √2 * (√2 / 2) = √2 ^ 2 / 2 by ring, s2]; norm_num
  rw [h, one_mul]
theorem edge_B {f : ℝ} (hf : -(1 / 2) < f) : edgeU 0 1 f = EE 0.74 1 (-0.74) 0 f := by
  rw [edgeU_EE 0 1 0.74 (√2 * 0.37) (by norm_num) (by norm_num) (by norm_num)
    (mul_pos s2p (by norm_num)) (by rw [mul_pow, s2]; unfold lX lY; norm_num) hf]
  have h : 0.74 / (√2 * (√2 * 0.37)) = 1 := by
    rw [show √2 * (√2 * 0.37) = √2 ^ 2 * 0.37 by ring, s2]; norm_num
  rw [h, one_mul]
theorem edge_A {f : ℝ} (hf : -(1 / 2) < f) :
    √(1 - (0.13 / 0.87) ^ 2) * edgeU 1 0 f = EE 0.87 1 (-0.87) 0 f := by
  have hz : 0 < √(1 - (0.13 / 0.87) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have hz2 : √(1 - (0.13 / 0.87) ^ 2) ^ 2 = 1 - (0.13 / 0.87) ^ 2 := Real.sq_sqrt (by norm_num)
  rw [edgeU_EE 1 0 0.87 (0.87 * √(1 - (0.13 / 0.87) ^ 2) / √2) (by norm_num) (by norm_num)
    (by norm_num) (by positivity)
    (by rw [div_pow, mul_pow, s2, hz2]; unfold lX lY; norm_num) hf]
  have := s2p
  field_simp

theorem edge_M {β f : ℝ} :
    edgeMix β f = EE 1 (1 - 1.5 * β) (-1 + β * (3 + 16 / 27) / 2) (16 / 27 * β / 2) f := by
  unfold edgeMix EE
  simp only [mul_one]
  ring

theorem good_1 {g : ℝ} (h0 : 0.74 ≤ g) : Good 1 (-g) 0 :=
  good_of le_rfl (by norm_num) (by nlinarith) (by nlinarith) (by nlinarith)
theorem good_β {β : ℝ} (h : β = 0.065 ∨ β = 0.13) :
    Good (1 - 1.5 * β) (-1 + β * (3 + 16 / 27) / 2) (16 / 27 * β / 2) := by
  rcases h with rfl | rfl <;> apply good_of <;> norm_num

/-- the fourth derivatives of the five corrected entries: all nonpositive, and below `-1/4` at
`A` and `OA` -/
theorem entU_D4 (I : Fin 5) : ∃ G, D4 (entU I) G ∧ (∀ f ∈ Icc (0 : ℝ) 1, G f ≤ 0) ∧
    (I = 1 ∨ I = 3 → ∀ f ∈ Icc (0 : ℝ) 1, G f ≤ -(1 / 4)) := by
  have hO := EE_D4 1 (-1) 0 one_pos le_rfl
  have nO' : ∀ f ∈ Icc (0 : ℝ) 1, E4 1 1 (-1) 0 f ≤ 0 := fun f hf =>
    E4_nonpos one_pos (good_1 (by norm_num)) hf.1
  fin_cases I
  · exact ⟨_, hO.congr' fun f hf _ => edge_O hf, nO', by simp⟩
  · have hA := EE_D4 (g := 0.87) 1 (-0.87) 0 (by norm_num) (by norm_num)
    have hlt : ∀ f ∈ Icc (0 : ℝ) 1, E4 0.87 1 (-0.87) 0 f < -(1 / 4) := fun f hf =>
      E4_lt (s := 1.0558) (by norm_num) (good_1 (by norm_num)) hf.1 hf.2
        (by norm_num) (by norm_num) (by norm_num)
    have hle : ∀ f ∈ Icc (0 : ℝ) 1,
        E4 0.87 1 (-0.87) 0 f + 0.13 ^ 2 / 2 * E4 1 1 (-1) 0 f ≤ -(1 / 4) := fun f hf => by
      have := nO' f hf
      have := hlt f hf
      nlinarith
    refine ⟨_, (hA.add (hO.smul (0.13 ^ 2 / 2))).congr' fun f hf _ => ?_,
      fun f hf => (hle f hf).trans (by norm_num), fun _ => hle⟩
    change √(1 - (0.13 / 0.87) ^ 2) * edgeU 1 0 f + 0.13 ^ 2 / 2 * edgeU 0 0 f = _
    rw [edge_A hf, edge_O hf]
  · exact ⟨_, (EE_D4 (g := 0.74) 1 (-0.74) 0 (by norm_num) (by norm_num)).congr'
      fun f hf _ => edge_B hf, fun f hf => E4_nonpos (by norm_num)
        (good_1 le_rfl) hf.1, by simp⟩
  · have hlt : ∀ f ∈ Icc (0 : ℝ) 1, _ < -(1 / 4 : ℝ) := fun f hf =>
      E4_lt (g := 1) (s := 1.0921) one_pos (good_β (Or.inl rfl)) hf.1 hf.2
        (by norm_num) (by norm_num) (by norm_num)
    exact ⟨_, (EE_D4 _ _ _ one_pos le_rfl).congr' fun f _ _ => edge_M,
      fun f hf => (hlt f hf).le.trans (by norm_num), fun _ f hf => (hlt f hf).le⟩
  · exact ⟨_, (EE_D4 _ _ _ one_pos le_rfl).congr' fun f _ _ => edge_M,
      fun f hf => E4_nonpos one_pos (good_β (Or.inr rfl)) hf.1, by simp⟩

end KeplerHand.Ch20
