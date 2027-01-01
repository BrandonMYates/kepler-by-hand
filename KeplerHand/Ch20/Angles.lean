module

public import KeplerHand.Ch20.Table
public import KeplerHand.Contracts.LongDefs
public import KeplerHand.Trig

/-! Chapter 20, subsection "The angles": the fourth derivatives of the five angle entries. -/

@[expose] public section

namespace KeplerHand.Ch20
open KeplerHand.Long Set

/-- `F` has four derivatives on `[0,1]` and the last one is `G`. -/
def D4 (F G : ℝ → ℝ) : Prop := ∃ F1 F2 F3 : ℝ → ℝ, ∀ f ∈ Icc (0 : ℝ) 1,
  HasDerivAt F (F1 f) f ∧ HasDerivAt F1 (F2 f) f ∧ HasDerivAt F2 (F3 f) f ∧ HasDerivAt F3 (G f) f

theorem D4.add {F G F' G' : ℝ → ℝ} (h : D4 F G) (k : D4 F' G') :
    D4 (fun f => F f + F' f) (fun f => G f + G' f) := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨a', b', c', k⟩ := k
  exact ⟨fun f => a f + a' f, fun f => b f + b' f, fun f => c f + c' f, fun f hf =>
    ⟨(h f hf).1.add (k f hf).1, (h f hf).2.1.add (k f hf).2.1,
      (h f hf).2.2.1.add (k f hf).2.2.1, (h f hf).2.2.2.add (k f hf).2.2.2⟩⟩
theorem D4.smul {F G : ℝ → ℝ} (c : ℝ) (h : D4 F G) :
    D4 (fun f => c * F f) (fun f => c * G f) := by
  obtain ⟨a, b, d, h⟩ := h
  exact ⟨fun f => c * a f, fun f => c * b f, fun f => c * d f, fun f hf =>
    ⟨(h f hf).1.const_mul c, (h f hf).2.1.const_mul c, (h f hf).2.2.1.const_mul c,
      (h f hf).2.2.2.const_mul c⟩⟩
/-- the functions need only agree for `-1/2 < f < 3/2` -/
theorem D4.congr' {F G F' : ℝ → ℝ} (h : D4 F G) (e : ∀ f, -(1 / 2) < f → f < 3 / 2 → F' f = F f) :
    D4 F' G := by
  obtain ⟨a, b, d, h⟩ := h
  refine ⟨a, b, d, fun f hf => ⟨(h f hf).1.congr_of_eventuallyEq ?_, (h f hf).2.1,
    (h f hf).2.2.1, (h f hf).2.2.2⟩⟩
  filter_upwards [Ioo_mem_nhds (show -(1 / 2) < f by linarith [hf.1])
    (show f < 3 / 2 by linarith [hf.2])] with x hx using e x hx.1 hx.2
theorem D4.congr {F G F' G' : ℝ → ℝ} (h : D4 F G) (e : ∀ f, F' f = F f)
    (e' : ∀ f ∈ Icc (0 : ℝ) 1, G' f = G f) : D4 F' G' := by
  obtain rfl : F' = F := funext e
  obtain ⟨a, b, d, h⟩ := h
  exact ⟨a, b, d, fun f hf => ⟨(h f hf).1, (h f hf).2.1, (h f hf).2.2.1, by
    rw [e' f hf]; exact (h f hf).2.2.2⟩⟩

/-- positivity of `D, S, p` on the interval -/
def Nd.Pos (N : Nd) : Prop :=
  ∀ f ∈ Icc (0 : ℝ) 1, 0 < ev N.DL f ∧ 0 < ev N.SL f ∧ 0 < ev N.pL f

theorem R_D4 {N : Nd} (hN : N.Pos) (i k : ℕ) (P : List ℚ) :
    D4 (R N 0 i k P) (R N 4 (ex (ex (ex (ex i)))) (ex (ex (ex (ex k)))) (N.st4 i k P)) :=
  ⟨_, _, _, fun f hf => ⟨R_deriv N 0 i k P (hN f hf).1 (hN f hf).2.1 (hN f hf).2.2,
    R_deriv N 1 _ _ _ (hN f hf).1 (hN f hf).2.1 (hN f hf).2.2,
    R_deriv N 2 _ _ _ (hN f hf).1 (hN f hf).2.1 (hN f hf).2.2,
    R_deriv N 3 _ _ _ (hN f hf).1 (hN f hf).2.1 (hN f hf).2.2⟩⟩
theorem R_D4' {N : Nd} (hN : N.Pos) {F : ℝ → ℝ} {i k : ℕ} {P : List ℚ}
    (h : ∀ f ∈ Icc (0 : ℝ) 1, HasDerivAt F (R N 0 i k P f) f) :
    D4 F (R N 3 (ex (ex (ex i))) (ex (ex (ex k))) (N.st3 i k P)) :=
  ⟨_, _, _, fun f hf => ⟨h f hf, R_deriv N 0 i k P (hN f hf).1 (hN f hf).2.1 (hN f hf).2.2,
    R_deriv N 1 _ _ _ (hN f hf).1 (hN f hf).2.1 (hN f hf).2.2,
    R_deriv N 2 _ _ _ (hN f hf).1 (hN f hf).2.1 (hN f hf).2.2⟩⟩

theorem ev_tL (N : Nd) (f : ℝ) : ev N.tL f = 11 / 27 - N.l * f := by
  simp [Nd.tL]; ring
theorem ev_SL (N : Nd) (f : ℝ) : ev N.SL f = 1 + ev N.tL f := by
  simp [Nd.SL, Nd.tL]; ring
theorem ev_pL (N : Nd) (f : ℝ) : ev N.pL f = 1 - ev N.tL f := by
  simp [Nd.pL, Nd.tL]; ring
theorem ev_DL (N : Nd) (f : ℝ) : ev N.DL f = gramD (ev N.tL f) N.X N.Y := by
  simp [Nd.DL, gramD]; ring

theorem pos_O : nO.Pos := by
  intro f hf
  obtain ⟨h0, h1⟩ := hf
  rw [ev_DL, ev_SL, ev_pL, ev_tL]
  simp only [nO, gramD]; push_cast
  refine ⟨by nlinarith, by linarith, by linarith⟩
theorem pos_A : nA.Pos := by
  intro f hf
  obtain ⟨h0, h1⟩ := hf
  rw [ev_DL, ev_SL, ev_pL, ev_tL]
  simp only [nA, gramD]; push_cast
  refine ⟨by nlinarith, by linarith, by linarith⟩
theorem pos_B : nB.Pos := by
  intro f hf
  obtain ⟨h0, h1⟩ := hf
  rw [ev_DL, ev_SL, ev_pL, ev_tL]
  simp only [nB, gramD]; push_cast
  refine ⟨by nlinarith, by linarith, by linarith⟩

/-- the dots of the node in `(-1,1)` -/
def Nd.In (N : Nd) : Prop := (-1 < N.X ∧ N.X < 1) ∧ -1 < N.Y ∧ N.Y < 1

theorem dots {N : Nd} (hN : N.Pos) (hi : N.In) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    TriDots (ev N.tL f) N.X N.Y := by
  obtain ⟨hD, hS, hp⟩ := hN f hf
  rw [ev_SL] at hS; rw [ev_pL] at hp; rw [ev_DL] at hD
  exact ⟨by linarith, by linarith, by exact_mod_cast hi.1.1, by exact_mod_cast hi.1.2,
    by exact_mod_cast hi.2.1, by exact_mod_cast hi.2.2, hD⟩

theorem d_t (N : Nd) (f : ℝ) : HasDerivAt (ev N.tL) (-(N.l : ℝ)) f := by
  simpa [Nd.tL, pder, padd] using hasDerivAt_ev N.tL f

/-- the cosine rule: `α₁' = l Z` -/
theorem d_ang1 {N : Nd} (hN : N.Pos) (hi : N.In) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun f => ang (ev N.tL f) N.X N.Y) (R N 0 0 0 [N.l] f) f := by
  have h := dots hN hi hf
  refine (angDeriv _ _ _ _ _ _ f (d_t N f) (hasDerivAt_const f (N.X : ℝ))
    (hasDerivAt_const f (N.Y : ℝ)) h).congr_deriv ?_
  simp [R, ev_DL]

/-- `-α₂' = l Z (Y - X t)/(S p)` -/
theorem d_ang2 {N : Nd} (hN : N.Pos) (hi : N.In) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun f => ang N.X N.Y (ev N.tL f))
      (-(N.l * (N.Y - N.X * ev N.tL f)) / (√(ev N.DL f) * ev N.SL f * ev N.pL f)) f := by
  have h := dots hN hi hf
  have hS := (hN f hf).2.1
  have hp := (hN f hf).2.2
  have hD := Real.sqrt_pos.2 (hN f hf).1
  refine (angDeriv _ _ _ _ _ _ f (hasDerivAt_const f (N.X : ℝ))
    (hasDerivAt_const f (N.Y : ℝ)) (d_t N f) h.rot).congr_deriv ?_
  have e : 1 - ev N.tL f ^ 2 = ev N.SL f * ev N.pL f := by rw [ev_SL, ev_pL]; ring
  have eD : gramD N.X N.Y (ev N.tL f) = ev N.DL f := by rw [gramD_rot, ev_DL]
  rw [e, eD]
  field_simp
  ring

/-- `-α₃' = l Z (X - Y t)/(S p)` -/
theorem d_ang3 {N : Nd} (hN : N.Pos) (hi : N.In) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun f => ang N.Y (ev N.tL f) N.X)
      (-(N.l * (N.X - N.Y * ev N.tL f)) / (√(ev N.DL f) * ev N.SL f * ev N.pL f)) f := by
  have h := dots hN hi hf
  have hS := (hN f hf).2.1
  have hp := (hN f hf).2.2
  have hD := Real.sqrt_pos.2 (hN f hf).1
  refine (angDeriv _ _ _ _ _ _ f (hasDerivAt_const f (N.Y : ℝ)) (d_t N f)
    (hasDerivAt_const f (N.X : ℝ)) h.rot.rot).congr_deriv ?_
  have e : 1 - ev N.tL f ^ 2 = ev N.SL f * ev N.pL f := by rw [ev_SL, ev_pL]; ring
  have eD : gramD N.Y (ev N.tL f) N.X = ev N.DL f := by
    rw [ev_DL]; exact (gramD_rot _ _ _).symm
  rw [e, eD]
  field_simp
  ring

/-! ### Fourth derivatives of the three angles at a node -/

/-- the multipliers `D^(7/2) S^4` and `D^(7/2) S^4 p^4`, `D^(9/2) S^5` -/
noncomputable def Bs (N : Nd) (h i k : ℕ) (f : ℝ) : ℝ :=
  ev N.DL f ^ h * √(ev N.DL f) * ev N.SL f ^ i * ev N.pL f ^ k
theorem Bs_pos {N : Nd} (hN : N.Pos) (h i k : ℕ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    0 < Bs N h i k f := by
  obtain ⟨hD, hS, hp⟩ := hN f hf
  have := Real.sqrt_pos.2 hD
  unfold Bs; positivity

theorem D4_1 {N : Nd} (hN : N.Pos) (hi : N.In) (k : ℕ) :
    D4 (fun f => ang (ev N.tL f) N.X N.Y - Astar)
      (fun f => -(ev (pmul (pmul N.u4 (ppow N.SL 4)) (ppow N.pL k)) f) / Bs N 3 4 k f) := by
  refine (R_D4' hN (i := 0) (k := 0) (P := [N.l])
    (fun f hf => (d_ang1 hN hi hf).sub_const Astar)).congr (fun _ => rfl) fun f hf => ?_
  obtain ⟨hD, hS, hp⟩ := hN f hf
  have := Real.sqrt_pos.2 hD
  simp only [R, Bs, ex, ite_true, Nd.u4, ev_pmul, ev_psc, ev_ppow, pow_zero, mul_one]
  push_cast
  field_simp

theorem D4_2 {N : Nd} (hN : N.Pos) (hi : N.In) :
    D4 (fun f => ang N.X N.Y (ev N.tL f) - Astar)
      (fun f => -(ev N.v4 f) / Bs N 3 4 4 f) := by
  have h := R_D4' hN (F := fun f => -(ang N.X N.Y (ev N.tL f) - Astar)) (i := 1) (k := 1)
    (P := psc N.l (padd [N.Y] (psc (-N.X) N.tL)))
    (fun f hf => ((d_ang2 hN hi hf).sub_const Astar).neg.congr_deriv (by
      simp [R]; ring))
  refine (h.smul (-1)).congr (fun _ => by ring) fun f hf => ?_
  simp only [R, Bs, ex, Nd.v4]; norm_num; ring

theorem D4_3 {N : Nd} (hN : N.Pos) (hi : N.In) :
    D4 (fun f => ang N.Y (ev N.tL f) N.X - Astar)
      (fun f => -(ev N.z4 f) / Bs N 3 4 4 f) := by
  have h := R_D4' hN (F := fun f => -(ang N.Y (ev N.tL f) N.X - Astar)) (i := 1) (k := 1)
    (P := psc N.l (padd [N.X] (psc (-N.Y) N.tL)))
    (fun f hf => ((d_ang3 hN hi hf).sub_const Astar).neg.congr_deriv (by
      simp [R]; ring))
  refine (h.smul (-1)).congr (fun _ => by ring) fun f hf => ?_
  simp only [R, Bs, ex, Nd.z4]; norm_num; ring

/-- the case `X = Y`, with `p` cancelled -/
theorem D4_e {N : Nd} (hN : N.Pos) (hi : N.In) (hXY : N.Y = N.X) :
    D4 (fun f => ang N.X N.Y (ev N.tL f) - Astar) (fun f => -(ev N.e4 f) / Bs N 3 4 0 f) := by
  have h := R_D4' hN (F := fun f => -(ang N.X N.Y (ev N.tL f) - Astar)) (i := 1) (k := 0)
    (P := [N.l * N.X])
    (fun f hf => ((d_ang2 hN hi hf).sub_const Astar).neg.congr_deriv (by
      obtain ⟨hD, hS, hp⟩ := hN f hf
      have := Real.sqrt_pos.2 hD
      have e : (N.X : ℝ) - N.X * ev N.tL f = N.X * ev N.pL f := by rw [ev_pL]; ring
      rw [hXY, e]
      simp [R]
      field_simp))
  refine (h.smul (-1)).congr (fun _ => by ring) fun f hf => ?_
  simp only [R, Bs, ex, Nd.e4]; norm_num; ring

/-! ### The entries of `LongDefs` -/

theorem in_O : nO.In := by unfold Nd.In nO; norm_num
theorem in_A : nA.In := by unfold Nd.In nA; norm_num
theorem in_B : nB.In := by unfold Nd.In nB; norm_num

/-- minus the fourth derivative of angle `i`, times the multiplier -/
def Tab.P (T : Tab) (i : Fin 3) : List ℚ := ![T.U, T.V, T.Z] i

theorem dev_O (i : Fin 3) : D4 (dev i 0 0) (fun f => -(ev (tO.P i) f) / Bs nO 3 4 0 f) := by
  have e : ∀ f, lt 0 0 f = ev nO.tL f := fun f => by
    rw [ev_tL]; unfold lt nO; push_cast; ring
  have eX : lX 0 0 = (nO.X : ℝ) := by unfold lX nO; norm_num
  have eY : lY 0 = (nO.Y : ℝ) := by unfold lY nO; norm_num
  have h2 := D4_e pos_O in_O rfl
  fin_cases i
  · refine (D4_1 pos_O in_O 0).congr (fun f => by simp [dev, e, eX, eY]) fun f _ => ?_
    simp [Tab.P, tO]
  · exact h2.congr (fun f => by simp [dev, e, eX, eY]) fun f _ => by simp [Tab.P, tO]
  · refine h2.congr (fun f => ?_) fun f _ => by simp [Tab.P, tO]
    simp only [dev, e, eX, eY]
    exact congrArg (· - Astar) (ang_swap _ _ _)

theorem dev_B (i : Fin 3) : D4 (dev i 0 1) (fun f => -(ev (tB.P i) f) / Bs nB 3 4 0 f) := by
  have e : ∀ f, lt 0 1 f = ev nB.tL f := fun f => by
    rw [ev_tL]; unfold lt nB; push_cast; ring
  have eX : lX 0 1 = (nB.X : ℝ) := by unfold lX nB; norm_num
  have eY : lY 1 = (nB.Y : ℝ) := by unfold lY nB; norm_num
  have h2 := D4_e pos_B in_B rfl
  fin_cases i
  · refine (D4_1 pos_B in_B 0).congr (fun f => by simp [dev, e, eX, eY]) fun f _ => ?_
    simp [Tab.P, tB]
  · exact h2.congr (fun f => by simp [dev, e, eX, eY]) fun f _ => by simp [Tab.P, tB]
  · refine h2.congr (fun f => ?_) fun f _ => by simp [Tab.P, tB]
    simp only [dev, e, eX, eY]
    exact congrArg (· - Astar) (ang_swap _ _ _)

theorem dev_A (i : Fin 3) : D4 (dev i 1 0) (fun f => -(ev (tA.P i) f) / Bs nA 3 4 4 f) := by
  have e : ∀ f, lt 1 0 f = ev nA.tL f := fun f => by
    rw [ev_tL]; unfold lt nA; push_cast; ring
  have eX : lX 1 0 = (nA.X : ℝ) := by unfold lX nA; norm_num
  have eY : lY 0 = (nA.Y : ℝ) := by unfold lY nA; norm_num
  fin_cases i
  · exact (D4_1 pos_A in_A 4).congr (fun f => by simp [dev, e, eX, eY]) fun f _ => by
      simp [Tab.P, tA]
  · exact (D4_2 pos_A in_A).congr (fun f => by simp [dev, e, eX, eY]) fun f _ => by
      simp [Tab.P, tA]
  · exact (D4_3 pos_A in_A).congr (fun f => by simp [dev, e, eX, eY]) fun f _ => by
      simp [Tab.P, tA]

/-- the increments at the mixed entries -/
theorem mix_1 (β u v : ℚ) : D4 (mixInc 0 β u v) (fun f => β * ev h4 f / Bs nO 4 0 0 f) := by
  refine ((R_D4 pos_O 0 0 HL).smul β).congr (fun f => ?_) fun f _ => ?_
  · have e : lt 0 0 f = ev nO.tL f := by rw [ev_tL]; unfold lt nO; push_cast; ring
    have e2 : gramD (ev nO.tL f) (1 / 2) (1 / 2) = ev nO.DL f := by
      rw [ev_DL]; unfold nO; push_cast; rfl
    simp only [mixInc, e, e2, R, HL]
    simp; ring
  · simp [R, Bs, ex, h4]; ring
theorem mix_2 (β u v : ℚ) :
    D4 (mixInc 1 β u v) (fun f => -(β * ev (b4 u v) f) / Bs nO 4 5 0 f) := by
  have h : D4 (mixInc 1 β u v) (fun f => -β * R nO 4 5 0 (b4 u v) f) := by
    refine ((R_D4 pos_O 1 0 (BL u v)).smul (-β)).congr' fun f hf hf1 => ?_
    have e : lt 0 0 f = ev nO.tL f := by rw [ev_tL]; unfold lt nO; push_cast; ring
    have e2 : gramD (ev nO.tL f) (1 / 2) (1 / 2) = ev nO.DL f := by
      rw [ev_DL]; unfold nO; push_cast; rfl
    have hS : 0 < 1 + ev nO.tL f := by
      rw [ev_tL]; unfold nO; push_cast; linarith
    have eB : ev (BL u v) f =
        (u + v * (4 / 3) * (1 - ev nO.tL f)) * (1 + ev nO.tL f) - 19 / 27 := by
      rw [← ev_SL, ← ev_pL]
      simp only [BL, ev_padd, ev_pmul, ev_psc, ev_cons, ev_nil]
      push_cast; ring
    simp only [mixInc, e, e2, R, eB, ev_SL]
    obtain ⟨T, eT⟩ : ∃ T, T = ev nO.tL f := ⟨_, rfl⟩
    rw [← eT] at hS ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, pow_zero, pow_one, one_mul, mul_one]
    obtain ⟨r, er⟩ : ∃ r, r = √(ev nO.DL f) := ⟨_, rfl⟩
    rw [← er]
    rcases eq_or_ne r 0 with h0 | h0
    · simp [h0]
    field_simp
    ring
  exact h.congr (fun _ => rfl) fun f _ => by simp only [R, Bs]; ring

theorem ent_mix {β u v u' v' : ℚ} {F : Fin 3 → ℝ → ℝ}
    (h0 : ∀ f, F 0 f = dev 0 0 0 f + mixInc 0 β 0 0 f)
    (h1 : ∀ f, F 1 f = dev 1 0 0 f + mixInc 1 β u v f)
    (h2 : ∀ f, F 2 f = dev 2 0 0 f + mixInc 1 β u' v' f) (i : Fin 3) :
    D4 (F i) (fun f => -(ev ((tM β u v u' v').P i) f) / Bs nO 4 5 0 f) := by
  fin_cases i
  · refine ((dev_O 0).add (mix_1 β 0 0)).congr (fun f => by simpa using h0 f) fun f hf => ?_
    obtain ⟨hD, hS, hp⟩ := pos_O f hf
    have := Real.sqrt_pos.2 hD
    simp [Tab.P, tM, tO, Bs]
    field_simp
    ring
  · refine ((dev_O 1).add (mix_2 β u v)).congr h1 fun f hf => ?_
    obtain ⟨hD, hS, hp⟩ := pos_O f hf
    have := Real.sqrt_pos.2 hD
    simp [Tab.P, tM, tO, Bs]
    field_simp
    ring
  · refine ((dev_O 2).add (mix_2 β u' v')).congr h2 fun f hf => ?_
    obtain ⟨hD, hS, hp⟩ := pos_O f hf
    have := Real.sqrt_pos.2 hD
    simp [Tab.P, tM, tO, Bs]
    field_simp
    ring

theorem ent_OA (i : Fin 3) : D4 (ent 3 i) (fun f => -(ev (tOA.P i) f) / Bs nO 4 5 0 f) := by
  refine ent_mix (F := ent 3) (fun f => ?_) (fun f => ?_) (fun f => ?_) i <;>
    simp [ent] <;> norm_num
theorem ent_OB (i : Fin 3) : D4 (ent 4 i) (fun f => -(ev (tOB.P i) f) / Bs nO 4 5 0 f) := by
  refine ent_mix (F := ent 4) (fun f => ?_) (fun f => ?_) (fun f => ?_) i <;>
    simp [ent] <;> norm_num

end KeplerHand.Ch20
