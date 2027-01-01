module

public import KeplerHand.Numerics.Cos

/-! Expressions, their interval evaluation and the box check. -/

@[expose] public section

namespace KeplerHand.Num

inductive E
  | rat (n : ℤ) (d : ℕ)
  | var (i : ℕ)
  | pi
  | add (a b : E) | sub (a b : E) | mul (a b : E) | div (a b : E)
  | neg (a : E) | inv (a : E) | pow (a : E) (n : ℕ)
  | sqrt (a : E) | root (k : ℕ) (a : E)
  | atan (a : E) | acos (a : E) | asin (a : E) | cos (a : E) | sin (a : E)
  | abs (a : E) | min (a b : E) | max (a b : E)
deriving Repr, DecidableEq

/-- value of a list at `i`, zero outside -/
def env (l : List ℝ) (i : ℕ) : ℝ := l.getD i 0

noncomputable def E.eval (v : List ℝ) : E → ℝ
  | rat n d => (n : ℝ) / (d : ℝ)
  | var i => env v i
  | pi => Real.pi
  | add a b => a.eval v + b.eval v
  | sub a b => a.eval v - b.eval v
  | mul a b => a.eval v * b.eval v
  | div a b => a.eval v / b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹
  | pow a n => a.eval v ^ n
  | sqrt a => Real.sqrt (a.eval v)
  | root k a => a.eval v ^ ((k : ℝ)⁻¹)
  | atan a => Real.arctan (a.eval v)
  | acos a => Real.arccos (a.eval v)
  | asin a => Real.arcsin (a.eval v)
  | cos a => Real.cos (a.eval v)
  | sin a => Real.sin (a.eval v)
  | abs a => |a.eval v|
  | min a b => Min.min (a.eval v) (b.eval v)
  | max a b => Max.max (a.eval v) (b.eval v)

def ap1 (f : I → Option I) : Option I → Option I
  | some a => f a
  | none => none
def ap2 (f : I → I → Option I) : Option I → Option I → Option I
  | some a, some b => f a b
  | _, _ => none

def E.ival (S : ℕ) (v : List I) : E → Option I
  | rat n d => if 0 < d then some (I.rat S n d) else none
  | var i => v[i]?
  | pi => some (I.pi S)
  | add a b => ap2 (fun x y => some (x.add y)) (a.ival S v) (b.ival S v)
  | sub a b => ap2 (fun x y => some (x.sub y)) (a.ival S v) (b.ival S v)
  | mul a b =>
    if a = b then ap1 (fun x => some (x.pow' S 2)) (a.ival S v)
    else ap2 (fun x y => some (x.mul S y)) (a.ival S v) (b.ival S v)
  | div a b => ap2 (fun x y => (y.inv S).map (x.mul S)) (a.ival S v) (b.ival S v)
  | neg a => ap1 (fun x => some x.neg) (a.ival S v)
  | inv a => ap1 (I.inv S) (a.ival S v)
  | pow a n => ap1 (fun x => some (x.pow' S n)) (a.ival S v)
  | sqrt a => ap1 (fun x => some (x.sqrt S)) (a.ival S v)
  | root k a => ap1 (I.root S k) (a.ival S v)
  | atan a => ap1 (I.atan S) (a.ival S v)
  | acos a => ap1 (I.acos S) (a.ival S v)
  | asin a => ap1 (fun x => (x.acos S).map (((I.pi S).divN 2).sub ·)) (a.ival S v)
  | cos a => ap1 (I.cos S) (a.ival S v)
  | sin a => ap1 (I.sin S) (a.ival S v)
  | abs a => ap1 (fun x => some x.iabs) (a.ival S v)
  | min a b => ap2 (fun x y => some (x.imin y)) (a.ival S v) (b.ival S v)
  | max a b => ap2 (fun x y => some (x.imax y)) (a.ival S v) (b.ival S v)

lemma ap1_some {f : I → Option I} {o : Option I} {c : I} (h : ap1 f o = some c) :
    ∃ a, o = some a ∧ f a = some c := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩
lemma ap2_some {f : I → I → Option I} {o p : Option I} {c : I} (h : ap2 f o p = some c) :
    ∃ a b, o = some a ∧ p = some b ∧ f a b = some c := by
  cases o with
  | none => cases h
  | some a =>
    cases p with
    | none => cases h
    | some b => exact ⟨a, b, rfl, rfl, h⟩

/-- the box contains the point -/
def InBox (S : ℕ) (v : List ℝ) (b : List I) : Prop := ∀ i a, b[i]? = some a → Mem S (env v i) a

theorem mem_ival {S : ℕ} (hS : 0 < S) {v : List ℝ} {b : List I} (hv : InBox S v b) :
    ∀ (e : E) {c : I}, e.ival S b = some c → Mem S (e.eval v) c := by
  intro e
  induction e with
  | rat n d =>
    intro c h
    simp only [E.ival] at h
    split_ifs at h with p
    obtain rfl := Option.some.inj h
    exact mem_rat hS n p
  | var i => intro c h; exact hv i c h
  | pi => intro c h; obtain rfl := Option.some.inj h; exact mem_pi S
  | add a b iha ihb =>
    intro c h
    obtain ⟨x, y, hx, hy, h⟩ := ap2_some h
    obtain rfl := Option.some.inj h
    exact mem_add (iha hx) (ihb hy)
  | sub a b iha ihb =>
    intro c h
    obtain ⟨x, y, hx, hy, h⟩ := ap2_some h
    obtain rfl := Option.some.inj h
    exact mem_sub (iha hx) (ihb hy)
  | mul a b iha ihb =>
    intro c h
    simp only [E.ival] at h
    split_ifs at h with p
    · subst p
      obtain ⟨x, hx, h⟩ := ap1_some h
      obtain rfl := Option.some.inj h
      have := mem_pow' hS (iha hx) 2
      rwa [sq] at this
    · obtain ⟨x, y, hx, hy, h⟩ := ap2_some h
      obtain rfl := Option.some.inj h
      exact mem_mul hS (iha hx) (ihb hy)
  | div a b iha ihb =>
    intro c h
    obtain ⟨x, y, hx, hy, h⟩ := ap2_some h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    have := mem_mul hS (iha hx) (mem_inv hS (ihb hy) hd)
    rwa [← div_eq_mul_inv] at this
  | neg a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    obtain rfl := Option.some.inj h
    exact mem_neg (iha hx)
  | inv a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    exact mem_inv hS (iha hx) h
  | pow a n iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    obtain rfl := Option.some.inj h
    exact mem_pow' hS (iha hx) n
  | sqrt a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    obtain rfl := Option.some.inj h
    exact mem_sqrt (iha hx)
  | root k a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    exact mem_root hS (iha hx) h
  | atan a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    exact mem_atan hS (iha hx) h
  | acos a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    exact mem_acos hS (iha hx) h
  | asin a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    have h2 : Mem S (Real.pi / 2) ((I.pi S).divN 2) := by
      exact_mod_cast mem_divN (n := 2) (by norm_num) (mem_pi S)
    have := mem_sub h2 (mem_acos hS (iha hx) hd)
    rwa [Real.arccos, sub_sub_cancel] at this
  | cos a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    exact mem_cos hS (iha hx) h
  | sin a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    exact mem_sin hS (iha hx) h
  | abs a iha =>
    intro c h
    obtain ⟨x, hx, h⟩ := ap1_some h
    obtain rfl := Option.some.inj h
    exact mem_abs hS (iha hx)
  | min a b iha ihb =>
    intro c h
    obtain ⟨x, y, hx, hy, h⟩ := ap2_some h
    obtain rfl := Option.some.inj h
    exact mem_min hS (iha hx) (ihb hy)
  | max a b iha ihb =>
    intro c h
    obtain ⟨x, y, hx, hy, h⟩ := ap2_some h
    obtain rfl := Option.some.inj h
    exact mem_max hS (iha hx) (ihb hy)

/-- `true` for a strict claim `0 < e`, `false` for `0 ≤ e` -/
abbrev Claim := Bool × E
def Claim.Holds (v : List ℝ) (c : Claim) : Prop :=
  match c.1 with
  | true => 0 < c.2.eval v
  | false => 0 ≤ c.2.eval v

/-- the claim holds on the whole box by one evaluation -/
def Claim.ok (S : ℕ) (b : List I) (c : Claim) : Bool :=
  match c.2.ival S b with
  | none => false
  | some a => match c.1 with
    | true => decide (0 < a.lo)
    | false => decide (0 ≤ a.lo)

lemma Claim.ok_holds {S : ℕ} (hS : 0 < S) {v : List ℝ} {b : List I} (hv : InBox S v b)
    {c : Claim} (h : c.ok S b = true) : c.Holds v := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨s, e⟩ := c
  unfold Claim.ok at h
  split at h
  · cases h
  · rename_i a ha
    have := (mem_ival hS hv e ha).1
    cases s
    · have h : (0 : ℝ) ≤ a.lo := by exact_mod_cast of_decide_eq_true h
      exact nonneg_of_mul_nonneg_left (h.trans this) hS'
    · have h : (0 : ℝ) < a.lo := by exact_mod_cast of_decide_eq_true h
      exact pos_of_mul_pos_left (h.trans_le this) hS'.le

/-- index of the widest side -/
def widest : List I → ℕ → ℕ × ℤ
  | [], _ => (0, -1)
  | a :: l, i =>
    let r := widest l (i + 1)
    if r.2 ≤ a.hi - a.lo then (i, a.hi - a.lo) else r

/-- some claim holds at each point: evaluate, and halve the widest side at most `n` times -/
def check (S : ℕ) (cs : List Claim) : ℕ → List I → Bool
  | 0, b => cs.any (Claim.ok S b)
  | n + 1, b =>
    match cs.any (Claim.ok S b) with
    | true => true
    | false =>
      let i := (widest b 0).1
      match b[i]? with
      | none => false
      | some a =>
        let m := (a.lo + a.hi) / 2
        match check S cs n (b.set i ⟨a.lo, m⟩) with
        | true => check S cs n (b.set i ⟨m, a.hi⟩)
        | false => false

lemma InBox.set {S : ℕ} {v : List ℝ} {b : List I} (hv : InBox S v b) (i : ℕ) {c : I}
    (hc : Mem S (env v i) c) : InBox S v (b.set i c) := by
  intro j a h
  rw [List.getElem?_set] at h
  split_ifs at h with h1 h2
  · subst h1; obtain rfl := Option.some.inj h; exact hc
  · exact hv j a h

theorem check_sound {S : ℕ} (hS : 0 < S) {cs : List Claim} {v : List ℝ} (n : ℕ) :
    ∀ {b : List I}, InBox S v b → check S cs n b = true → ∃ c ∈ cs, c.Holds v := by
  have base : ∀ {b : List I}, InBox S v b → cs.any (Claim.ok S b) = true →
      ∃ c ∈ cs, c.Holds v := by
    intro b hv h
    obtain ⟨c, hc, h⟩ := List.any_eq_true.1 h
    exact ⟨c, hc, Claim.ok_holds hS hv h⟩
  induction n with
  | zero => intro b hv h; exact base hv h
  | succ n ih =>
    intro b hv h
    unfold check at h
    split at h
    · exact base hv ‹_›
    · dsimp only at h
      split at h
      · cases h
      · rename_i a ha
        have hm := hv _ a ha
        split at h
        · rename_i h1
          rcases le_total (env v (widest b 0).1 * S) (((a.lo + a.hi) / 2 : ℤ) : ℝ) with p | p
          · have hb := hv.set (widest b 0).1 (c := ⟨a.lo, (a.lo + a.hi) / 2⟩) ⟨hm.1, p⟩
            exact ih hb h1
          · have hb := hv.set (widest b 0).1 (c := ⟨(a.lo + a.hi) / 2, a.hi⟩) ⟨p, hm.2⟩
            exact ih hb h
        · cases h

/-- a side of the input box, `n₁/d₁ ≤ x ≤ n₂/d₂` -/
structure Side where
  n₁ : ℤ
  d₁ : ℕ
  n₂ : ℤ
  d₂ : ℕ
def Side.toI (S : ℕ) (s : Side) : I := ⟨fdiv (s.n₁ * S) s.d₁, cdiv (s.n₂ * S) s.d₂⟩
/-- the point lies in the box -/
def Sides : List Side → List ℝ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | s :: b, x :: v => (0 < s.d₁ ∧ 0 < s.d₂ ∧ (s.n₁ : ℝ) / s.d₁ ≤ x ∧ x ≤ (s.n₂ : ℝ) / s.d₂) ∧
      Sides b v

lemma Sides.nil : Sides [] [] := trivial
lemma Sides.cons {n₁ n₂ : ℤ} {d₁ d₂ : ℕ} {x : ℝ} {b : List Side} {v : List ℝ}
    (h₁ : Nat.blt 0 d₁ = true) (h₂ : Nat.blt 0 d₂ = true)
    (h₃ : (n₁ : ℝ) / (d₁ : ℝ) ≤ x) (h₄ : x ≤ (n₂ : ℝ) / (d₂ : ℝ)) (h : Sides b v) :
    Sides (⟨n₁, d₁, n₂, d₂⟩ :: b) (x :: v) :=
  ⟨⟨by simpa using h₁, by simpa using h₂, h₃, h₄⟩, h⟩

lemma Sides.inBox {S : ℕ} : ∀ {b : List Side} {v : List ℝ}, Sides b v →
    InBox S v (b.map (Side.toI S))
  | [], _, _ => by intro i a h; simp at h
  | s :: b, [], h => h.elim
  | s :: b, x :: v, h => by
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    have h0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    intro i a hi
    cases i with
    | zero =>
      obtain rfl : Side.toI S s = a := by simpa using hi
      simp only [env, List.getD_cons_zero]
      constructor
      · refine (fdiv_le h1).trans ?_
        push_cast
        rw [mul_div_right_comm]; gcongr
      · refine le_trans ?_ (le_cdiv h2)
        push_cast
        rw [mul_div_right_comm]; gcongr
    | succ i =>
      have := Sides.inBox (S := S) h5 i a (by simpa using hi)
      simpa [env] using this

/-- main theorem: a successful kernel computation proves one of the claims -/
theorem box_check (p n : ℕ) (cs : List Claim) (b : List Side) (v : List ℝ) (hb : Sides b v)
    (h : check (2 ^ p) cs n (b.map (Side.toI (2 ^ p))) = true) : ∃ c ∈ cs, c.Holds v :=
  check_sound (by positivity) n hb.inBox h

/-- the claims as a disjunction, for refutation -/
def AllFail (v : List ℝ) : List Claim → Prop
  | [] => True
  | c :: cs => ¬ c.Holds v ∧ AllFail v cs
lemma AllFail.absurd {v : List ℝ} : ∀ {cs : List Claim}, AllFail v cs →
    (∃ c ∈ cs, c.Holds v) → False
  | [], _, h => by simp at h
  | c :: cs, h, ⟨d, hd, hh⟩ => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h.1 hh
    · exact AllFail.absurd h.2 ⟨d, hd, hh⟩

lemma AllFail.nil {v : List ℝ} : AllFail v [] := trivial
/-- a hypothesis `x ≤ y` refutes the claim `0 < x - y` -/
lemma AllFail.le {v : List ℝ} {cs : List Claim} {a b : E} {x y : ℝ} (h : x ≤ y)
    (ha : a.eval v = x) (hb : b.eval v = y) (t : AllFail v cs) :
    AllFail v ((true, .sub a b) :: cs) :=
  ⟨by simp only [Claim.Holds, E.eval, ha, hb]; linarith, t⟩
/-- a hypothesis `x < y` refutes the claim `0 ≤ x - y` -/
lemma AllFail.lt {v : List ℝ} {cs : List Claim} {a b : E} {x y : ℝ} (h : x < y)
    (ha : a.eval v = x) (hb : b.eval v = y) (t : AllFail v cs) :
    AllFail v ((false, .sub a b) :: cs) :=
  ⟨by simp only [Claim.Holds, E.eval, ha, hb]; linarith, t⟩

theorem refute (p n : ℕ) {cs : List Claim} {b : List Side} {v : List ℝ} (hb : Sides b v)
    (hf : AllFail v cs) (h : check (2 ^ p) cs n (b.map (Side.toI (2 ^ p))) = true) : False :=
  hf.absurd (box_check p n cs b v hb h)

end KeplerHand.Num
