module

public import KeplerHand.Contracts.Cons
public import KeplerHand.Cons.BarlowGeo

/-! Theorem 24.2: a nonempty packing in which every ball touches twelve others is a Barlow packing.
The proof follows Section 24, "Twelve contacts at every ball": around a bond, a layer, the stack.
Inputs: Corollary 24.1 (b) (`Cor1b`) and the metric half of Theorem 24.1 (`ShellAround`). -/

@[expose] public section

open Real
namespace KeplerHand.Cons.Barlow

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ### Around a bond -/

/-- The four centers `q 0, …, q 3` at distance `2` from both `v` and `w`, in cyclic order around the
bond. Gaps `A, B, A, B` or `A, A, B, B`. Two of them touch exactly when separated by one gap `A`.
Two at an angle `A + B = π` are reflections of each other in the midpoint of `vw`. -/
structure Around (V : Set V3) (v w : V3) (q : Fin 4 → V3) : Prop where
  mem : ∀ k, q k ∈ V
  tv : ∀ k, dist v (q k) = 2
  tw : ∀ k, dist w (q k) = 2
  all : ∀ y ∈ V, dist v y = 2 → dist w y = 2 → ∃ k, q k = y
  inj : Function.Injective q
  gaps : (dist (q 0) (q 1) = 2 ∧ dist (q 1) (q 2) ≠ 2 ∧ dist (q 2) (q 3) = 2 ∧ dist (q 3) (q 0) ≠ 2 ∧
      dist (q 0) (q 2) ≠ 2 ∧ dist (q 1) (q 3) ≠ 2 ∧ q 0 + q 2 = v + w ∧ q 1 + q 3 = v + w) ∨
    (dist (q 0) (q 1) = 2 ∧ dist (q 1) (q 2) = 2 ∧ dist (q 2) (q 3) ≠ 2 ∧ dist (q 3) (q 0) ≠ 2 ∧
      dist (q 0) (q 2) ≠ 2 ∧ dist (q 1) (q 3) ≠ 2 ∧ q 0 + q 2 ≠ v + w ∧ q 1 + q 3 = v + w)

def Bonds (V : Set V3) : Prop := ∀ v ∈ V, ∀ w ∈ V, dist v w = 2 → ∃ q, Around V v w q

theorem half_inner (v x y : V3) (hx : dist v x = 2) (hy : dist v y = 2) :
    ⟪(1 / 2 : ℝ) • (x - v), (1 / 2 : ℝ) • (y - v)⟫ = 1 - dist x y ^ 2 / 8 := by
  have e1 : ⟪x - v, x - v⟫ = 4 := touch_iff.1 (by rw [dist_comm]; exact hx)
  have e2 : ⟪y - v, y - v⟫ = 4 := touch_iff.1 (by rw [dist_comm]; exact hy)
  have e3 : dist x y ^ 2 = ⟪x - v, x - v⟫ - 2 * ⟪x - v, y - v⟫ + ⟪y - v, y - v⟫ := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← sub_sub_sub_cancel_right x y v]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  rw [real_inner_smul_left, real_inner_smul_right, e3, e1, e2]
  ring

theorem touch_of_inner {v x y : V3} (hx : dist v x = 2) (hy : dist v y = 2) :
    dist x y = 2 ↔ ⟪(1 / 2 : ℝ) • (x - v), (1 / 2 : ℝ) • (y - v)⟫ = 1 / 2 := by
  rw [half_inner v x y hx hy]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [dist_nonneg (x := x) (y := y)]

/-- Two unit vectors at angle `2π/3` with contact `1/2` to `p` add to `p`. -/
theorem opp_iff {p x y : V3} (hp : ⟪p, p⟫ = 1) (hx : ⟪x, x⟫ = 1) (hy : ⟪y, y⟫ = 1)
    (px : ⟪p, x⟫ = 1 / 2) (py : ⟪p, y⟫ = 1 / 2) : x + y = p ↔ ⟪x, y⟫ = -1 / 2 := by
  have e : ⟪x + y - p, x + y - p⟫ = 1 + 2 * ⟪x, y⟫ := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_comm p x, real_inner_comm p y, real_inner_comm x y, hp, hx, hy]
    rw [px, py]; ring
  constructor
  · intro h; rw [h, sub_self, inner_zero_left] at e; linarith
  · intro h; rw [h] at e
    exact sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 (by rw [e]; norm_num))

/-- "Around a bond" from Corollary 24.1 (b) and Theorem 24.1. -/
theorem bonds (h1 : Cor1b) (h2 : ShellAround) {V : Set V3} (hV : Separated V)
    (h12 : ∀ v ∈ V, (touching V v).ncard = 12) : Bonds V := by
  intro v hv w hw hvw
  have hc : Nat.card (touching V v) = 12 := h12 v hv
  haveI : Finite (touching V v) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  let e : Fin 12 ≃ touching V v := (Finite.equivFinOfCardEq hc).symm
  let p : Fin 12 → V3 := fun i => (1 / 2 : ℝ) • ((e i : V3) - v)
  have em : ∀ i, (e i : V3) ∈ V := fun i => (e i).2.1
  have ed : ∀ i, dist v (e i) = 2 := fun i => (e i).2.2
  have pp : ∀ i j, ⟪p i, p j⟫ = 1 - dist (e i : V3) (e j) ^ 2 / 8 := fun i j =>
    half_inner v _ _ (ed i) (ed j)
  have p1 : ∀ i, ⟪p i, p i⟫ = 1 := fun i => by rw [pp]; simp
  have sh : IsShell p := by
    constructor
    · intro i
      have := p1 i
      rw [real_inner_self_eq_norm_sq] at this
      nlinarith [norm_nonneg (p i)]
    · intro i j hij
      have ne : (e j : V3) ≠ e i := fun h => hij (e.injective (Subtype.ext h)).symm
      rw [show inner ℝ (p i) (p j) = _ from pp i j]
      by_cases hd : dist (e i : V3) (e j) = 2
      · left; rw [hd]; norm_num
      · right
        have := h1 V hV _ (em i) (h12 _ (em i)) _ (em j) ne hd
        nlinarith
  obtain ⟨i, hi⟩ := e.surjective ⟨w, hw, hvw⟩
  have hi' : (e i : V3) = w := by rw [hi]
  obtain ⟨q, qi, qa, qg⟩ := h2 p sh i
  have ct : ∀ k l, dist (e k : V3) (e l) = 2 ↔ ⟪p k, p l⟫ = 1 / 2 := fun k l =>
    touch_of_inner (ed k) (ed l)
  have q2 : ∀ k, ⟪p i, p (q k)⟫ = 1 / 2 := fun k => (qa _).2 ⟨k, rfl⟩
  have op : ∀ k l, (e (q k) : V3) + e (q l) = v + w ↔ ⟪p (q k), p (q l)⟫ = -1 / 2 := by
    intro k l
    rw [← opp_iff (p1 i) (p1 _) (p1 _) (q2 k) (q2 l)]
    constructor
    · intro h
      have : (e (q k) : V3) = v + w - e (q l) := eq_sub_of_add_eq h
      simp only [p, hi', this]; module
    · intro h
      have h' : (2 : ℝ) • (p (q k) + p (q l)) = (2 : ℝ) • p i := by rw [h]
      have e1 : (2 : ℝ) • (p (q k) + p (q l)) = (e (q k) : V3) + e (q l) - (2 : ℝ) • v := by
        simp only [p]; module
      have e2 : (2 : ℝ) • p i = w - v := by simp only [p, hi']; module
      rw [e1, e2] at h'
      rw [eq_add_of_sub_eq h']; module
  refine ⟨fun k => e (q k), fun k => em _, fun k => ed _, fun k => ?_, ?_, ?_, ?_⟩
  · rw [← hi']; exact (ct _ _).2 (q2 k)
  · intro y hy h3 h4
    obtain ⟨j, hj⟩ := e.surjective ⟨y, hy, h3⟩
    have hj' : (e j : V3) = y := by rw [hj]
    rw [← hi', ← hj', ct] at h4
    obtain ⟨k, hk⟩ := (qa j).1 h4
    exact ⟨k, by simp only [hk, hj']⟩
  · intro k l h; exact qi (e.injective (Subtype.ext h))
  · simp only [ne_eq, ct, op]
    rcases qg with ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩
    · left; refine ⟨a, ?_, c, ?_, ?_, ?_, f, g⟩ <;> simp only [b, d, f, g] <;> norm_num
    · right; refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, g⟩ <;> simp only [c, d, f, g] <;> norm_num

/-! ### A layer -/

/-- three mutually touching balls -/
structure Tri (V : Set V3) (x y z : V3) : Prop where
  mx : x ∈ V
  my : y ∈ V
  mz : z ∈ V
  xy : dist x y = 2
  yz : dist y z = 2
  xz : dist x z = 2

/-- `u` is a cap of the triangle `x y z` -/
def Cap (V : Set V3) (x y z u : V3) : Prop := u ∈ V ∧ dist x u = 2 ∧ dist y u = 2 ∧ dist z u = 2
def TwoCaps (V : Set V3) (x y z : V3) : Prop := ∃ u u', Cap V x y z u ∧ Cap V x y z u' ∧ u ≠ u'
def NoCap (V : Set V3) (x y z : V3) : Prop := ∀ u, ¬ Cap V x y z u

theorem Tri.swap {V : Set V3} {x y z : V3} (h : Tri V x y z) : Tri V y x z :=
  ⟨h.my, h.mx, h.mz, by rw [dist_comm]; exact h.xy, h.xz, h.yz⟩
theorem Tri.rot {V : Set V3} {x y z : V3} (h : Tri V x y z) : Tri V y z x :=
  ⟨h.my, h.mz, h.mx, h.yz, by rw [dist_comm]; exact h.xz, by rw [dist_comm]; exact h.xy⟩
theorem Cap.swap {V : Set V3} {x y z u : V3} (h : Cap V x y z u) : Cap V y x z u :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
theorem Cap.rot {V : Set V3} {x y z u : V3} (h : Cap V x y z u) : Cap V y z x u :=
  ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩

theorem Tri.refl {V : Set V3} {x y z : V3} (h : Tri V x y z) (m : x + y - z ∈ V) :
    Tri V x y (x + y - z) := by
  refine ⟨h.mx, h.my, m, h.xy, ?_, ?_⟩
  · rw [dist_eq_norm, show y - (x + y - z) = z - x by abel, ← dist_eq_norm, dist_comm]; exact h.xz
  · rw [dist_eq_norm, show x - (x + y - z) = z - y by abel, ← dist_eq_norm, dist_comm]; exact h.yz

/-- "In a triangle with two caps the third corner lies, for each edge, between two gaps `A`. The
opposite position on the circle is occupied by a center between two gaps `B`. ... In a triangle
without caps ... in the same way the reflected triangle is present and has two caps." -/
theorem reflect_caps {V : Set V3} (hB : Bonds V) {x y z : V3} (h : Tri V x y z) :
    (TwoCaps V x y z → x + y - z ∈ V ∧ NoCap V x y (x + y - z)) ∧
    (NoCap V x y z → x + y - z ∈ V ∧ TwoCaps V x y (x + y - z)) := by
  obtain ⟨q, A⟩ := hB x h.mx y h.my h.xy
  obtain ⟨k, rfl⟩ := A.all z h.mz h.xz h.yz
  have cap : ∀ i j, dist (q i) (q j) = 2 → Cap V x y (q i) (q j) := fun i j h =>
    ⟨A.mem j, A.tv j, A.tw j, h⟩
  have cap' : ∀ i j, dist (q j) (q i) = 2 → Cap V x y (q i) (q j) := fun i j h =>
    cap i j (by rw [dist_comm]; exact h)
  have ex : ∀ i u, Cap V x y (q i) u → ∃ j, q j = u ∧ dist (q i) (q j) = 2 := fun i u hu => by
    obtain ⟨j, rfl⟩ := A.all u hu.1 hu.2.1 hu.2.2.1
    exact ⟨j, rfl, hu.2.2.2⟩
  -- a corner with a single neighbor on the circle has exactly one cap
  have one : ∀ i j, dist (q i) (q j) = 2 → (∀ l, dist (q i) (q l) = 2 → l = j) →
      ¬ TwoCaps V x y (q i) ∧ ¬ NoCap V x y (q i) := by
    intro i j hj hl
    refine ⟨?_, fun hn => hn _ (cap i j hj)⟩
    rintro ⟨u, u', hu, hu', ne⟩
    obtain ⟨a, rfl, ha⟩ := ex i u hu
    obtain ⟨b, rfl, hb⟩ := ex i u' hu'
    exact ne (by rw [hl a ha, hl b hb])
  have sy : ∀ i j, dist (q i) (q j) = dist (q j) (q i) := fun i j => dist_comm _ _
  have self : ∀ i, dist (q i) (q i) ≠ 2 := fun i => by rw [dist_self]; norm_num
  rcases A.gaps with ⟨a, b, c, d, f, g, o1, o2⟩ | ⟨a, b, c, d, f, g, o1, o2⟩
  · -- gaps `A, B, A, B`: every corner has one cap
    have : ¬ TwoCaps V x y (q k) ∧ ¬ NoCap V x y (q k) := by
      fin_cases k
      · refine one 0 1 a fun l hl => ?_
        fin_cases l
        exacts [absurd hl (self _), rfl, absurd hl f, absurd (sy _ _ ▸ hl) d]
      · refine one 1 0 (sy _ _ ▸ a) fun l hl => ?_
        fin_cases l
        exacts [rfl, absurd hl (self _), absurd hl b, absurd hl g]
      · refine one 2 3 c fun l hl => ?_
        fin_cases l
        exacts [absurd (sy _ _ ▸ hl) f, absurd (sy _ _ ▸ hl) b, absurd hl (self _), rfl]
      · refine one 3 2 (sy _ _ ▸ c) fun l hl => ?_
        fin_cases l
        exacts [absurd hl d, absurd (sy _ _ ▸ hl) g, rfl, absurd hl (self _)]
    exact ⟨fun h => absurd h this.1, fun h => absurd h this.2⟩
  · have no3 : NoCap V x y (q 3) := by
      intro u hu
      obtain ⟨l, rfl, hl⟩ := ex 3 u hu
      fin_cases l
      exacts [d hl, g (sy _ _ ▸ hl), c (sy _ _ ▸ hl), self _ hl]
    have two1 : TwoCaps V x y (q 1) := ⟨q 0, q 2, cap' 1 0 a, cap 1 2 b, fun h => by
      have := A.inj h; revert this; decide⟩
    have r1 : x + y - q 1 = q 3 := by rw [← o2]; abel
    have r3 : x + y - q 3 = q 1 := by rw [← o2]; abel
    fin_cases k
    · have := one 0 1 a fun l hl => by
        fin_cases l
        exacts [absurd hl (self _), rfl, absurd hl f, absurd (sy _ _ ▸ hl) d]
      exact ⟨fun h => absurd h this.1, fun h => absurd h this.2⟩
    · change (TwoCaps V x y (q 1) → x + y - q 1 ∈ V ∧ NoCap V x y (x + y - q 1)) ∧
        (NoCap V x y (q 1) → x + y - q 1 ∈ V ∧ TwoCaps V x y (x + y - q 1))
      rw [r1]
      exact ⟨fun _ => ⟨A.mem 3, no3⟩, fun h => absurd (cap' 1 0 a) (h _)⟩
    · have := one 2 1 (sy _ _ ▸ b) fun l hl => by
        fin_cases l
        exacts [absurd (sy _ _ ▸ hl) f, rfl, absurd hl (self _), absurd hl c]
      exact ⟨fun h => absurd h this.1, fun h => absurd h this.2⟩
    · change (TwoCaps V x y (q 3) → x + y - q 3 ∈ V ∧ NoCap V x y (x + y - q 3)) ∧
        (NoCap V x y (q 3) → x + y - q 3 ∈ V ∧ TwoCaps V x y (x + y - q 3))
      rw [r3]
      refine ⟨fun h => ?_, fun _ => ⟨A.mem 1, two1⟩⟩
      obtain ⟨u, _, hu, _⟩ := h
      exact absurd hu (no3 u)

/-- "If all bonds have alternating gaps ... the reflection of the third corner in each edge is again
a center." -/
theorem reflect_alt {V : Set V3} (hB : Bonds V) (hn : ∀ x y z, Tri V x y z → ¬ TwoCaps V x y z)
    {x y z : V3} (h : Tri V x y z) : x + y - z ∈ V := by
  obtain ⟨q, A⟩ := hB x h.mx y h.my h.xy
  obtain ⟨k, rfl⟩ := A.all z h.mz h.xz h.yz
  rcases A.gaps with ⟨a, b, c, d, f, g, o1, o2⟩ | ⟨a, b, c, d, f, g, o1, o2⟩
  · rw [← o1]
    fin_cases k
    · convert A.mem 2 using 1; simp
    · rw [o1, ← o2]; convert A.mem 3 using 1; simp
    · convert A.mem 0 using 1; simp
    · rw [o1, ← o2]; convert A.mem 1 using 1; simp
  · refine absurd ⟨q 0, q 2, ⟨A.mem 0, A.tv 0, A.tw 0, by rw [dist_comm]; exact a⟩,
      ⟨A.mem 2, A.tv 2, A.tw 2, b⟩, fun h => ?_⟩ (hn x y (q 1) ⟨h.mx, h.my, A.mem 1, h.xy, A.tw 1, A.tv 1⟩)
    have := A.inj h; revert this; decide

/-- "Repeated reflection gives the whole triangular lattice in the plane." -/
theorem lattice_of_reflect {T : V3 → V3 → V3 → Prop} (sw : ∀ x y z, T x y z → T y x z)
    (ro : ∀ x y z, T x y z → T y z x) (re : ∀ x y z, T x y z → T x y (x + y - z)) {o a b : V3}
    (h : T o (o + a) (o + b)) (i j : ℤ) :
    T (o + (i : ℝ) • a + (j : ℝ) • b) (o + (i : ℝ) • a + (j : ℝ) • b + a)
      (o + (i : ℝ) • a + (j : ℝ) • b + b) := by
  have D : ∀ p, T p (p + a) (p + b) → T (p + a) (p + b) (p + a + b) := fun p h => by
    have := re _ _ _ (ro _ _ _ h)
    rwa [show p + a + (p + b) - p = p + a + b by abel] at this
  have ua : ∀ p, T p (p + a) (p + b) → T (p + a) (p + a + a) (p + a + b) := fun p h => by
    have := re _ _ _ (sw _ _ _ (ro _ _ _ (ro _ _ _ (D p h))))
    rw [show p + a + (p + a + b) - (p + b) = p + a + a by abel] at this
    exact sw _ _ _ (ro _ _ _ (ro _ _ _ this))
  have ub : ∀ p, T p (p + a) (p + b) → T (p + b) (p + b + a) (p + b + b) := fun p h => by
    have := re _ _ _ (ro _ _ _ (D p h))
    rwa [show p + b + (p + a + b) - (p + a) = p + b + b by abel,
      show p + a + b = p + b + a by abel] at this
  have da : ∀ p, T p (p + a) (p + b) → T (p - a) (p - a + a) (p - a + b) := fun p h => by
    have h1 := re _ _ _ (sw _ _ _ (ro _ _ _ (ro _ _ _ h)))
    have h2 := re _ _ _ (sw _ _ _ (ro _ _ _ (ro _ _ _ h1)))
    rw [show p + (p + b) - (p + a) = p - a + b by abel,
      show p + (p - a + b) - (p + b) = p - a by abel] at h2
    rw [sub_add_cancel]
    exact ro _ _ _ (ro _ _ _ h2)
  have db : ∀ p, T p (p + a) (p + b) → T (p - b) (p - b + a) (p - b + b) := fun p h => by
    have h1 := re _ _ _ h
    have h2 := re _ _ _ (sw _ _ _ (ro _ _ _ (ro _ _ _ h1)))
    rw [show p + (p + a) - (p + b) = p - b + a by abel,
      show p + (p - b + a) - (p + a) = p - b by abel] at h2
    rw [sub_add_cancel]
    exact sw _ _ _ (ro _ _ _ h2)
  have hi : ∀ i : ℤ, T (o + (i : ℝ) • a) (o + (i : ℝ) • a + a) (o + (i : ℝ) • a + b) := by
    intro i
    induction i using Int.induction_on with
    | zero => simpa using h
    | succ i ih =>
      have := ua _ ih
      rwa [show o + ((i : ℤ) : ℝ) • a + a = o + (((i : ℤ) + 1 : ℤ) : ℝ) • a by
        push_cast; module] at this
    | pred i ih =>
      have := da _ ih
      rwa [show o + ((-(i : ℤ) : ℤ) : ℝ) • a - a = o + ((-(i : ℤ) - 1 : ℤ) : ℝ) • a by
        push_cast; module] at this
  induction j using Int.induction_on with
  | zero => simpa using hi i
  | succ j ih =>
    have := ub _ ih
    rwa [show o + (i : ℝ) • a + ((j : ℤ) : ℝ) • b + b = o + (i : ℝ) • a + (((j : ℤ) + 1 : ℤ) : ℝ) • b by
      push_cast; module] at this
  | pred j ih =>
    have := db _ ih
    rwa [show o + (i : ℝ) • a + ((-(j : ℤ) : ℤ) : ℝ) • b - b =
        o + (i : ℝ) • a + ((-(j : ℤ) - 1 : ℤ) : ℝ) • b by push_cast; module] at this

/-- "A layer": a complete triangular lattice of centers. -/
theorem exists_layer {V : Set V3} (hB : Bonds V) (hne : V.Nonempty)
    (hc : ∀ v ∈ V, ∃ w ∈ V, dist v w = 2) :
    ∃ o a b, ⟪a, a⟫ = 4 ∧ ⟪b, b⟫ = 4 ∧ ⟪a, b⟫ = 2 ∧ ∀ i j : ℤ, o + (i : ℝ) • a + (j : ℝ) • b ∈ V := by
  have fin : ∀ x y z, Tri V x y z → ⟪y - x, y - x⟫ = 4 ∧ ⟪z - x, z - x⟫ = 4 ∧ ⟪y - x, z - x⟫ = 2 := by
    intro x y z h
    have h1 := touch_iff.1 (by rw [dist_comm]; exact h.xy : dist y x = 2)
    have h2 := touch_iff.1 (by rw [dist_comm]; exact h.xz : dist z x = 2)
    have h3 := touch_iff.1 h.yz
    have e : ⟪y - z, y - z⟫ = ⟪y - x, y - x⟫ - 2 * ⟪y - x, z - x⟫ + ⟪z - x, z - x⟫ := by
      rw [← sub_sub_sub_cancel_right y z x]
      generalize y - x = u
      generalize z - x = w
      simp only [inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    rw [e, h1, h2] at h3
    exact ⟨h1, h2, by linarith⟩
  by_cases H : ∃ x y z, Tri V x y z ∧ TwoCaps V x y z
  · obtain ⟨x, y, z, h, h2⟩ := H
    obtain ⟨f1, f2, f3⟩ := fin x y z h
    refine ⟨x, y - x, z - x, f1, f2, f3, fun i j => ?_⟩
    refine (lattice_of_reflect (T := fun x y z => Tri V x y z ∧ (TwoCaps V x y z ∨ NoCap V x y z))
      ?_ ?_ ?_ ?_ i j).1.mx
    · rintro x y z ⟨h, ⟨u, u', hu, hu', ne⟩ | hn⟩
      · exact ⟨h.swap, .inl ⟨u, u', hu.swap, hu'.swap, ne⟩⟩
      · exact ⟨h.swap, .inr fun u hu => hn u hu.swap⟩
    · rintro x y z ⟨h, ⟨u, u', hu, hu', ne⟩ | hn⟩
      · exact ⟨h.rot, .inl ⟨u, u', hu.rot, hu'.rot, ne⟩⟩
      · exact ⟨h.rot, .inr fun u hu => hn u hu.rot.rot⟩
    · rintro x y z ⟨h, h2 | hn⟩
      · have := (reflect_caps hB h).1 h2
        exact ⟨h.refl this.1, .inr this.2⟩
      · have := (reflect_caps hB h).2 hn
        exact ⟨h.refl this.1, .inl this.2⟩
    · rw [add_sub_cancel, add_sub_cancel]; exact ⟨h, .inl h2⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, hxy⟩ := hc x hx
    obtain ⟨q, A⟩ := hB x hx y hy hxy
    have h : Tri V x y (q 0) := ⟨hx, hy, A.mem 0, hxy, A.tw 0, A.tv 0⟩
    obtain ⟨f1, f2, f3⟩ := fin _ _ _ h
    refine ⟨x, y - x, q 0 - x, f1, f2, f3, fun i j => ?_⟩
    refine (lattice_of_reflect (T := Tri V) (fun _ _ _ h => h.swap) (fun _ _ _ h => h.rot)
      (fun x y z h => h.refl (reflect_alt hB (fun x y z h h2 => H ⟨x, y, z, h, h2⟩) h)) ?_ i j).mx
    rw [add_sub_cancel, add_sub_cancel]; exact h

/-! ### The stack -/

/-- "exactly one of the two triangles on the edge has a cap on that side." The edge is `p, p + a`,
the third corners are `p + b` and `p + a - b`. -/
theorem one_cap {V : Set V3} (hV : Separated V) (hB : Bonds V) {a b n p : V3} (F : Frame a b n)
    (h0 : p ∈ V) (h1 : p + a ∈ V) (h2 : p + b ∈ V) (h3 : p + a - b ∈ V) :
    p + (1 / 3 : ℝ) • (a + b) + hh • n ∈ V ↔ ¬ p + a - (1 / 3 : ℝ) • (a + b) + hh • n ∈ V := by
  have F' : Frame a (a - b) n := by
    refine ⟨F.aa, ?_, ?_, F.nn, F.an, ?_⟩
    · simp only [inner_sub_left, inner_sub_right, F.aa, F.bb, F.ab, real_inner_comm a b]; norm_num
    · simp only [inner_sub_right, F.aa, F.ab]; norm_num
    · simp only [inner_sub_left, F.an, F.bn]; norm_num
  constructor
  · intro c d
    have ne : p + (1 / 3 : ℝ) • (a + b) + hh • n ≠ p + a - (1 / 3 : ℝ) • (a + b) + hh • n := by
      intro e
      have e' := sub_eq_zero.2 e
      rw [show p + (1 / 3 : ℝ) • (a + b) + hh • n - (p + a - (1 / 3 : ℝ) • (a + b) + hh • n) =
        (-1 / 3 : ℝ) • a + (2 / 3 : ℝ) • b + (0 : ℝ) • n by module] at e'
      have := F.sq (-1 / 3) (2 / 3) 0
      rw [e', inner_zero_left] at this
      norm_num at this
    have h := hV c d ne
    have hs : dist (p + (1 / 3 : ℝ) • (a + b) + hh • n) (p + a - (1 / 3 : ℝ) • (a + b) + hh • n) ^ 2
        = 4 / 3 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq,
        show p + (1 / 3 : ℝ) • (a + b) + hh • n - (p + a - (1 / 3 : ℝ) • (a + b) + hh • n) =
        (-1 / 3 : ℝ) • a + (2 / 3 : ℝ) • b + (0 : ℝ) • n by module, F.sq]
      norm_num
    nlinarith
  · intro d
    have t1 : dist p (p + a) = 2 := by
      rw [touch_iff, sub_add_cancel_left, inner_neg_neg, F.aa]
    have t2 : dist p (p + b) = 2 := by
      rw [touch_iff, sub_add_cancel_left, inner_neg_neg, F.bb]
    have t3 : dist (p + a) (p + b) = 2 := by
      rw [touch_iff, show p + a - (p + b) = a - b by abel]; exact F'.bb
    obtain ⟨q, A⟩ := hB p h0 (p + a) h1 t1
    obtain ⟨k, hk⟩ := A.all _ h2 t2 t3
    -- caps of the triangle on `p + b`, caps of the triangle on `p + a - b`
    have c1 : ∀ l, dist (p + b) (q l) = 2 →
        q l = p + (1 / 3 : ℝ) • (a + b) + hh • n ∨ q l = p + (1 / 3 : ℝ) • (a + b) - hh • n :=
      fun l hl => cap_pos F (by rw [dist_comm]; exact A.tv l) (by rw [dist_comm]; exact A.tw l)
        (by rw [dist_comm]; exact hl)
    have c2 : ∀ l, dist (p + a - b) (q l) = 2 → q l = p + a - (1 / 3 : ℝ) • (a + b) + hh • n ∨
        q l = p + a - (1 / 3 : ℝ) • (a + b) - hh • n := fun l hl => by
      have := cap_pos F' (by rw [dist_comm]; exact A.tv l) (by rw [dist_comm]; exact A.tw l)
        (by rw [dist_comm, ← add_sub_assoc]; exact hl)
      rwa [show p + (1 / 3 : ℝ) • (a + (a - b)) = p + a - (1 / 3 : ℝ) • (a + b) by module] at this
    -- alternating gaps: opposite caps are on opposite sides
    have alt : ∀ l m, dist (p + b) (q l) = 2 → q l + q m = p + (p + a) →
        p + (1 / 3 : ℝ) • (a + b) + hh • n ∈ V := fun l m hl hm => by
      rcases c1 l hl with e | e
      · rw [← e]; exact A.mem l
      · refine absurd (A.mem m) ?_
        rw [show q m = p + (p + a) - q l by rw [← hm]; abel, e,
          show p + (p + a) - (p + (1 / 3 : ℝ) • (a + b) - hh • n) =
            p + a - (1 / 3 : ℝ) • (a + b) + hh • n by module]
        exact d
    -- two caps are on both sides
    have two : ∀ l m, q l ≠ q m → dist (p + b) (q l) = 2 → dist (p + b) (q m) = 2 →
        p + (1 / 3 : ℝ) • (a + b) + hh • n ∈ V := fun l m ne hl hm => by
      rcases c1 l hl with e | e
      · rw [← e]; exact A.mem l
      · rcases c1 m hm with e' | e'
        · rw [← e']; exact A.mem m
        · exact absurd (e.trans e'.symm) ne
    have two' : ∀ l m, q l ≠ q m → dist (p + a - b) (q l) = 2 → dist (p + a - b) (q m) = 2 →
        p + (1 / 3 : ℝ) • (a + b) + hh • n ∈ V := fun l m ne hl hm => by
      rcases c2 l hl with e | e
      · exact absurd (e ▸ A.mem l) d
      · rcases c2 m hm with e' | e'
        · exact absurd (e' ▸ A.mem m) d
        · exact absurd (e.trans e'.symm) ne
    have sy : ∀ i j, dist (q i) (q j) = 2 → dist (q j) (q i) = 2 := fun i j h => by
      rw [dist_comm]; exact h
    have n02 : q 0 ≠ q 2 := fun h => by have := A.inj h; revert this; decide
    -- the reflected corner is one of the four
    have t4 : dist p (p + a - b) = 2 := by
      rw [touch_iff, show p - (p + a - b) = -(a - b) by abel, inner_neg_neg]; exact F'.bb
    have t5 : dist (p + a) (p + a - b) = 2 := by
      rw [touch_iff, sub_sub_cancel]; exact F.bb
    obtain ⟨m, hm⟩ := A.all _ h3 t4 t5
    have hkm : q k + q m = p + (p + a) := by rw [hk, hm]; abel
    rw [← hk] at alt two
    rw [← hm] at two'
    rcases A.gaps with ⟨g1, g2, g3, g4, g5, g6, o1, o2⟩ | ⟨g1, g2, g3, g4, g5, g6, o1, o2⟩
    · fin_cases k
      exacts [alt 1 3 g1 o2, alt 0 2 (sy _ _ g1) o1, alt 3 1 g3 (by rw [add_comm]; exact o2),
        alt 2 0 (sy _ _ g3) (by rw [add_comm]; exact o1)]
    · -- the pair `k, m` is `1, 3` or `3, 1`
      have k13 : (k = 1 ∨ k = 3) := by
        by_contra hk'
        have hk' : k = 0 ∨ k = 2 := (by decide : ∀ k : Fin 4, ¬(k = 1 ∨ k = 3) → k = 0 ∨ k = 2) k hk'
        have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := (by decide : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) m
        have q13 : ∀ i j, q i = q j → i = j := fun i j h => A.inj h
        have m1 : m ≠ 1 := fun hm1 => by
          rw [hm1, ← o2, add_comm (q 1)] at hkm
          have := q13 _ _ (add_right_cancel hkm)
          rcases hk' with h | h <;> rw [h] at this <;> revert this <;> decide
        have m3 : m ≠ 3 := fun hm1 => by
          rw [hm1, ← o2] at hkm
          have := q13 _ _ (add_right_cancel hkm)
          rcases hk' with h | h <;> rw [h] at this <;> revert this <;> decide
        have hmk : m = k := by
          rcases hk' with h | h <;> rcases hm' with h' | h' | h' | h'
          · rw [h, h']
          · exact absurd h' m1
          · exact absurd (by rw [h, h'] at hkm; exact hkm) o1
          · exact absurd h' m3
          · exact absurd (by rw [h, h', add_comm] at hkm; exact hkm) o1
          · exact absurd h' m1
          · rw [h, h']
          · exact absurd h' m3
        -- `q k = q m` would put the third corner on the edge
        rw [hmk, hk] at hm
        have : dist (p + b) (p + a - b) ^ 2 = 12 := by
          rw [dist_eq_norm, ← real_inner_self_eq_norm_sq,
            show p + b - (p + a - b) = (-1 : ℝ) • a + (2 : ℝ) • b + (0 : ℝ) • n by module, F.sq]
          norm_num
        rw [hm, dist_self] at this
        norm_num at this
      rcases k13 with rfl | rfl
      · exact two 0 2 n02 (sy _ _ g1) g2
      · have : q m = q 1 := by
          rw [← o2, add_comm] at hkm; exact add_right_cancel hkm
        rw [this] at two'
        exact two' 0 2 n02 (sy _ _ g1) g2

/-- a complete layer through `p` -/
def Full (V : Set V3) (a b p : V3) : Prop := ∀ i j : ℤ, p + (i : ℝ) • a + (j : ℝ) • b ∈ V

/-- "The triangles with a cap on a given side are therefore those of one orientation, and their caps
form the next layer." -/
theorem next_layer {V : Set V3} (hV : Separated V) (hB : Bonds V) {a b n p : V3} (F : Frame a b n)
    (L : Full V a b p) : Full V a b (p + (1 / 3 : ℝ) • (a + b) + hh • n) ∨
      Full V a b (p - (1 / 3 : ℝ) • (a + b) + hh • n) := by
  let c : ℤ → ℤ → Prop := fun i j =>
    p + (i : ℝ) • a + (j : ℝ) • b + (1 / 3 : ℝ) • (a + b) + hh • n ∈ V
  let d : ℤ → ℤ → Prop := fun i j =>
    p + (i : ℝ) • a + (j : ℝ) • b - (1 / 3 : ℝ) • (a + b) + hh • n ∈ V
  have ba : ⟪b, a⟫ = 2 := by rw [real_inner_comm, F.ab]
  have Fs : Frame b a n := ⟨F.bb, F.aa, ba, F.nn, F.bn, F.an⟩
  have Ft : Frame (b - a) (-a) n := by
    refine ⟨?_, by rw [inner_neg_neg, F.aa], ?_, F.nn, ?_, by rw [inner_neg_left, F.an, neg_zero]⟩ <;>
      simp only [inner_sub_left, inner_sub_right, inner_neg_right, F.aa, F.bb, F.ab, ba, F.an,
        F.bn] <;> norm_num
  have m : ∀ (i j : ℤ) (x : V3), x = p + (i : ℝ) • a + (j : ℝ) • b → x ∈ V := by
    rintro i j x rfl; exact L i j
  -- the three edges of the triangle `(i,j), (i+1,j), (i,j+1)`
  have E1 : ∀ i j, c i j ↔ ¬ d (i + 1) j := fun i j => by
    have := one_cap hV hB F (L i j) (m (i + 1) j _ (by push_cast; module))
      (m i (j + 1) _ (by push_cast; module)) (m (i + 1) (j - 1) _ (by push_cast; module))
    simp only [c, d]
    rw [this]; push_cast
    rw [show p + (i : ℝ) • a + (j : ℝ) • b + a = p + ((i : ℝ) + 1) • a + (j : ℝ) • b by module]
  have E2 : ∀ i j, c i j ↔ ¬ d i (j + 1) := fun i j => by
    have := one_cap hV hB Fs (L i j) (m i (j + 1) _ (by push_cast; module))
      (m (i + 1) j _ (by push_cast; module)) (m (i - 1) (j + 1) _ (by push_cast; module))
    simp only [c, d]
    rw [add_comm a b, this]; push_cast
    rw [show p + (i : ℝ) • a + (j : ℝ) • b + b = p + (i : ℝ) • a + ((j : ℝ) + 1) • b by module]
  have E3 : ∀ i j, c i j ↔ ¬ d (i + 1) (j + 1) := fun i j => by
    have := one_cap hV hB Ft (L (i + 1) j) (m i (j + 1) _ (by push_cast; module))
      (m i j _ (by push_cast; module)) (m (i + 1) (j + 1) _ (by push_cast; module))
    simp only [c, d]
    push_cast at this ⊢
    rw [show p + ((i : ℝ) + 1) • a + (j : ℝ) • b + (1 / 3 : ℝ) • (b - a + -a) + hh • n =
        p + (i : ℝ) • a + (j : ℝ) • b + (1 / 3 : ℝ) • (a + b) + hh • n by module,
      show p + ((i : ℝ) + 1) • a + (j : ℝ) • b + (b - a) - (1 / 3 : ℝ) • (b - a + -a) + hh • n =
        p + ((i : ℝ) + 1) • a + ((j : ℝ) + 1) • b - (1 / 3 : ℝ) • (a + b) + hh • n by module] at this
    exact this
  have S1 : ∀ i j, c i j ↔ c (i + 1) j := fun i j => (E3 i j).trans (E2 (i + 1) j).symm
  have S2 : ∀ i j, c i j ↔ c i (j + 1) := fun i j => (E3 i j).trans (E1 i (j + 1)).symm
  have T1 : ∀ i j, c i j ↔ c 0 j := fun i j => by
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [← S1]; exact ih
    | pred i ih => rw [S1, sub_add_cancel]; exact ih
  have T2 : ∀ j, c 0 j ↔ c 0 0 := fun j => by
    induction j using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [← S2]; exact ih
    | pred i ih => rw [S2, sub_add_cancel]; exact ih
  by_cases h : c 0 0
  · left
    intro i j
    have : c i j := (T1 i j).2 ((T2 j).2 h)
    simp only [c] at this
    convert this using 1; module
  · right
    intro i j
    have : d i j := by
      by_contra hd
      have := (E1 (i - 1) j).2 (by rwa [sub_add_cancel])
      exact h ((T2 j).1 ((T1 _ j).1 this))
    simp only [d] at this
    convert this using 1; module

/-- a two-sided sequence built from steps up and down -/
theorem exists_seq {P : ℤ → ℤ → Prop} (h0 : P 0 0)
    (up : ∀ k m, P k m → ∃ m', (m' = m + 1 ∨ m' = m - 1) ∧ P (k + 1) m')
    (dn : ∀ k m, P k m → ∃ m', (m' = m + 1 ∨ m' = m - 1) ∧ P (k - 1) m') :
    ∃ s : ℤ → ℤ, (∀ k, P k (s k)) ∧ ∀ k, s (k + 1) = s k + 1 ∨ s (k + 1) = s k - 1 := by
  choose! f hf1 hf2 using up
  choose! g hg1 hg2 using dn
  let u : ℕ → ℤ := fun k => Nat.rec 0 (fun k m => f k m) k
  let w : ℕ → ℤ := fun k => Nat.rec 0 (fun k m => g (-(k : ℤ)) m) k
  have hu : ∀ k : ℕ, P k (u k) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => have := hf2 _ _ ih; push_cast; exact this
  have hw : ∀ k : ℕ, P (-(k : ℤ)) (w k) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => have := hg2 _ _ ih; push_cast; rw [neg_add']; exact this
  refine ⟨fun k => match k with | .ofNat k => u k | .negSucc k => w (k + 1), ?_, ?_⟩
  · rintro (k | k)
    · exact hu k
    · have := hw (k + 1); rwa [Int.negSucc_eq, ← Nat.cast_succ]
  · rintro (k | k)
    · exact hf1 _ _ (hu k)
    · have := hg1 _ _ (hw k)
      rcases k with _ | k
      · change u 0 = w 1 + 1 ∨ u 0 = w 1 - 1
        change w 1 = u 0 + 1 ∨ w 1 = u 0 - 1 at this
        omega
      · rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega]
        change w (k + 1) = w (k + 2) + 1 ∨ w (k + 1) = w (k + 2) - 1
        change w (k + 2) = w (k + 1) + 1 ∨ w (k + 2) = w (k + 1) - 1 at this
        omega

/-- "Every point is within `√(2/3 + 4/3) = √2` of a center" of the stack. -/
theorem stack_near {a b n : V3} (F : Frame a b n) (o : V3) (s : ℤ → ℤ) (x : V3) :
    ∃ i j k : ℤ, dist x (o + (i : ℝ) • a + (j : ℝ) • b + ((s k : ℝ) / 3) • (a + b) +
      ((k : ℝ) * √(8 / 3)) • n) ≤ √2 := by
  obtain ⟨p, q, t, e⟩ := F.coords (x - o)
  let k : ℤ := round (t / hh)
  -- the nearest layer plane is at distance at most `½√(8/3)`
  have hk : (t - k * hh) ^ 2 ≤ 2 / 3 := by
    have h1 := abs_sub_round (t / hh)
    have h2 : t - k * hh = (t / hh - k) * hh := by field_simp [hh_pos.ne']
    have h3 : (t / hh - k) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs (t / hh - k)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [h2, mul_pow, hh_sq]; linarith
  -- a center within the layer is at distance at most `2/√3`
  obtain ⟨i, j, hij⟩ := lattice_near (p - s k / 3) (q - s k / 3)
  refine ⟨i, j, k, ?_⟩
  apply le_sqrt_of_sq_le
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq,
    show x = o + (p • a + q • b + t • n) by rw [← e]; abel,
    show o + (p • a + q • b + t • n) - (o + (i : ℝ) • a + (j : ℝ) • b + ((s k : ℝ) / 3) • (a + b) +
      ((k : ℝ) * √(8 / 3)) • n) = (p - s k / 3 - i) • a + (q - s k / 3 - j) • b +
        (t - k * √(8 / 3)) • n by module, F.sq]
  change (t - k * √(8 / 3)) ^ 2 ≤ 2 / 3 at hk
  linarith

/-- **Theorem 24.2.** -/
theorem barlow_of_bonds {V : Set V3} (hV : Separated V) (hB : Bonds V) (hne : V.Nonempty)
    (hc : ∀ v ∈ V, ∃ w ∈ V, dist v w = 2) : IsBarlow V := by
  obtain ⟨o, a, b, aa, bb, ab, L⟩ := exists_layer hB hne hc
  obtain ⟨n, F⟩ := exists_frame aa bb ab
  have no : ∀ {x : V3} {r : ℝ}, 0 ≤ r → ⟪x, x⟫ = r ^ 2 → ‖x‖ = r := fun {x r} hr h => by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 h
  obtain ⟨s, hs, hs1⟩ := exists_seq
    (P := fun k m => Full V a b (o + ((m : ℝ) / 3) • (a + b) + ((k : ℝ) * hh) • n))
    (by intro i j; simpa using L i j)
    (fun k m h => by
      rcases next_layer hV hB F h with h | h
      · refine ⟨m + 1, .inl rfl, ?_⟩
        convert h using 1; push_cast; module
      · refine ⟨m - 1, .inr rfl, ?_⟩
        convert h using 1; push_cast; module)
    (fun k m h => by
      rcases next_layer hV hB F.neg h with h | h
      · refine ⟨m + 1, .inl rfl, ?_⟩
        convert h using 1; push_cast; module
      · refine ⟨m - 1, .inr rfl, ?_⟩
        convert h using 1; push_cast; module)
  have sub : ∀ i j k : ℤ, o + (i : ℝ) • a + (j : ℝ) • b + ((s k : ℝ) / 3) • (a + b) +
      ((k : ℝ) * √(8 / 3)) • n ∈ V := fun i j k => by
    convert hs k i j using 1; simp only [hh]; module
  refine ⟨o, a, b, n, s, no (by norm_num) (by rw [aa]; norm_num),
    no (by norm_num) (by rw [bb]; norm_num), ab, no (by norm_num) (by rw [F.nn]; norm_num), F.an,
    F.bn, hs1, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
  · -- "there is no room for further centers"
    obtain ⟨i, j, k, h⟩ := stack_near F o s x
    refine ⟨i, j, k, ?_⟩
    by_contra ne
    have := hV hx (sub i j k) ne
    have h2 : √2 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
    simp only at this
    linarith
  · rintro x ⟨i, j, k, rfl⟩; exact sub i j k

/-- **Theorem 24.2** from Corollary 24.1 (b) and the metric half of Theorem 24.1. -/
theorem barlowTheorem (h1 : Cor1b) (h2 : ShellAround) : BarlowTheorem := by
  intro V hne hV h12
  refine barlow_of_bonds hV (bonds h1 h2 hV h12) hne fun v hv => ?_
  have : (touching V v).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [h12 v hv]; norm_num)
  obtain ⟨w, hw, h⟩ := this
  exact ⟨w, hw, h⟩

end KeplerHand.Cons.Barlow
