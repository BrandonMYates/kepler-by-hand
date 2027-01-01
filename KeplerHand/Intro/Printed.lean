module

public import KeplerHand.Equality
public import KeplerHand.Numerics
public import KeplerHand.Numerics.Paper
public import KeplerHand.Graph.Basic
public import KeplerHand.CoverStep

/-! The introduction as printed: the deficit, the numbers `.4142…`, `.74048…`, `26 percent`, the
two angles of Figure "sectors", the Euler count, and "Reading the arithmetic".
Nothing later depends on this file. -/

@[expose] public section

open scoped BigOperators
open Finset Real
namespace KeplerHand.Intro

/-! ### Results -/

/-- "`D_v = 12 - ∑_{w ∈ S∖{v}} [1.26 - |w-v|/2]₊ / .26`, `[x]₊ = max(x,0)`" -/
theorem deficit_printed (S : Finset V3) (v : V3) :
    deficit S v = 12 - ∑ w ∈ S \ {v}, max (1.26 - ‖w - v‖ / 2) 0 / 0.26 := by
  unfold deficit Lfun
  rw [Finset.sdiff_singleton_eq_erase]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [dist_eq_norm, ← max_div_div_right (by norm_num : (0:ℝ) ≤ 0.26), zero_div]

/-- "A point at distance exactly `2` counts fully, a point at distance `2.52` or more does not
count, and the weight is linear in between." -/
theorem weight_two : max (1.26 - (2 : ℝ) / 2) 0 / 0.26 = 1 := by norm_num
theorem weight_far {r : ℝ} (h : 2.52 ≤ r) : max (1.26 - r / 2) 0 / 0.26 = 0 := by
  rw [max_eq_right (by linarith), zero_div]
theorem weight_linear {r : ℝ} (h : r ≤ 2.52) : max (1.26 - r / 2) 0 / 0.26 = 1 - (r - 2) / 0.52 := by
  rw [max_eq_left (by linarith)]; ring

/-- Theorem A, (1) and (2), from the volume formula (V) and the neighbor bound. The bounds on `k₂`
are `Vol.k₂_bounds`; both hypotheses are theorems of `Main.lean`. -/
theorem theoremA (hV : VolumeDeficit) (hN : NeighborBound) (S : Finset V3)
    (hS : (S : Set V3).Pairwise fun x y => 2 ≤ dist x y) :
    4 * √2 * #S ≤ (MeasureTheory.volume (⋃ v ∈ S, Metric.ball v √2)).toReal ∧
    4 * √2 * #S + π * k₂ * ∑ v ∈ S, deficit S v ≤
      (MeasureTheory.volume (⋃ v ∈ S, Metric.ball v √2)).toReal ∧
    ∀ v ∈ S, 0 ≤ deficit S v :=
  ⟨finiteUnion_of hN hV S hS, hV S hS, fun v hv => deficit_nonneg hN S hS v hv⟩

/-- "stated with all lengths halved and the point `v` at the origin": the weight of (3) at half the
distance is the weight in the deficit. -/
theorem weight_halved (w v : V3) (h : ‖w - v‖ ≤ 2.52) :
    (1.26 - ‖(1 / 2 : ℝ) • (w - v)‖) / 0.26 = max (1.26 - ‖w - v‖ / 2) 0 / 0.26 := by
  rw [max_eq_left (by linarith), norm_smul]; norm_num; ring

/-- "`(4π/3)/(4√2)`" is `π/√18`. -/
theorem density_const : (4 * π / 3) / (4 * √2) = π / √18 := by
  rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  have : √2 ≠ 0 := by positivity
  field_simp

/-- "`√2 - 1 = .4142…`" -/
theorem sqrt_two_sub_one : 0.4142 < √2 - 1 ∧ √2 - 1 < 0.4143 := by
  have h1 := sqrt_two_gt; have h2 := sqrt_two_lt
  constructor <;> linarith

/-- "`π/√18 = .74048…`" -/
theorem density_digits : 0.74048 < π / √18 ∧ π / √18 < 0.74049 := by
  have h1 := pi_gt; have h2 := pi_lt
  have a : (4.242640687 : ℝ) < √18 := lt_sqrt_of_sq_lt (by norm_num)
  have b : √18 < 4.242640688 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have c : 0 < √18 := by positivity
  rw [lt_div_iff₀ c, div_lt_iff₀ c]
  constructor <;> nlinarith

/-- "In Theorem B the distances vary by up to `26` percent." -/
theorem percent {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 1.26) : 0 ≤ r - 1 ∧ r - 1 ≤ 26 / 100 * 1 := by
  constructor <;> linarith

/-! ### The two halves of the proof -/

/-- "The lift `u_i` costs `u_i/.26` of a contact": the weight at radius `1 + u`. -/
theorem lift_cost (u : ℝ) : (1.26 - (1 + u)) / 0.26 = 1 - u / 0.26 := by ring

/-- "so Theorem B states that `n` neighbors have total lift at least `.26(n-12)`" -/
theorem total_lift : NeighborBound ↔ ∀ (n : ℕ) (p : Fin n → V3), IsLocal p →
    0.26 * ((n : ℝ) - 12) ≤ U p := by
  have e : ∀ (n : ℕ) (u : ℝ), (n : ℝ) - u / 0.26 ≤ 12 ↔ 0.26 * ((n : ℝ) - 12) ≤ u := by
    intro n u
    rw [sub_le_comm, le_div_iff₀ (by norm_num), mul_comm]
  simp only [NeighborBound, e]

/-- "`A_* = arccos(1/3)`, the angle of an equilateral spherical triangle of side `π/3`" -/
theorem equilateral : ang (cos (π / 3)) (cos (π / 3)) (cos (π / 3)) = Astar := by
  unfold ang Astar
  rw [cos_pi_div_three, mul_self_sqrt (by norm_num)]; norm_num

/-- Figure "sectors": "Five of them leave the gap `G = 2π - 5A_* ≃ 7.36°`". -/
theorem figure_G : |Ggap * (180 / π) - 7.36| < 0.005 := by
  have h1 := pi_gt; have h2 := pi_lt; have g1 := Ggap_gt; have g2 := Ggap_lt
  have hp := pi_pos
  rw [show Ggap * (180 / π) = Ggap * 180 / π by ring, abs_lt, lt_sub_iff_add_lt,
    sub_lt_iff_lt_add, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> norm_num at * <;> linarith

/-- "Six overlap by `Y₆ = 6A_* - 2π ≃ 63.17°`." -/
theorem figure_Y6 : |Y 6 * (180 / π) - 63.17| < 0.005 := by
  have h1 := pi_gt; have h2 := pi_lt; have g1 := Astar_gt; have g2 := Astar_lt
  have hp := pi_pos
  rw [show Y 6 * (180 / π) = (6 * Astar - 2 * π) * 180 / π by unfold Y; push_cast; ring, abs_lt,
    lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> norm_num at * <;> linarith

/-- "At a vertex of degree `d` the angle deviations from `A_*` sum to `-Y_d = 2π - dA_*`." -/
theorem deviations {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hT : IsHullTri p T) (v : Fin n) :
    ∑ f ∈ T.faces.filter (v ∈ ·), (faceAng p v f - Astar) = -Y (T.deg v) ∧
      -Y (T.deg v) = 2 * π - T.deg v * Astar := by
  have e : -Y (T.deg v) = 2 * π - T.deg v * Astar := by unfold Y; ring
  refine ⟨?_, e⟩
  rw [sum_sub_distrib, hT.angle_sum v, e, sum_const, nsmul_eq_mul, SphereTri.deg]

/-- the edges of a triangulation -/
def edges {n : ℕ} (T : SphereTri n) : Finset (Finset (Fin n)) :=
  T.faces.biUnion fun f => f.powersetCard 2

/-- "Counting edge incidences": every face has three edges and every edge lies in two faces. -/
theorem three_faces {n : ℕ} (T : SphereTri n) : 3 * #T.faces = 2 * #(edges T) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T.faces) (t := edges T)
    (fun f e => e ⊆ f)
  have h1 : ∀ f ∈ T.faces, #((edges T).bipartiteAbove (fun f e => e ⊆ f) f) = 3 := by
    intro f hf
    have : (edges T).bipartiteAbove (fun f e => e ⊆ f) f = f.powersetCard 2 := by
      ext e
      simp only [bipartiteAbove, mem_filter, edges, mem_biUnion, mem_powersetCard]
      exact ⟨fun ⟨⟨_, _, _, h⟩, h'⟩ => ⟨h', h⟩, fun ⟨h, h'⟩ => ⟨⟨f, hf, h, h'⟩, h⟩⟩
    rw [this, card_powersetCard, T.card_face f hf]; rfl
  have h2 : ∀ e ∈ edges T, #(T.faces.bipartiteBelow (fun f e => e ⊆ f) e) = 2 := by
    intro e he
    simp only [edges, mem_biUnion, mem_powersetCard] at he
    obtain ⟨f, hf, h, h'⟩ := he
    exact T.edge_two f hf e h h'
  rw [sum_congr rfl h1, sum_congr rfl h2] at h
  simp only [sum_const, smul_eq_mul] at h
  omega

/-- "vertices minus edges plus faces" is two -/
theorem euler {n : ℕ} (T : SphereTri n) : (n : ℤ) - #(edges T) + #T.faces = 2 := by
  have := three_faces T; have := T.card_faces; omega

/-- "gives `2n - 4` faces and degree sum `6n - 12`" -/
theorem face_count {n : ℕ} (T : SphereTri n) : #T.faces = 2 * n - 4 := by
  have := T.card_faces; omega
theorem degree_sum {n : ℕ} (T : SphereTri n) : ∑ v, T.deg v = 6 * n - 12 := by
  have := T.sum_deg; omega

/-- "`H = ∑[d_i-5]₊ = n - 12 + ∑[5-d_i]₊`" -/
theorem degree_excess {n : ℕ} (T : SphereTri n) :
    (T.excess : ℤ) = ∑ v, max ((T.deg v : ℤ) - 5) 0 ∧
    (T.excess : ℤ) = n - 12 + ∑ v, max (5 - (T.deg v : ℤ)) 0 := by
  have h := T.excess_add
  have a : ∀ v, max ((T.deg v : ℤ) - 5) 0 = ((T.deg v - 5 : ℕ) : ℤ) := fun v => by omega
  have b : ∀ v, max (5 - (T.deg v : ℤ)) 0 = ((5 - T.deg v : ℕ) : ℤ) := fun v => by omega
  simp only [a, b, ← Nat.cast_sum]
  exact ⟨rfl, by omega⟩

/-! ### Reading the arithmetic -/

/-- the Bernstein basis function `C(d,j) xʲ (1-x)^(d-j)` -/
def bern (d j : ℕ) (x : ℝ) : ℝ := d.choose j * x ^ j * (1 - x) ^ (d - j)

/-- "Each basis function is nonnegative …" -/
theorem bern_nonneg {d j : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ bern d j x := by
  have : 0 ≤ 1 - x := by linarith
  unfold bern; positivity
/-- "… and the sum is one." -/
theorem bern_sum (d : ℕ) (x : ℝ) : ∑ j ∈ range (d + 1), bern d j x = 1 := by
  have h := add_pow x (1 - x) d
  rw [show x + (1 - x) = 1 by ring, one_pow] at h
  rw [h]
  exact sum_congr rfl fun j _ => by unfold bern; ring

/-- "The coefficient of `xⁱ` as a function expanded in this basis at index `j` is
`C(j,i)/C(d,i)` for `j ≥ i`, zero otherwise, by the binomial theorem." -/
theorem bern_monomial {d i : ℕ} (hi : i ≤ d) (x : ℝ) :
    x ^ i = ∑ j ∈ range (d + 1), (if i ≤ j then (j.choose i : ℝ) / d.choose i else 0) * bern d j x := by
  have hd : (d.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show i + m + 1 = i + (m + 1) by ring, sum_range_add]
  rw [sum_eq_zero (fun j hj => by rw [ite_eq_right (by have := mem_range.1 hj; omega), zero_mul]), zero_add]
  have h := add_pow x (1 - x) m
  rw [show x + (1 - x) = 1 by ring, one_pow] at h
  calc x ^ i = x ^ i * ∑ k ∈ range (m + 1), x ^ k * (1 - x) ^ (m - k) * m.choose k := by
        rw [← h, mul_one]
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ m := by have := mem_range.1 hk; omega
        have hc := Nat.choose_mul (n := i + m) (k := i + k) (s := i)
        rw [show i + m - i = m by omega, show i + k - i = k by omega] at hc
        have hc' : ((i + m).choose (i + k) : ℝ) * (i + k).choose i =
          (i + m).choose i * m.choose k := by exact_mod_cast hc (by omega)
        rw [ite_eq_left (by omega), bern, show i + m - (i + k) = m - k by omega, pow_add]
        have e : ((i + k).choose i : ℝ) / (i + m).choose i *
            ((i + m).choose (i + k) * (x ^ i * x ^ k) * (1 - x) ^ (m - k)) =
            (((i + m).choose (i + k) : ℝ) * (i + k).choose i) / (i + m).choose i *
              (x ^ i * x ^ k * (1 - x) ^ (m - k)) := by ring
        rw [e, hc']; field_simp

/-- so a polynomial with nonnegative Bernstein coefficients is nonnegative on `[0,1]` -/
theorem bern_positive {d : ℕ} {c : ℕ → ℝ} (hc : ∀ j ≤ d, 0 ≤ c j) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : 0 ≤ ∑ j ∈ range (d + 1), c j * bern d j x :=
  sum_nonneg fun j hj => mul_nonneg (hc j (by have := mem_range.1 hj; omega)) (bern_nonneg h0 h1)

/-- "To check a rounded lower bound use the lower endpoint of each positive term and the upper
endpoint of each subtracted term." -/
theorem rounded {ι : Type*} (s t : Finset ι) (a a' b b' : ι → ℝ) (r : ℝ) (ha : ∀ i ∈ s, a' i ≤ a i)
    (hb : ∀ i ∈ t, b i ≤ b' i) (h : r ≤ ∑ i ∈ s, a' i - ∑ i ∈ t, b' i) :
    r ≤ ∑ i ∈ s, a i - ∑ i ∈ t, b i := by
  linarith [sum_le_sum ha, sum_le_sum hb]

/-- "`π/4 = 4 arctan(1/5) - arctan(1/239)`" -/
theorem machin : π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239) := by
  have := PaperConst.machin; linarith

/-- "`arctan t = 2 arctan(t/(1+√(1+t²)))`" -/
theorem arctan_half (t : ℝ) : arctan t = 2 * arctan (t / (1 + √(1 + t ^ 2))) := by
  have hs : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := sq_sqrt (by positivity)
  have hs1 : 1 ≤ √(1 + t ^ 2) := one_le_sqrt.2 (by nlinarith [sq_nonneg t])
  set s := √(1 + t ^ 2)
  have hq : |t| < 1 + s := by
    have : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [abs_nonneg t]
  have hp : 0 < 1 + s := by linarith
  have h1 : -1 < t / (1 + s) := by rw [lt_div_iff₀ hp]; linarith [(abs_lt.1 hq).1]
  have h2 : t / (1 + s) < 1 := by rw [div_lt_one hp]; exact (abs_lt.1 hq).2
  rw [two_mul_arctan h1 h2]
  congr 1
  have h3 : (1 + s) ^ 2 - t ^ 2 = 2 * (1 + s) := by nlinarith
  have h4 : 1 - (t / (1 + s)) ^ 2 = 2 / (1 + s) := by
    rw [div_pow, eq_div_iff hp.ne', sub_mul, div_mul_eq_mul_div, sub_eq_iff_eq_add, one_mul,
      ← sub_eq_iff_eq_add', eq_div_iff (by positivity)]
    nlinarith
  rw [h4]; field_simp

/-- "`A_* = 2 arctan(1/√2)`" -/
theorem astar_arctan : Astar = 2 * arctan (1 / √2) := by
  have h2 : (0:ℝ) < √2 := by positivity
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : 0 ≤ arctan (1 / √2) := arctan_nonneg.2 (by positivity)
  have h1 : arctan (1 / √2) < π / 2 := arctan_lt_pi_div_two _
  rw [Astar, ← arccos_cos (x := 2 * arctan (1 / √2)) (by linarith) (by linarith), cos_two_mul,
    cos_sq_arctan, div_pow, hs]
  norm_num

/-- the half step of the previous formula -/
noncomputable def halfArg (t : ℝ) : ℝ := t / (1 + √(1 + t ^ 2))
/-- "to bring `|t|` below `.2`": three half steps do it for every `t`, and two for `|t| ≤ 1`. -/
theorem below_fifth (t : ℝ) : |halfArg (halfArg (halfArg t))| < 0.2 := by
  have e : arctan t = 8 * arctan (halfArg (halfArg (halfArg t))) := by
    rw [arctan_half t, arctan_half (t / _), arctan_half (t / _ / _)]; unfold halfArg; ring
  have h5 : π / 16 < arctan (1 / 5) := by
    have := PaperConst.machin
    have : 0 < arctan (1 / 239) := arctan_pos.2 (by norm_num)
    linarith
  have a := arctan_lt_pi_div_two t
  have b := neg_pi_div_two_lt_arctan t
  rw [abs_lt]
  constructor
  · have : arctan (-(1 / 5)) < arctan (halfArg (halfArg (halfArg t))) := by
      rw [arctan_neg]; linarith
    have := arctan_strictMono.lt_iff_lt.1 this
    linarith
  · have : arctan (halfArg (halfArg (halfArg t))) < arctan (1 / 5) := by linarith
    have := arctan_strictMono.lt_iff_lt.1 this
    linarith
theorem below_fifth_two {t : ℝ} (ht : |t| ≤ 1) : |halfArg (halfArg t)| < 0.2 := by
  have e : arctan t = 4 * arctan (halfArg (halfArg t)) := by
    rw [arctan_half t, arctan_half (t / _)]; unfold halfArg; ring
  have h5 : π / 16 < arctan (1 / 5) := by
    have := PaperConst.machin
    have : 0 < arctan (1 / 239) := arctan_pos.2 (by norm_num)
    linarith
  have a : arctan t ≤ π / 4 := by
    rw [← arctan_one]; exact arctan_strictMono.monotone (abs_le.1 ht).2
  have b : -(π / 4) ≤ arctan t := by
    rw [← arctan_one, ← arctan_neg]; exact arctan_strictMono.monotone (abs_le.1 ht).1
  rw [abs_lt]
  constructor
  · have : arctan (-(1 / 5)) < arctan (halfArg (halfArg t)) := by rw [arctan_neg]; linarith
    have := arctan_strictMono.lt_iff_lt.1 this
    linarith
  · have : arctan (halfArg (halfArg t)) < arctan (1 / 5) := by linarith
    have := arctan_strictMono.lt_iff_lt.1 this
    linarith

/-- "then take consecutive alternating sums through degrees 23 and 25": `atanS 12` ends with the
term of degree 23, `atanS 13` with the term of degree 25. They enclose the arctangent, and the
enclosure is shorter than `10⁻¹⁸` for `t < .2`. -/
theorem degrees : 2 * (12 - 1) + 1 = 23 ∧ 2 * (13 - 1) + 1 = 25 := by norm_num
theorem arctan_enclosure {t : ℝ} (h : 0 ≤ t) :
    PaperConst.atanS 12 t ≤ arctan t ∧ arctan t ≤ PaperConst.atanS 13 t := by
  have a := PaperConst.atan_alternating 12 h
  have b := PaperConst.atan_alternating 13 h
  norm_num at a b
  exact ⟨by linarith, by linarith⟩
theorem arctan_enclosure_neg {t : ℝ} (h : t ≤ 0) :
    PaperConst.atanS 13 t ≤ arctan t ∧ arctan t ≤ PaperConst.atanS 12 t := by
  have o : ∀ n, PaperConst.atanS n (-t) = -PaperConst.atanS n t := fun n => by
    unfold PaperConst.atanS
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Odd.neg_pow ⟨j, rfl⟩]; ring
  have := arctan_enclosure (t := -t) (by linarith)
  rw [o, o, arctan_neg] at this
  exact ⟨by linarith [this.2], by linarith [this.1]⟩
theorem arctan_width {t : ℝ} (h : 0 ≤ t) (h2 : t < 0.2) :
    PaperConst.atanS 13 t - PaperConst.atanS 12 t < 1 / 10 ^ 18 := by
  have e : PaperConst.atanS 13 t - PaperConst.atanS 12 t = t ^ 25 / 25 := by
    unfold PaperConst.atanS; rw [sum_range_succ]; norm_num
  have := pow_le_pow_left₀ h h2.le 25
  rw [e]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right this (by norm_num)) (by norm_num)

/-- "Square and cube roots can be bracketed by raising rational endpoints to the indicated
power." -/
theorem root_bracket {k : ℕ} (hk : k ≠ 0) {a b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h1 : a ^ k ≤ x) (h2 : x ≤ b ^ k) (ha : 0 ≤ a) :
    a ≤ x ^ ((1 : ℝ) / k) ∧ x ^ ((1 : ℝ) / k) ≤ b := by
  have hr : 0 ≤ x ^ ((1 : ℝ) / k) := rpow_nonneg hx _
  have e : (x ^ ((1 : ℝ) / k)) ^ k = x := by rw [one_div]; exact rpow_inv_natCast_pow hx hk
  exact ⟨le_of_pow_le_pow_left₀ hk hr (by rw [e]; exact h1),
    le_of_pow_le_pow_left₀ hk hb (by rw [e]; exact h2)⟩

/-! ### Section 1, two remaining sentences -/

/-- "`E = U/.26`, `S = ∑ l_i = n - E`" is `HarmonicPrinted.S_eq`. Here: "`c(1.26,1+u) ≥ c(1.26,1)
= .63`". -/
theorem contact_126 : contact 1.26 1 = 0.63 := by unfold contact; norm_num
theorem contact_126_le {u : ℝ} (hu : 0 ≤ u) : contact 1.26 1 ≤ contact 1.26 (1 + u) := by
  rw [contact_126, contact, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hu hu]

/-- "Suppose `E ≤ n - 12`, and assume the strict bound `E' > n + 1 - 12` at `n + 1` neighbors.
Then every unit vector has dot greater than `.63` with some direction." -/
theorem covering {n : ℕ} (p : Fin n → V3) (hp : IsLocal p) (hE : U p / 0.26 ≤ (n : ℝ) - 12)
    (hs : ∀ q : Fin (n + 1) → V3, IsLocal q → (n : ℝ) + 1 - 12 < U q / 0.26) : Covers p := by
  refine coverStep n p hp fun q hq => ?_
  have h := hs q hq
  rw [div_le_iff₀ (by norm_num)] at hE
  rw [lt_div_iff₀ (by norm_num)] at h
  linarith

/-- "Since `S < 11.991`, the needed strict bound holds for every `n ≥ 15`, so this covering applies
immediately at `n = 14`." -/
theorem covering_fourteen (h15 : HarmonicBound) (p : Fin 14 → V3) (hp : IsLocal p)
    (hE : U p / 0.26 ≤ 2) : Covers p := by
  refine covering p hp (by norm_num at hE ⊢; linarith) fun q hq => ?_
  have := h15 15 q le_rfl hq
  norm_num at this ⊢; linarith
/-- "It is applied at `n = 13` only after Section 2 has been proved." -/
theorem covering_thirteen (h14 : FourteenBound) (p : Fin 13 → V3) (hp : IsLocal p)
    (hE : U p / 0.26 ≤ 1) : Covers p := by
  refine covering p hp (by norm_num at hE ⊢; linarith) fun q hq => ?_
  have := h14 q hq
  rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith

end KeplerHand.Intro
