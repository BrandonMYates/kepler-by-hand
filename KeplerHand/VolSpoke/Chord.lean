module

public import KeplerHand.VolSpoke.Defs

/-! Piece CHORD: formula (quotient) and its estimate (Volume.tex, section 6, "The chord"). -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
namespace ChordAux

/-- twice the paper's `𝒮`; `k` is opposite to `y`, `w` opposite to `j` -/
def S2 (y j k w b : ℝ) : ℝ := y * k ^ 2 + j * w ^ 2 - (y + j) * (b ^ 2 + y * j)
/-- twice the paper's `𝒟` -/
def D2 (y j k w b : ℝ) : ℝ := j * (k ^ 2 - w ^ 2) + (y - j) * (k ^ 2 - b ^ 2 + y * j)

/-- the poles at `±s`, `±d` contributed by one face -/
noncomputable def Fc (α y j k w b dy dj p : ℝ) : ℝ :=
  -((α - (dy + dj)) * S2 y j k w b * (1 / (y + j - p))
    - (3 * α - (dy + dj)) * S2 y j k w b * (1 / (y + j + p))
    + (α + (dy - dj)) * D2 y j k w b * (1 / (p - (y - j)))
    - (α - (dy - dj)) * D2 y j k w b * (1 / (p + (y - j)))) / 4

/-- `𝒮𝒰 + 𝒟𝒱` of one face -/
noncomputable def FQ (α y j k w b dy dj p₁ p : ℝ) : ℝ :=
  ((α - (dy + dj)) * S2 y j k w b * (1 / ((y + j - 2) * (y + j - p) * (y + j - p₁)))
    - (3 * α - (dy + dj)) * S2 y j k w b * (1 / ((y + j + 2) * (y + j + p) * (y + j + p₁)))
    + (α + (dy - dj)) * D2 y j k w b * (1 / ((2 - (y - j)) * (p - (y - j)) * (p₁ - (y - j))))
    - (α - (dy - dj)) * D2 y j k w b * (1 / ((2 + (y - j)) * (p + (y - j)) * (p₁ + (y - j))))) / 4

/-! ### Partial fractions -/

lemma heron (p y j : ℝ) (hp : p ≠ 0) :
    rr p y j = ((y + j) ^ 2 - p ^ 2) * (p ^ 2 - (y - j) ^ 2) / (4 * p ^ 2) := by
  unfold rr Uu; field_simp; ring

/-- `p h` as a function of `p`, in the letters of one face -/
noncomputable def ph (y j k w b p : ℝ) : ℝ :=
  (-p ^ 3 + (y ^ 2 + j ^ 2 + k ^ 2 + w ^ 2 - 2 * b ^ 2) * p
    + (y ^ 2 - j ^ 2) * (k ^ 2 - w ^ 2) / p) / 4

/-- formula (slacks) -/
lemma slack (α dy dj p y j : ℝ) (hp : p ≠ 0) (h1 : y + j - p ≠ 0) (h2 : y + j + p ≠ 0)
    (h3 : p - (y - j) ≠ 0) (h4 : p + (y - j) ≠ 0) :
    ((α * (1 - y / p) - dy) * y * (1 - Uu p y j) + (α * (1 - j / p) - dj) * j * Uu p y j)
        / rr p y j
      = ((α - (dy + dj)) * (1 / (y + j - p)) + (3 * α - (dy + dj)) * (1 / (y + j + p))
        + (α + (dy - dj)) * (1 / (p - (y - j))) + (α - (dy - dj)) * (1 / (p + (y - j)))) / 2
        - 2 * α / p := by
  have e : rr p y j = (y + j - p) * (y + j + p) * (p - (y - j)) * (p + (y - j)) / (4 * p ^ 2) := by
    rw [heron p y j hp]; ring
  have hr : rr p y j ≠ 0 := by
    rw [e]; positivity
  rw [div_eq_iff hr, e]
  unfold Uu
  field_simp
  ring

/-- the regular parts left over by the four poles, and `2αh` -/
noncomputable def rem (α dy dj y j k w b p : ℝ) : ℝ :=
  -((α - (dy + dj)) * -((y ^ 2 + j ^ 2 + k ^ 2 + w ^ 2 - 2 * b ^ 2)
        - (p ^ 2 + p * (y + j) + (y + j) ^ 2) - (y - j) * (k ^ 2 - w ^ 2) / p)
    + (3 * α - (dy + dj)) * ((y ^ 2 + j ^ 2 + k ^ 2 + w ^ 2 - 2 * b ^ 2)
        - (p ^ 2 - p * (y + j) + (y + j) ^ 2) + (y - j) * (k ^ 2 - w ^ 2) / p)
    + (α + (dy - dj)) * ((y ^ 2 + j ^ 2 + k ^ 2 + w ^ 2 - 2 * b ^ 2)
        - (p ^ 2 + p * (y - j) + (y - j) ^ 2) - (y + j) * (k ^ 2 - w ^ 2) / p)
    + (α - (dy - dj)) * ((y ^ 2 + j ^ 2 + k ^ 2 + w ^ 2 - 2 * b ^ 2)
        - (p ^ 2 - p * (y - j) + (y - j) ^ 2) + (y + j) * (k ^ 2 - w ^ 2) / p)) / 8
  + 2 * α * ph y j k w b p / p

lemma pole1 (y j k w b p : ℝ) (hp : p ≠ 0) (h1 : y + j - p ≠ 0) :
    ph y j k w b p * (1 / (y + j - p)) = S2 y j k w b / 2 * (1 / (y + j - p))
      - ((y ^ 2 + j ^ 2 + k ^ 2 + w ^ 2 - 2 * b ^ 2)
        - (p ^ 2 + p * (y + j) + (y + j) ^ 2) - (y - j) * (k ^ 2 - w ^ 2) / p) / 4 := by
  unfold ph S2; field_simp; ring

lemma pole2 (y j k w b p : ℝ) (hp : p ≠ 0) (h1 : y + j + p ≠ 0) :
    ph y j k w b p * (1 / (y + j + p)) = -S2 y j k w b / 2 * (1 / (y + j + p))
      + ((y ^ 2 + j ^ 2 + k ^ 2 + w ^ 2 - 2 * b ^ 2)
        - (p ^ 2 - p * (y + j) + (y + j) ^ 2) + (y - j) * (k ^ 2 - w ^ 2) / p) / 4 := by
  unfold ph S2; field_simp; ring

lemma pole3 (y j k w b p : ℝ) (hp : p ≠ 0) (h1 : p - (y - j) ≠ 0) :
    ph y j k w b p * (1 / (p - (y - j))) = D2 y j k w b / 2 * (1 / (p - (y - j)))
      + ((y ^ 2 + j ^ 2 + k ^ 2 + w ^ 2 - 2 * b ^ 2)
        - (p ^ 2 + p * (y - j) + (y - j) ^ 2) - (y + j) * (k ^ 2 - w ^ 2) / p) / 4 := by
  unfold ph D2; field_simp; ring

lemma pole4 (y j k w b p : ℝ) (hp : p ≠ 0) (h1 : p + (y - j) ≠ 0) :
    ph y j k w b p * (1 / (p + (y - j))) = -D2 y j k w b / 2 * (1 / (p + (y - j)))
      + ((y ^ 2 + j ^ 2 + k ^ 2 + w ^ 2 - 2 * b ^ 2)
        - (p ^ 2 - p * (y - j) + (y - j) ^ 2) + (y + j) * (k ^ 2 - w ^ 2) / p) / 4 := by
  unfold ph D2; field_simp; ring

/-- one face: `-p h` times formula (slacks) -/
lemma face_id (α dy dj p y j k w b : ℝ) (hp : p ≠ 0) (h1 : y + j - p ≠ 0) (h2 : y + j + p ≠ 0)
    (h3 : p - (y - j) ≠ 0) (h4 : p + (y - j) ≠ 0) :
    -(ph y j k w b p * (((α * (1 - y / p) - dy) * y * (1 - Uu p y j)
        + (α * (1 - j / p) - dj) * j * Uu p y j) / rr p y j))
      = Fc α y j k w b dy dj p + rem α dy dj y j k w b p := by
  rw [slack α dy dj p y j hp h1 h2 h3 h4]
  have e1 := pole1 y j k w b p hp h1
  have e2 := pole2 y j k w b p hp h2
  have e3 := pole3 y j k w b p hp h3
  have e4 := pole4 y j k w b p hp h4
  unfold Fc rem
  linear_combination (-(α - (dy + dj)) / 2) * e1 - ((3 * α - (dy + dj)) / 2) * e2
    - ((α + (dy - dj)) / 2) * e3 - ((α - (dy - dj)) / 2) * e4

lemma ph_eq (x p q a b z : ℝ) (hp : p ≠ 0) : p * hh x p q a b z = ph x q z a b p := by
  unfold hh ph Uu; field_simp; ring

/-- the part of `pΦ` without the four spokes -/
lemma core_id (α f₁ f₂ g g' x p q a b z : ℝ) (hp : p ≠ 0) :
    p * (EE x p q a b z / 6 - α * b * (1 - b / p) + f₁ * hh x p q a b z
        - f₂ / 2 * (g * rr p x q + g' * rr p z a))
      = -(b ^ 2 / 12 + f₁ / 4 - f₂ / 8 * (g + g')) * p ^ 3
        + ((a^2*b^2 + a^2*q^2 - a^2*z^2 - b^4 + b^2*q^2 + b^2*x^2 + b^2*z^2 - q^2*x^2 + x^2*z^2)/24
          - α * b + f₁ * (x^2+q^2+z^2+a^2-2*b^2) / 4
          - f₂ * (g * (x^2+q^2) + g' * (z^2+a^2)) / 4) * p + α * b ^ 2
        + (f₁ / 4 * ((x^2-q^2)*(z^2-a^2)) + f₂ / 8 * (g * (x^2-q^2)^2 + g' * (z^2-a^2)^2)) / p := by
  unfold EE hh rr Uu; field_simp; ring

/-- the terms of the spokes without `h` cancel the regular parts -/
lemma rest_id (α x p q a b z dx dq da dz : ℝ) (hp : p ≠ 0) :
    p * ((α * (1 - x / p) - dx) * x * Uu p z a + (α * (1 - q / p) - dq) * q * (1 - Uu p z a)
      + (α * (1 - z / p) - dz) * z * Uu p x q + (α * (1 - a / p) - da) * a * (1 - Uu p x q))
      + rem α dx dq x q z a b p + rem α dz da z a x q b p = 0 := by
  unfold rem ph Uu; field_simp; ring

/-- the partial fraction expansion of `pΦ` -/
lemma expansion (α f₁ f₂ g g' x p q a b z dx dq da dz : ℝ) (hp : p ≠ 0)
    (h1 : x + q - p ≠ 0) (h2 : x + q + p ≠ 0) (h3 : p - (x - q) ≠ 0) (h4 : p + (x - q) ≠ 0)
    (k1 : z + a - p ≠ 0) (k2 : z + a + p ≠ 0) (k3 : p - (z - a) ≠ 0) (k4 : p + (z - a) ≠ 0) :
    p * Phi α f₁ f₂ g g' x p q a b z dx dq da dz
      = -(b ^ 2 / 12 + f₁ / 4 - f₂ / 8 * (g + g')) * p ^ 3
        + ((a^2*b^2 + a^2*q^2 - a^2*z^2 - b^4 + b^2*q^2 + b^2*x^2 + b^2*z^2 - q^2*x^2 + x^2*z^2)/24
          - α * b + f₁ * (x^2+q^2+z^2+a^2-2*b^2) / 4
          - f₂ * (g * (x^2+q^2) + g' * (z^2+a^2)) / 4) * p + α * b ^ 2
        + (f₁ / 4 * ((x^2-q^2)*(z^2-a^2)) + f₂ / 8 * (g * (x^2-q^2)^2 + g' * (z^2-a^2)^2)) / p
        + Fc α x q z a b dx dq p + Fc α z a x q b dz da p := by
  have F1 := face_id α dx dq p x q z a b hp h1 h2 h3 h4
  have F2 := face_id α dz da p z a x q b hp k1 k2 k3 k4
  have e : ph z a x q b p = ph x q z a b p := by unfold ph; ring
  rw [← ph_eq x p q a b z hp] at F1 e
  rw [e] at F2
  have C := core_id α f₁ f₂ g g' x p q a b z hp
  have R := rest_id α x p q a b z dx dq da dz hp
  unfold Phi
  linear_combination C + R + F1 + F2

/-! ### Differences to the chord -/

lemma ch1 (s p p₁ : ℝ) (h0 : s - 2 ≠ 0) (h : s - p ≠ 0) (h1 : s - p₁ ≠ 0) :
    (p₁ - 2) * (1 / (s - p)) - (p₁ - p) * (1 / (s - 2)) - (p - 2) * (1 / (s - p₁))
      = -((p - 2) * (p₁ - p) * (p₁ - 2)) * (1 / ((s - 2) * (s - p) * (s - p₁))) := by
  field_simp; ring
lemma ch2 (s p p₁ : ℝ) (h0 : s + 2 ≠ 0) (h : s + p ≠ 0) (h1 : s + p₁ ≠ 0) :
    (p₁ - 2) * (1 / (s + p)) - (p₁ - p) * (1 / (s + 2)) - (p - 2) * (1 / (s + p₁))
      = -((p - 2) * (p₁ - p) * (p₁ - 2)) * (1 / ((s + 2) * (s + p) * (s + p₁))) := by
  field_simp; ring

lemma ch3 (p p₁ : ℝ) (h0 : p ≠ 0) (h1 : p₁ ≠ 0) :
    (p₁ - 2) * (1 / p) - (p₁ - p) * (1 / 2) - (p - 2) * (1 / p₁)
      = -((p - 2) * (p₁ - p) * (p₁ - 2)) * (1 / (2 * p₁ * p)) := by
  field_simp; ring

lemma Fc_chord (α y j k w b dy dj p₁ p : ℝ) (h1 : y + j - p ≠ 0) (h2 : y + j + p ≠ 0)
    (h3 : p - (y - j) ≠ 0) (h4 : p + (y - j) ≠ 0)
    (k1 : y + j - 2 ≠ 0) (k2 : y + j + 2 ≠ 0) (k3 : 2 - (y - j) ≠ 0) (k4 : 2 + (y - j) ≠ 0)
    (l1 : y + j - p₁ ≠ 0) (l2 : y + j + p₁ ≠ 0) (l3 : p₁ - (y - j) ≠ 0) (l4 : p₁ + (y - j) ≠ 0) :
    (p₁ - 2) * Fc α y j k w b dy dj p - (p₁ - p) * Fc α y j k w b dy dj 2
        - (p - 2) * Fc α y j k w b dy dj p₁
      = (p - 2) * (p₁ - p) * (p₁ - 2) * FQ α y j k w b dy dj p₁ p := by
  have e1 := ch1 (y + j) p p₁ k1 h1 l1
  have e2 := ch2 (y + j) p p₁ k2 h2 l2
  have e3 := ch2 (-(y - j)) p p₁ (by rwa [neg_add_eq_sub]) (by rwa [neg_add_eq_sub])
    (by rwa [neg_add_eq_sub])
  have e4 := ch2 (y - j) p p₁ (by rwa [add_comm]) (by rwa [add_comm]) (by rwa [add_comm])
  simp only [neg_add_eq_sub] at e3
  simp only [add_comm (y - j)] at e4
  unfold Fc FQ
  linear_combination (-(α - (dy + dj)) * S2 y j k w b / 4) * e1
    + ((3 * α - (dy + dj)) * S2 y j k w b / 4) * e2
    + (-(α + (dy - dj)) * D2 y j k w b / 4) * e3 + ((α - (dy - dj)) * D2 y j k w b / 4) * e4

/-- formula (quotient) -/
lemma quotient (α f₁ f₂ g g' p₁ x p q a b z dx dq da dz : ℝ)
    (hp : 2 ≤ p) (hp1 : p ≤ p₁)
    (h1 : p₁ < x + q) (h2 : x - q < 2) (h3 : -2 < x - q)
    (k1 : p₁ < z + a) (k2 : z - a < 2) (k3 : -2 < z - a) :
    (p₁ - 2) * (p * Phi α f₁ f₂ g g' x p q a b z dx dq da dz)
      - (p₁ - p) * (2 * Phi α f₁ f₂ g g' x 2 q a b z dx dq da dz)
      - (p - 2) * (p₁ * Phi α f₁ f₂ g g' x p₁ q a b z dx dq da dz)
      = (p - 2) * (p₁ - p) * (p₁ - 2) *
        ((2 + p + p₁) * (b ^ 2 / 12 + f₁ / 4 - f₂ / 8 * (g + g'))
          - (f₁ / 4 * ((x^2-q^2)*(z^2-a^2)) + f₂ / 8 * (g * (x^2-q^2)^2 + g' * (z^2-a^2)^2))
              * (1 / (2 * p₁ * p))
          + FQ α x q z a b dx dq p₁ p + FQ α z a x q b dz da p₁ p) := by
  have E (t : ℝ) (ht : 2 ≤ t) (ht1 : t ≤ p₁) := expansion α f₁ f₂ g g' x t q a b z dx dq da dz
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [E p hp hp1, E 2 le_rfl (by linarith), E p₁ (by linarith) le_rfl]
  have c1 := Fc_chord α x q z a b dx dq p₁ p (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have c2 := Fc_chord α z a x q b dz da p₁ p (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have c3 := ch3 p p₁ (by linarith) (by linarith)
  linear_combination c1 + c2 + (f₁ / 4 * ((x^2-q^2)*(z^2-a^2))
    + f₂ / 8 * (g * (x^2-q^2)^2 + g' * (z^2-a^2)^2)) * c3

/-! ### Estimates -/

/-- `𝒜` -/
noncomputable def AA (d : ℝ) : ℝ := 0.98 * (4 + d) ^ 3 / (16 * (2 + d) * (1.53 + d) ^ 2)
/-- `ℬ` -/
noncomputable def BB (d : ℝ) : ℝ :=
  (1.05 * (1 / ((2 - d) ^ 2 * (2.4 - d))) - 0.908 * (1 / ((2 + d) ^ 2 * (2.4 + d)))) / 2

lemma AA_le (d : ℝ) (h : 0 ≤ d) : AA d ≤ 0.84 := by
  unfold AA
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_nonneg h 2, pow_nonneg h 3]

/-- the polynomial of degree 8, written in `d` and `1 - d` instead of `t = d/(1-d)` -/
lemma AB_lt (d : ℝ) (h : 0 ≤ d) (h1 : d ≤ 5 / 6) :
    AA d + (5.7 - 4 * d - d ^ 2) * BB d < 0.96 := by
  have e : 0.96 - (AA d + (5.7 - 4 * d - d ^ 2) * BB d)
      = (543111651/31250000*(1-d)^8 + 22680673893/125000000*d^1*(1-d)^7 + 3676357019/5000000*d^2*(1-d)^6 + 765864440549/500000000*d^3*(1-d)^5 + 180494948429/100000000*d^4*(1-d)^4 + 161038103979/125000000*d^5*(1-d)^3 + 20823787327/31250000*d^6*(1-d)^2 + 6163251851/20000000*d^7*(1-d)^1 + 42390645619/500000000*d^8) / ((1.53 + d) ^ 2 * ((2 - d) * (2 + d)) ^ 2 * ((2.4 - d) * (2.4 + d))) := by
    have a1 : 2 - d ≠ 0 := by linarith
    have a2 : 2 + d ≠ 0 := by linarith
    have a3 : 2.4 - d ≠ 0 := by linarith
    have a4 : 2.4 + d ≠ 0 := by linarith
    have a5 : 1.53 + d ≠ 0 := by linarith
    unfold AA BB
    rw [eq_div_iff (by positivity)]
    field_simp
    ring
  have b1 : 0 < 2 - d := by linarith
  have b2 : 0 < 2.4 - d := by linarith
  have b3 : 0 < 1 - d := by linarith
  have : 0 < 0.96 - (AA d + (5.7 - 4 * d - d ^ 2) * BB d) := by
    rw [e]; positivity
  linarith

/-- the poles at `±s` -/
lemma face_s (α y j k w b σ p₁ p : ℝ) (ha : 0.97499 < α) (ha1 : α < 0.974991)
    (hs : 0 ≤ σ) (hs1 : σ ≤ 0.1328)
    (hp : 2 ≤ p) (hpp : p ≤ p₁) (hp1 : p₁ < 2.47)
    (hj : 2 ≤ j) (hd : j ≤ y) (hk : 2 ≤ k) (hw : 2 ≤ w) (hb : 2 ≤ b)
    (hk8 : k ^ 2 ≤ 8) (hw8 : w ^ 2 ≤ 8) :
    -(b ^ 2 / 4 * AA (y - j)) ≤
      ((α - σ) * S2 y j k w b * (1 / ((y + j - 2) * (y + j - p) * (y + j - p₁)))
       - (3 * α - σ) * S2 y j k w b * (1 / ((y + j + 2) * (y + j + p) * (y + j + p₁)))) / 4 := by
  have hb2 : 4 ≤ b ^ 2 := by nlinarith
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have hw2 : 4 ≤ w ^ 2 := by nlinarith
  have hyj : 4 ≤ y * j := by nlinarith
  have S0 : S2 y j k w b ≤ 0 := by
    unfold S2
    nlinarith [mul_le_mul_of_nonneg_left hk8 (by linarith : 0 ≤ y),
      mul_le_mul_of_nonneg_left hw8 (by linarith : 0 ≤ j),
      mul_nonneg (by linarith : 0 ≤ y + j) (by linarith : 0 ≤ b ^ 2 + y * j - 8)]
  have S1 : -((y + j) ^ 3 * b ^ 2 / 16) ≤ S2 y j k w b := by
    have t1 : -((y + j) * (b ^ 2 - 4 + y * j)) ≤ S2 y j k w b := by
      unfold S2
      nlinarith [mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ y),
        mul_le_mul_of_nonneg_left hw2 (by linarith : 0 ≤ j)]
    have t2 : b ^ 2 - 4 + y * j ≤ (y + j) ^ 2 * b ^ 2 / 16 := by
      nlinarith [sq_nonneg (y - j), mul_nonneg (by linarith : 0 ≤ b ^ 2 - 4)
        (by nlinarith : 0 ≤ (y + j) ^ 2 - 16)]
    nlinarith [mul_le_mul_of_nonneg_left t2 (by linarith : 0 ≤ y + j)]
  have q1 : 0 < y + j - 2 := by linarith
  have q2 : 0 < y + j - p := by linarith
  have q3 : 0 < y + j - p₁ := by linarith
  have q4 : 0 < y + j + 2 := by linarith
  have q5 : 0 < y + j + p := by linarith
  have q6 : 0 < y + j + p₁ := by linarith
  have hdd : 0 ≤ y - j := by linarith
  have N2 : 0 ≤ -((3 * α - σ) * S2 y j k w b
      * (1 / ((y + j + 2) * (y + j + p) * (y + j + p₁)))) := by
    have : 0 ≤ (3 * α - σ) * -S2 y j k w b
      * (1 / ((y + j + 2) * (y + j + p) * (y + j + p₁))) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have r1 : (y + j) / (y + j - 2) ≤ (4 + (y - j)) / (2 + (y - j)) := by
    rw [div_le_div_iff₀ q1 (by linarith)]; nlinarith
  have r2 : (y + j) / (y + j - p) ≤ (4 + (y - j)) / (1.53 + (y - j)) := by
    rw [div_le_div_iff₀ q2 (by linarith)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ j - 2) (by linarith : 0 ≤ 4 + (y - j)),
      mul_nonneg (by linarith : 0 ≤ 2.47 - p) (by linarith : 0 ≤ 4 + (y - j))]
  have r3 : (y + j) / (y + j - p₁) ≤ (4 + (y - j)) / (1.53 + (y - j)) := by
    rw [div_le_div_iff₀ q3 (by linarith)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ j - 2) (by linarith : 0 ≤ 4 + (y - j)),
      mul_nonneg (by linarith : 0 ≤ 2.47 - p₁) (by linarith : 0 ≤ 4 + (y - j))]
  have hs0 : 0 ≤ y + j := by linarith
  have r : (y + j) ^ 3 * (1 / ((y + j - 2) * (y + j - p) * (y + j - p₁)))
      ≤ (4 + (y - j)) ^ 3 / ((2 + (y - j)) * (1.53 + (y - j)) ^ 2) := by
    calc _ = (y + j) / (y + j - 2) * ((y + j) / (y + j - p)) * ((y + j) / (y + j - p₁)) := by
          field_simp
      _ ≤ (4 + (y - j)) / (2 + (y - j)) * ((4 + (y - j)) / (1.53 + (y - j)))
            * ((4 + (y - j)) / (1.53 + (y - j))) := by gcongr
      _ = _ := by
          have : 2 + (y - j) ≠ 0 := by linarith
          have : 1.53 + (y - j) ≠ 0 := by linarith
          field_simp
  have eA : AA (y - j) = 0.98 / 16 * ((4 + (y - j)) ^ 3 / ((2 + (y - j)) * (1.53 + (y - j)) ^ 2)) := by
    unfold AA
    have : 2 + (y - j) ≠ 0 := by linarith
    have : 1.53 + (y - j) ≠ 0 := by linarith
    field_simp
  have hP : 0 ≤ 1 / ((y + j - 2) * (y + j - p) * (y + j - p₁)) := by positivity
  generalize 1 / ((y + j - 2) * (y + j - p) * (y + j - p₁)) = P at *
  have m1 : (α - σ) * -S2 y j k w b * P ≤ 0.98 * ((y + j) ^ 3 * b ^ 2 / 16) * P := by
    apply mul_le_mul_of_nonneg_right _ hP
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have m2 := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 0.98 * b ^ 2 / 16)
  rw [eA]
  nlinarith

/-- `𝒱 ≤ ℬ` -/
lemma V_le (u v d p₁ p : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 5 / 6) (hp : 2 ≤ p) (hp1 : 2.4 < p₁)
    (hu0 : 0 < u) (hu : u ≤ 1.05) (hv : 0.908 ≤ v)
    (h : 0 ≤ u * (1 / ((2 - d) * (p - d) * (p₁ - d))) - v * (1 / ((2 + d) * (p + d) * (p₁ + d)))) :
    (u * (1 / ((2 - d) * (p - d) * (p₁ - d))) - v * (1 / ((2 + d) * (p + d) * (p₁ + d)))) / 2
      ≤ BB d := by
  have q1 : 0 < 2 - d := by linarith
  have q2 : 0 < p - d := by linarith
  have q3 : 0 < p₁ - d := by linarith
  have q4 : 0 < 2 + d := by linarith
  have q5 : 0 < p + d := by linarith
  have q6 : 0 < p₁ + d := by linarith
  have q7 : 0 < 2.4 - d := by linarith
  have q8 : 0 < 2.4 + d := by linarith
  have e3 : 1 / ((2 - d) ^ 2 * (2.4 - d)) = (p - d) / (2 - d) * ((p₁ - d) / (2.4 - d))
      * (1 / ((2 - d) * (p - d) * (p₁ - d))) := by field_simp
  have e4 : 1 / ((2 + d) ^ 2 * (2.4 + d)) = (p + d) / (2 + d) * ((p₁ + d) / (2.4 + d))
      * (1 / ((2 + d) * (p + d) * (p₁ + d))) := by field_simp
  have R : (p + d) / (2 + d) * ((p₁ + d) / (2.4 + d))
      ≤ (p - d) / (2 - d) * ((p₁ - d) / (2.4 - d)) := by
    apply mul_le_mul
    · rw [div_le_div_iff₀ q4 q1]; nlinarith
    · rw [div_le_div_iff₀ q8 q7]; nlinarith
    · positivity
    · positivity
  have R1 : 1 ≤ (p + d) / (2 + d) * ((p₁ + d) / (2.4 + d)) := by
    apply one_le_mul_of_one_le_of_one_le
    · rw [le_div_iff₀ q4]; linarith
    · rw [le_div_iff₀ q8]; linarith
  have P3 : 0 < 1 / ((2 - d) * (p - d) * (p₁ - d)) := by positivity
  have P4 : 0 < 1 / ((2 + d) * (p + d) * (p₁ + d)) := by positivity
  unfold BB
  rw [e3, e4]
  generalize (p + d) / (2 + d) * ((p₁ + d) / (2.4 + d)) = R4 at *
  generalize (p - d) / (2 - d) * ((p₁ - d) / (2.4 - d)) = R3 at *
  generalize 1 / ((2 - d) * (p - d) * (p₁ - d)) = X3 at *
  generalize 1 / ((2 + d) * (p + d) * (p₁ + d)) = X4 at *
  have t1 := mul_nonneg (sub_nonneg.2 R1) h
  have t2 := mul_nonneg (sub_nonneg.2 R) (mul_pos hu0 P3).le
  have t3 := mul_nonneg (sub_nonneg.2 hu) (mul_nonneg (by linarith : 0 ≤ R3) P3.le)
  have t4 := mul_nonneg (sub_nonneg.2 hv) (mul_nonneg (by linarith : 0 ≤ R4) P4.le)
  nlinarith

/-- `𝒱 ≥ -0.07/9.6` -/
lemma V_ge (u v d p₁ p : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 5 / 6) (hp : 2 ≤ p) (hp1 : 2.4 < p₁)
    (hu0 : 0 < u) (huv : v - u ≤ 0.1328) :
    -(0.14 / 9.6) ≤
      u * (1 / ((2 - d) * (p - d) * (p₁ - d))) - v * (1 / ((2 + d) * (p + d) * (p₁ + d))) := by
  have q1 : 0 < 2 - d := by linarith
  have q2 : 0 < p - d := by linarith
  have q3 : 0 < p₁ - d := by linarith
  have R : 1 / ((2 + d) * (p + d) * (p₁ + d)) ≤ 1 / ((2 - d) * (p - d) * (p₁ - d)) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr <;> linarith
  have R1 : 1 / ((2 + d) * (p + d) * (p₁ + d)) ≤ 1 / 9.6 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (9.6 : ℝ) = 2 * 2 * 2.4 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have P4 : 0 < 1 / ((2 + d) * (p + d) * (p₁ + d)) := by
    have : 0 < p₁ + d := by linarith
    positivity
  generalize 1 / ((2 - d) * (p - d) * (p₁ - d)) = X3 at *
  generalize 1 / ((2 + d) * (p + d) * (p₁ + d)) = X4 at *
  have t1 := mul_nonneg hu0.le (sub_nonneg.2 R)
  have t2 := mul_nonneg (sub_nonneg.2 huv) P4.le
  norm_num at R1 ⊢
  nlinarith

/-- one face takes away less than `0.96 (1 + b₀/4) = 0.24 b²` -/
lemma face_pos (α y j k w b dy dj p₁ p : ℝ) (ha : 0.97499 < α) (ha1 : α < 0.974991)
    (h1 : 0 ≤ dy) (h2 : 0 ≤ dj) (h3 : dy ≤ 0.0664) (h4 : dj ≤ 0.0664)
    (hp : 2 ≤ p) (hpp : p ≤ p₁) (hp0 : 2.4 < p₁) (hp1 : p₁ < 2.47)
    (hj : 2 ≤ j) (hd : j ≤ y) (hk : 2 ≤ k) (hw : 2 ≤ w) (hb : 2 ≤ b)
    (hy8 : y ^ 2 ≤ 8) (hk8 : k ^ 2 ≤ 8) (hw8 : w ^ 2 ≤ 8) (hb8 : b ^ 2 ≤ 8) :
    -(0.24 * b ^ 2) ≤ FQ α y j k w b dy dj p₁ p := by
  have hy : y ≤ 2.8285 := by nlinarith
  have hd0 : 0 ≤ y - j := by linarith
  have hd1 : y - j ≤ 5 / 6 := by linarith
  have hb2 : 4 ≤ b ^ 2 := by nlinarith
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have hw2 : 4 ≤ w ^ 2 := by nlinarith
  have F := face_s α y j k w b (dy + dj) p₁ p ha ha1 (by linarith) (by linarith) hp hpp hp1
    hj hd hk hw hb hk8 hw8
  have VL := V_le (α + (dy - dj)) (α - (dy - dj)) (y - j) p₁ p hd0 hd1 hp hp0 (by linarith)
    (by linarith) (by linarith)
  have VG := V_ge (α + (dy - dj)) (α - (dy - dj)) (y - j) p₁ p hd0 hd1 hp hp0 (by linarith)
    (by linarith)
  have A1 := AA_le (y - j) hd0
  have AB := AB_lt (y - j) hd0 hd1
  have DU : D2 y j k w b ≤ 18 := by
    unfold D2
    nlinarith [mul_nonneg (by linarith : 0 ≤ j) (by linarith : 0 ≤ 4 - (k ^ 2 - w ^ 2)),
      mul_nonneg hd0 (by linarith : 0 ≤ 4 - (k ^ 2 - b ^ 2)),
      mul_nonneg hd0 (by nlinarith : 0 ≤ 8 - y * j)]
  have DL : -D2 y j k w b ≤ b ^ 2 / 2 * (5.7 - 4 * (y - j) - (y - j) ^ 2) := by
    have t1 : -D2 y j k w b ≤ 4 * j + (y - j) * (b ^ 2 - 4) - (y - j) * (y * j) := by
      unfold D2
      nlinarith [mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ k ^ 2 - 4),
        mul_nonneg (by linarith : 0 ≤ j) (by linarith : 0 ≤ 8 - w ^ 2)]
    have t2 : (y - j) * (2 * (2 + (y - j))) ≤ (y - j) * (y * j) := by
      apply mul_le_mul_of_nonneg_left _ hd0
      nlinarith
    have t3 : 0 ≤ (b ^ 2 - 4) * (5.7 - 6 * (y - j) - (y - j) ^ 2) := by
      apply mul_nonneg (by linarith)
      nlinarith
    nlinarith
  have e : FQ α y j k w b dy dj p₁ p =
      ((α - (dy + dj)) * S2 y j k w b * (1 / ((y + j - 2) * (y + j - p) * (y + j - p₁)))
       - (3 * α - (dy + dj)) * S2 y j k w b * (1 / ((y + j + 2) * (y + j + p) * (y + j + p₁)))) / 4
      + D2 y j k w b * ((α + (dy - dj)) * (1 / ((2 - (y - j)) * (p - (y - j)) * (p₁ - (y - j))))
        - (α - (dy - dj)) * (1 / ((2 + (y - j)) * (p + (y - j)) * (p₁ + (y - j))))) / 4 := by
    unfold FQ; ring
  rw [e]
  generalize (α + (dy - dj)) * (1 / ((2 - (y - j)) * (p - (y - j)) * (p₁ - (y - j))))
        - (α - (dy - dj)) * (1 / ((2 + (y - j)) * (p + (y - j)) * (p₁ + (y - j)))) = V at *
  have hm : 0 ≤ 5.7 - 4 * (y - j) - (y - j) ^ 2 := by nlinarith
  have hb0 : 0 ≤ b ^ 2 := by linarith
  generalize 5.7 - 4 * (y - j) - (y - j) ^ 2 = M at *
  generalize AA (y - j) = A at *
  generalize BB (y - j) = B at *
  generalize D2 y j k w b = D at *
  generalize b ^ 2 = β at *
  have goal2 : -(0.24 * β) + β / 4 * A ≤ D * V / 4 := by
    rcases le_total 0 V with hV | hV
    · have VL := VL hV
      have s1 : -D * V ≤ β / 2 * M * V :=
        mul_le_mul_of_nonneg_right DL hV
      have s2 := mul_le_mul_of_nonneg_left (by linarith : V ≤ 2 * B)
        (mul_nonneg (by linarith) hm : 0 ≤ β / 2 * M)
      have s3 := mul_le_mul_of_nonneg_left AB.le (by linarith : 0 ≤ β / 4)
      linarith
    · have s1 : 18 * V ≤ D * V := mul_le_mul_of_nonpos_right DU hV
      have s3 := mul_le_mul_of_nonneg_left A1 (by linarith : 0 ≤ β / 4)
      norm_num at VG s3 ⊢
      linarith
  linarith

lemma FQ_swap (α y j k w b dy dj p₁ p : ℝ) :
    FQ α y j k w b dy dj p₁ p = FQ α j y w k b dj dy p₁ p := by
  have e1 : S2 y j k w b = S2 j y w k b := by unfold S2; ring
  have e2 : D2 y j k w b = -D2 j y w k b := by unfold D2; ring
  unfold FQ
  rw [e1, e2, add_comm y j, add_comm dy dj, ← neg_sub j y, ← neg_sub dj dy]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

lemma face_bound (α y j k w b dy dj p₁ p : ℝ) (ha : 0.97499 < α) (ha1 : α < 0.974991)
    (h1 : 0 ≤ dy) (h2 : 0 ≤ dj) (h3 : dy ≤ 0.0664) (h4 : dj ≤ 0.0664)
    (hp : 2 ≤ p) (hpp : p ≤ p₁) (hp0 : 2.4 < p₁) (hp1 : p₁ < 2.47)
    (hy : 2 ≤ y) (hj : 2 ≤ j) (hk : 2 ≤ k) (hw : 2 ≤ w) (hb : 2 ≤ b)
    (hy8 : y ^ 2 ≤ 8) (hj8 : j ^ 2 ≤ 8) (hk8 : k ^ 2 ≤ 8) (hw8 : w ^ 2 ≤ 8) (hb8 : b ^ 2 ≤ 8) :
    -(0.24 * b ^ 2) ≤ FQ α y j k w b dy dj p₁ p := by
  rcases le_total j y with h | h
  · exact face_pos α y j k w b dy dj p₁ p ha ha1 h1 h2 h3 h4 hp hpp hp0 hp1 hj h hk hw hb
      hy8 hk8 hw8 hb8
  · rw [FQ_swap]
    exact face_pos α j y w k b dj dy p₁ p ha ha1 h2 h1 h4 h3 hp hpp hp0 hp1 hy h hw hk hb
      hj8 hw8 hk8 hb8

/-- the first two terms of (quotient) -/
lemma first_terms (α f₁ f₂ X Y b p₁ p : ℝ) (hc : Cst α f₁ f₂) (hp : 2 ≤ p) (hp1 : 2.4 < p₁)
    (hb : 4 ≤ b ^ 2) (hX : X ^ 2 ≤ 16) (hY : Y ^ 2 ≤ 16) :
    0.48 * b ^ 2 ≤ (2 + p + p₁) * (b ^ 2 / 12 + f₁ / 4 - f₂ / 8 * (10 / 13 + 13 / 10))
      - (f₁ / 4 * (X * Y) + f₂ / 8 * (10 / 13 * X ^ 2 + 13 / 10 * Y ^ 2)) * (1 / (2 * p₁ * p)) := by
  obtain ⟨-, -, f0, f1, g0, g1⟩ := hc
  have hXY : X * Y ≤ 16 := by nlinarith [sq_nonneg (X - Y)]
  have B : f₁ / 4 * (X * Y) + f₂ / 8 * (10 / 13 * X ^ 2 + 13 / 10 * Y ^ 2) ≤ 1.68 := by
    have t1 := mul_le_mul_of_nonneg_left hXY (by linarith : 0 ≤ f₁ / 4)
    have t2 := mul_le_mul_of_nonneg_left
      (by linarith : 10 / 13 * X ^ 2 + 13 / 10 * Y ^ 2 ≤ 10 / 13 * 16 + 13 / 10 * 16)
      (by linarith : 0 ≤ f₂ / 8)
    norm_num at *
    linarith
  have P : 1 / (2 * p₁ * p) ≤ 1 / 9.6 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have P0 : 0 < 1 / (2 * p₁ * p) := by positivity
  have T1 : (f₁ / 4 * (X * Y) + f₂ / 8 * (10 / 13 * X ^ 2 + 13 / 10 * Y ^ 2))
      * (1 / (2 * p₁ * p)) ≤ 1.68 * (1 / 9.6) :=
    (mul_le_mul_of_nonneg_right B P0.le).trans (mul_le_mul_of_nonneg_left P (by norm_num))
  have L : b ^ 2 / 12 - 0.0052 ≤ b ^ 2 / 12 + f₁ / 4 - f₂ / 8 * (10 / 13 + 13 / 10) := by
    norm_num at *
    linarith
  have T2 := mul_le_mul (by linarith : 6.4 ≤ 2 + p + p₁) L (by linarith) (by linarith)
  norm_num at *
  linarith

/-- The same terms with the constants of the paper, for its two values `p₁ = 2.422, 2.464`. -/
lemma first_terms_printed (α f₁ f₂ X Y b p₁ p : ℝ) (hc : Cst α f₁ f₂) (hp : 2 ≤ p) (hp1 : 2.422 ≤ p₁)
    (hb : 4 ≤ b ^ 2) (hX : X ^ 2 ≤ 16) (hY : Y ^ 2 ≤ 16) :
    1.93 + 0.53 * (b ^ 2 - 4) ≤ (2 + p + p₁) * (b ^ 2 / 12 + f₁ / 4 - f₂ / 8 * (10 / 13 + 13 / 10))
      - (f₁ / 4 * (X * Y) + f₂ / 8 * (10 / 13 * X ^ 2 + 13 / 10 * Y ^ 2)) * (1 / (2 * p₁ * p)) := by
  obtain ⟨-, -, f0, f1, g0, g1⟩ := hc
  have hXY : X * Y ≤ 16 := by nlinarith [sq_nonneg (X - Y)]
  have B : f₁ / 4 * (X * Y) + f₂ / 8 * (10 / 13 * X ^ 2 + 13 / 10 * Y ^ 2) ≤ 1.68 := by
    have t1 := mul_le_mul_of_nonneg_left hXY (by linarith : 0 ≤ f₁ / 4)
    have t2 := mul_le_mul_of_nonneg_left
      (by linarith : 10 / 13 * X ^ 2 + 13 / 10 * Y ^ 2 ≤ 10 / 13 * 16 + 13 / 10 * 16)
      (by linarith : 0 ≤ f₂ / 8)
    norm_num at *
    linarith
  have P : 1 / (2 * p₁ * p) ≤ 1 / 9.688 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have P0 : 0 < 1 / (2 * p₁ * p) := by positivity
  have T1 : (f₁ / 4 * (X * Y) + f₂ / 8 * (10 / 13 * X ^ 2 + 13 / 10 * Y ^ 2))
      * (1 / (2 * p₁ * p)) ≤ 1.68 * (1 / 9.688) :=
    (mul_le_mul_of_nonneg_right B P0.le).trans (mul_le_mul_of_nonneg_left P (by norm_num))
  have L : b ^ 2 / 12 - 0.0051 ≤ b ^ 2 / 12 + f₁ / 4 - f₂ / 8 * (10 / 13 + 13 / 10) := by
    norm_num at *
    linarith
  have T2 := mul_le_mul (by linarith : 6.422 ≤ 2 + p + p₁) L (by linarith) (by linarith)
  norm_num at *
  linarith

lemma sq_diff (y j : ℝ) (hy : 2 ≤ y) (hj : 2 ≤ j) (hy8 : y ^ 2 ≤ 8) (hj8 : j ^ 2 ≤ 8) :
    (y ^ 2 - j ^ 2) ^ 2 ≤ 16 := by
  have : 4 ≤ y ^ 2 := by nlinarith
  have : 4 ≤ j ^ 2 := by nlinarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ 4 - (y ^ 2 - j ^ 2)) (by linarith : 0 ≤ 4 + (y ^ 2 - j ^ 2))]

end ChordAux

open ChordAux in
theorem chord : Chord := by
  intro α f₁ f₂ hc p₁ x p q a b z dx dq da dz hp0 hp1 hp hpp hx hq ha hb hz hx8 hq8 ha8 hb8 hz8
    x0 q0 a0 z0 x1 q1 a1 z1
  have lt (y : ℝ) (h : y ^ 2 ≤ 8) : y < 3 := by nlinarith
  have hx3 := lt x hx8
  have hq3 := lt q hq8
  have ha3 := lt a ha8
  have hz3 := lt z hz8
  have Q := quotient α f₁ f₂ (10/13) (13/10) p₁ x p q a b z dx dq da dz hp hpp
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have F1 := face_bound α x q z a b dx dq p₁ p hc.a0 hc.a1 x0 q0 x1 q1 hp hpp hp0 hp1
    hx hq hz ha hb hx8 hq8 hz8 ha8 hb8
  have F2 := face_bound α z a x q b dz da p₁ p hc.a0 hc.a1 z0 a0 z1 a1 hp hpp hp0 hp1
    hz ha hx hq hb hz8 ha8 hx8 hq8 hb8
  have T := first_terms α f₁ f₂ (x^2-q^2) (z^2-a^2) b p₁ p hc hp hp0 (by nlinarith)
    (sq_diff x q hx hq hx8 hq8) (sq_diff z a hz ha hz8 ha8)
  have K := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hpp))
    (by linarith : 0 ≤ p₁ - 2)) (by linarith : 0 ≤
        ((2 + p + p₁) * (b ^ 2 / 12 + f₁ / 4 - f₂ / 8 * (10/13 + 13/10))
          - (f₁ / 4 * ((x^2-q^2)*(z^2-a^2))
              + f₂ / 8 * (10/13 * (x^2-q^2)^2 + 13/10 * (z^2-a^2)^2)) * (1 / (2 * p₁ * p))
          + FQ α x q z a b dx dq p₁ p + FQ α z a x q b dz da p₁ p))
  linarith

end VolSpoke
end KeplerHand
