module

public import KeplerHand.Contracts.Graph
public import KeplerHand.Contracts.Ch5
public import KeplerHand.Ch8A.Sum
public import KeplerHand.Contracts.Ch4A

/-! Section 22, "Drawings of the exceptional triangulations", compared with the face lists.

A drawing is entered as the list of its line segments, in the order of the TeX source. A drawing
that is cut into disks or rings by its heavy circuits is entered piece by piece. The faces of a
piece are the triangles all of whose sides are drawn in it (`tris`). The theorems say that the
faces of the pieces together are the face lists used in the proof. -/

@[expose] public section

open Finset
namespace KeplerHand.Drawings

/-- the triangles whose three sides are segments of the drawing `E` -/
def tris (E : List (Fin 13 × Fin 13)) : Finset (Finset (Fin 13)) :=
  (univ.powersetCard 3).filter fun f =>
    ∀ a ∈ f, ∀ b ∈ f, a ≠ b → (a, b) ∈ E ∨ (b, a) ∈ E

/-- the closed polygon through the listed points -/
def cyc (l : List (Fin 13)) : List (Fin 13 × Fin 13) := l.zip (l.rotate 1)
/-- the path through the listed points -/
def path (l : List (Fin 13)) : List (Fin 13 × Fin 13) := l.zip l.tail
/-- all listed points joined to `v` -/
def star (v : Fin 13) (l : List (Fin 13)) : List (Fin 13 × Fin 13) := l.map (v, ·)

/-! ### Figure "split": the split icosahedron -/

/-- outer hexagon `X, C₁, B₁, E₁, B₂, C₂` -/
def splitR : List (Fin 13) := [2, 3, 5, 11, 6, 4]
/-- inner pentagon `A₂, B₃, D₁, D₂, B₄` -/
def splitS : List (Fin 13) := [1, 7, 9, 10, 8]
/-- the bridges `R_i S_j`, in the order of the source -/
def splitBridges : List (Fin 13 × Fin 13) :=
  ([(0,0),(1,0),(1,1),(2,1),(2,2),(3,2),(3,3),(4,3),(4,4),(5,4),(5,0)] : List (ℕ × ℕ)).map
    fun q => (splitR.getD q.1 0, splitS.getD q.2 0)
/-- "Join the omitted `A₁` to the outer hexagon." -/
def splitOuter := tris (cyc splitR ++ star 0 splitR)
/-- between the hexagon and the pentagon -/
def splitMiddle := tris (cyc splitR ++ cyc splitS ++ splitBridges)
/-- the pentagon with the center `E₂` -/
def splitInner := tris (cyc splitS ++ star 12 splitS)

theorem split_drawing : splitOuter ∪ splitMiddle ∪ splitInner = splitFaces := by decide +kernel
/-- six, eleven and five faces -/
theorem split_counts : splitOuter.card = 6 ∧ splitMiddle.card = 11 ∧ splitInner.card = 5 ∧
    splitFaces.card = 22 := by decide +kernel

inductive Let | A | B | C | D | E | X deriving DecidableEq
/-- the letter of a vertex, "omitting subscripts" -/
def letter : Fin 13 → Let := ![.A, .A, .X, .C, .C, .B, .B, .B, .B, .D, .D, .E, .E]
/-- the number of faces of `F` with the letters `x, y, z` -/
def num (F : Finset (Finset (Fin 13))) (x y z : Let) : ℕ :=
  (F.filter fun f => f.val.map letter = {x, y, z}).card

/-- "Its six faces are two each of `ACX, ABC, ABE`." -/
theorem split_outer_faces : num splitOuter .A .C .X = 2 ∧ num splitOuter .A .B .C = 2 ∧
    num splitOuter .A .B .E = 2 := by decide +kernel
/-- "The inner pentagon contributes two `BDE`, two `ABE` and one `DDE`." -/
theorem split_inner_faces : num splitInner .B .D .E = 2 ∧ num splitInner .A .B .E = 2 ∧
    num splitInner .D .D .E = 1 := by decide +kernel
/-- "The eleven triangles between them give the remaining faces." -/
theorem split_middle_faces : num splitMiddle .A .C .X = 2 ∧ num splitMiddle .A .B .C = 2 ∧
    num splitMiddle .B .B .C = 2 ∧ num splitMiddle .B .D .E = 2 ∧ num splitMiddle .B .B .D = 2 ∧
    num splitMiddle .D .D .E = 1 := by decide +kernel
/-- "`A₂C₁` separates `A₂C₁X` and `A₂C₁B₃`." -/
theorem split_A2C1 : splitFaces.filter (({1, 3} : Finset (Fin 13)) ⊆ ·) = {{1, 3, 2}, {1, 3, 7}} := by
  decide +kernel
/-- "The third letters are `X, B` on the two sides of every `AC` edge." -/
theorem split_AC : ∀ a c, letter a = .A → letter c = .C → (∃ f ∈ splitFaces, a ∈ f ∧ c ∈ f) →
    ((splitFaces.filter fun f => a ∈ f ∧ c ∈ f).biUnion fun f => (f.erase a).erase c).val.map letter
      = {.X, .B} := by decide +kernel

/-! ### Figure "rings": the three ring graphs -/

def R (i : ℕ) : Fin 13 := [1, 2, 3, 4, 5, 6].getD i 0
def S (i : ℕ) : Fin 13 := [7, 8, 9, 10, 11, 12].getD i 0
def ringR := (List.range 6).map R
def ringS := (List.range 6).map S
/-- the bridges of the macro `\ringpic`: `R_iS_i`, then `0/5, 0/1, 3/2, 4/3, 5/4` and the one
bridge given by the third argument -/
def ringBridges (extra : ℕ × ℕ) : List (Fin 13 × Fin 13) :=
  ((List.range 6).map (fun i => (i, i)) ++ [(0,5),(0,1),(3,2),(4,3),(5,4),extra]).map
    fun q => (R q.1, S q.2)
/-- a ring drawing: the omitted `A` joined to the outer ring, the bridges, the diagonals in `S` -/
def ring (extra : ℕ × ℕ) (diags : List (Fin 13 × Fin 13)) : Finset (Finset (Fin 13)) :=
  tris (cyc ringR ++ star 0 ringR) ∪ tris (cyc ringR ++ cyc ringS ++ ringBridges extra) ∪
    tris (cyc ringS ++ diags)

/-- "Fan, `x = 1`" -/
theorem fan_drawing : ring (2, 1) (path [S 2, S 0, S 3] ++ path [S 0, S 4]) = ringFanFaces := by
  decide +kernel
/-- "Opposite ears, `x = 1`" -/
theorem ears1_drawing : ring (2, 1) (path [S 2, S 0, S 3, S 5]) = ringEars1Faces := by
  decide +kernel
/-- "Opposite ears, `x = 2`" -/
theorem ears2_drawing : ring (1, 2) (path [S 1, S 3, S 0, S 4]) = ringEars2Faces := by
  decide +kernel

open Hex in
/-- the shades of the vertices: `A`, then the outer ring, then the inner ring -/
theorem ring_labels :
    labFan = ![.H,  .M, .X, .M, .H, .H, .H,  .H, .H, .H, .H, .M, .X] ∧
    labEars1 = ![.H,  .H, .M, .H, .H, .M, .H,  .H, .H, .H, .H, .X, .M] ∧
    labEars2 = ![.H,  .H, .M, .X, .M, .H, .H,  .H, .H, .H, .H, .H, .M] := ⟨rfl, rfl, rfl⟩

/-! ### Figure "paths": the two graphs with four units of excess -/

/-- the hexagon `S₀, …, S₅` along which the graphs are cut -/
def T (i : ℕ) : Fin 13 := [4, 5, 6, 7, 8, 9].getD i 0
def hexagon := cyc ((List.range 6).map T)
/-- "Common disk", with `P = 0, Q = 1, X = 2, Y = 3` -/
def commonDisk := tris (hexagon ++
  path [T 5, 0, T 1, 2, T 2, 1, T 4, 3, T 5] ++ path [T 0, 0] ++ path [1, T 3] ++
  cyc [0, 2, 1, 3] ++ path [0, 1])
/-- "Path with `v = 2`", with `D = 10, M = 11, E = 12` -/
def path2 := tris (hexagon ++
  path [T 0, 10, T 1] ++ path [10, T 2, 11, T 3, 12, T 4] ++ path [12, T 5] ++ path [12, T 0, 11] ++
  path [10, 11, 12])
/-- "Path with `v = 3`" -/
def path3 := tris (hexagon ++
  path [T 0, 10, T 1] ++ path [T 2, 10, T 3, 12, T 4] ++ path [12, T 5] ++ path [12, T 0, 11, T 3] ++
  path [10, 11, 12])

/-- "Pair the common disk with either path on the other side of `S₀, …, S₅`." -/
theorem path2_drawing : commonDisk ∪ path2 = hex2Faces := by decide +kernel
theorem path3_drawing : commonDisk ∪ path3 = hex3Faces := by decide +kernel
theorem disk_counts : commonDisk.card = 12 ∧ path2.card = 10 ∧ path3.card = 10 := by
  decide +kernel

/-! ### The degree-three insertion -/

/-- "Add a vertex inside `PQY` and join it to all three corners." The new vertex takes the free
label `11` of `M`, which is removed from the other disk. -/
def insertedDisk := tris (hexagon ++
  path [T 5, 0, T 1, 2, T 2, 1, T 4, 3, T 5] ++ path [T 0, 0] ++ path [1, T 3] ++
  cyc [0, 2, 1, 3] ++ path [0, 1] ++ star 11 [0, 1, 3]) \ {{0, 1, 3}}
/-- "In the opposite disk use `v = 3` with `M` removed and `D` joined to `E`." -/
def oppositeDisk := tris (hexagon ++
  path [T 0, 10, T 1] ++ path [T 2, 10, T 3, 12, T 4] ++ path [12, T 5] ++ path [12, T 0] ++
  path [10, 12])
/-- the disk with the new vertex: `PQY` is replaced by its three parts -/
theorem inserted_eq : insertedDisk = commonDisk \ {{0, 1, 3}} ∪ {{0, 1, 11}, {0, 3, 11}, {1, 3, 11}} := by
  decide +kernel
/-- "The new faces are `DES₀, DES₃`." -/
theorem opposite_new : oppositeDisk \ path3 = {{10, 12, T 0}, {10, 12, T 3}} ∧
    path3 \ oppositeDisk = path3.filter (11 ∈ ·) := by decide +kernel

/-- "the pair": the two disks put together, twenty-two faces on thirteen vertices -/
def pair : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 1, 11}, {0, 2, 5}, {0, 3, 9}, {0, 3, 11}, {0, 4, 5}, {0, 4, 9}, {1, 2, 6}, {1,
   3, 8}, {1, 3, 11}, {1, 6, 7}, {1, 7, 8}, {2, 5, 6}, {3, 8, 9}, {4, 5, 10}, {4, 9, 12}, {4, 10,
   12}, {5, 6, 10}, {6, 7, 10}, {7, 8, 12}, {7, 10, 12}, {8, 9, 12}}
theorem pair_drawing : insertedDisk ∪ oppositeDisk = pair := by decide +kernel
def degIn (F : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ := (F.filter (v ∈ ·)).card
/-- `P` and `Q` have degree seven, the new vertex has degree three. -/
theorem pair_degrees : pair.card = 22 ∧ degIn pair 0 = 7 ∧ degIn pair 1 = 7 ∧ degIn pair 11 = 3 := by
  decide +kernel
/-- all degrees; the excess is four -/
theorem pair_all : ∀ v, degIn pair v = (![7, 7, 4, 5, 5, 5, 5, 5, 5, 5, 5, 3, 5] : Fin 13 → ℕ) v := by
  decide +kernel
theorem pair_excess : ∑ v, (degIn pair v - 5) = 4 := by
  simp only [pair_all]; decide
/-- every edge lies in two of the faces -/
theorem pair_edges : ∀ a b : Fin 13, a < b →
    (pair.filter fun f => a ∈ f ∧ b ∈ f).card = 0 ∨ (pair.filter fun f => a ∈ f ∧ b ∈ f).card = 2 := by
  decide +kernel
/-- "This gives the pair excluded by the two-sevens estimate of Section 4." -/
theorem pair_excluded (h2 : NoTwoSevens) (p : Fin 13 → V3) (T : SphereTri 13) (hp : IsLocal p)
    (hT : IsHullTri p T) (hU : U p ≤ 0.26) : ¬ T.IsoTo pair := by
  rintro ⟨σ, hσ⟩
  have key : ∀ v, T.deg (σ v) = degIn pair v := by
    intro v
    have hi : Function.Injective (fun f : Finset (Fin 13) => f.image σ) :=
      Finset.image_injective σ.injective
    rw [SphereTri.deg, hσ, Finset.filter_image, Finset.card_image_of_injective _ hi, degIn]
    congr 1
    refine Finset.filter_congr fun f _ => ?_
    simp
  have := h2 p T hp hT hU (σ 0) (σ 1) (by rw [key]; exact pair_degrees.2.1)
    (by rw [key]; exact pair_degrees.2.2.1)
  exact absurd (σ.injective this) (by decide)

end KeplerHand.Drawings
