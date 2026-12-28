import FiniteHilbert.FixedRanks
import FiniteHilbert.Calculator
import FiniteHilbert.DimensionData

/-!
# Orbit dimensions in the finite rows

The formula is evaluated on the diagram vertex itself before its name
is rendered. Both tables thus use exactly the same enumeration.
-/

open HilbertModality
namespace FiniteHilbert

namespace Row
variable {H : HF}

def pairCount (n : ℕ) := n*(n-1)/2

theorem pairCount_eq (n : ℕ) : pairCount n = n.choose 2 := (Nat.choose_two_right n).symm

def dimension (r : Row H) : r.diagram.V → ℕ :=
  match r with
  | .field | .f1 .. => fun _ ↦ 0
  | .f2 n s .. => fun i : Fin n ↦ (n-1)*s + pairCount n - pairCount (n-i.val)
  | .f3 n .. => fun i : Fin n ↦ pairCount (n+1) - 1 - pairCount (n-i.val)
  | .f4zero t _ => fun i : Fin (t+1) ↦ 2*(t+1) - (i.rev.val+2)
  | .f4one t _ => fun v ↦
      let x := Binary.coords t 1 v
      2*(t+1) + (if x.1 = t then 2 else 1) - (x.2+1)
  | .f4long t s .. => fun v ↦
      let x := Binary.coords 1 t v
      2*(t+1)+s+1 - (x.1+x.2)
  | .f5 s _ => fun i : Fin 3 ↦ s+i.val
  | .f6 s _ => fun i : Fixed.f6.Vertex ↦ s+ScalarTail.Four.level i.idx
  | .f7short => fun i : Fixed.f7short.Vertex ↦ 2+Seven.shortLevel i.idx
  | .f7long s _ => fun i : Fixed.f7long.Vertex ↦ s+Seven.longLevel i.idx
  | .f8a => fun i : Fixed.f8_1.Vertex ↦ 1+Eight.level3 i.idx
  | .f8b => fun i : Fixed.f8_2.Vertex ↦ 2+Eight.level4 i.idx
  | .f8c => fun i : Fixed.f8_3.Vertex ↦ 3+Eight.level5 i.idx
  | .f9zero | .f11a => fun i : Fixed.pencils.Vertex ↦ Pencils.dimensions i.idx
  | .f9tail s _ => fun i : Fixed.f9tail.Vertex ↦ 2*(s+1)+Fixed.f9rank i.idx
  | .f10 m _ => fun v ↦ 3*(m+2)+Ternary.layerLevel m v
  | .f11b => Eleven.values
  | .f12 s _ => fun i : Fixed.f12.Vertex ↦ 2*s+Twelve.pairDimension i.idx

end Row

namespace Calculator

abbrev OrbitTable := List (String × Dimensions)

def orbitTable {H : HF} (r : Row H) : OrbitTable :=
  (listRow r).vertices.map fun v ↦
    (render (style r) ((listRow r).name v),dimensionData H (r.dimension v))

abbrev Drops := List ((String × String) × ℕ)

def arrowDrops {H : HF} (r : Row H) : Drops :=
  let L := listRow r
  let showName := fun v ↦ render (style r) (L.name v)
  L.vertices.flatMap fun v ↦
    (L.children v).map fun w ↦ ((showName v,showName w),r.dimension v - r.dimension w)

def dimensions? (H : HF) : Option (OrbitTable × Drops) :=
  (row? H).map fun r ↦ (orbitTable r,arrowDrops r)

end Calculator
end FiniteHilbert
