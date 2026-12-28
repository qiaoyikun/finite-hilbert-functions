import FiniteHilbert.OrbitTable

/-! The presentation locus dimension and the vertex where it is attained. -/

open HilbertModality
namespace FiniteHilbert.Row
open Fixed

variable {H : HF}

def largest (r : Row H) : r.diagram.V :=
  match r with
  | .field | .f1 .. => (0 : Fin 1)
  | .f2 n _ hn _ | .f3 n hn => (⟨n-1,by omega⟩ : Fin n)
  | .f4zero t _ => Fin.last t
  | .f4one t _ => (Binary.ladder t).first.send (Fin.last t)
  | .f4long t .. => (Binary.triangle t).first.send (Fin.last 1)
  | .f5 .. => Fin.last 2
  | .f6 .. => Fixed.f6.enum 0
  | .f7short => Fixed.f7short.enum 0
  | .f7long .. => Fixed.f7long.enum 0
  | .f8a => Fixed.f8_1.enum 0
  | .f8b => Fixed.f8_2.enum 0
  | .f8c => Fixed.f8_3.enum 0
  | .f9zero | .f11a => pencils.enum 0
  | .f9tail .. => Fixed.f9tail.enum 0
  | .f10 m _ => (Ternary.layers m).first.send (body.enum 0)
  | .f11b => Fin.last 6
  | .f12 .. => Fixed.f12.enum 0

def locusDimension (r : Row H) : ℕ :=
  match r with
  | .field | .f1 .. => 0
  | .f2 n s .. => (n-1)*s + pairCount n
  | .f3 n .. => pairCount (n+1)-1
  | .f4zero t _ => 2*t
  | .f4one t _ => 2*(t+1)
  | .f4long t s .. => 2*(t+1)+s-1
  | .f5 s _ => s+2
  | .f6 s _ => s+3
  | .f7short => 7
  | .f7long s _ => s+5
  | .f8a => 3
  | .f8b => 6
  | .f8c => 9
  | .f9zero | .f11a => 8
  | .f9tail s _ => 2*(s+2)+4
  | .f10 m _ => 4*(m+3)
  | .f11b => 12
  | .f12 s _ => 2*s+7

theorem dimension_largest (r : Row H) : r.dimension r.largest = r.locusDimension := by
  cases r <;> try rfl
  · rename_i n s hn hs
    change (n-1)*s + pairCount n - pairCount (n-(n-1)) = _
    rw [show n-(n-1) = 1 by omega,show pairCount 1 = 0 from rfl,Nat.sub_zero]
    rfl
  · rename_i n hn
    change pairCount (n+1)-1 - pairCount (n-(n-1)) = _
    rw [show n-(n-1) = 1 by omega,show pairCount 1 = 0 from rfl,Nat.sub_zero]
    rfl
  · rename_i t ht
    change 2*(t+1) - ((Fin.last t).rev.val + 2) = 2*t
    simp [Fin.val_rev]
    omega
  · rename_i t ht
    simp only [dimension,largest,locusDimension,Binary.ladder,Binary.first_coords,
      if_true,Fin.val_last]
    omega
  · rename_i t s ht hs
    simp only [dimension,largest,locusDimension,Binary.triangle,Binary.first_coords,Fin.val_last]
    omega
  · rename_i m hm
    change 3*(m+2)+Ternary.layerLevel m ((Ternary.layers m).first.send (body.enum 0)) = 4*(m+3)
    rw [Ternary.layerLevel_first]
    change 3*(m+2)+(4+(m+2)) = _
    omega

end FiniteHilbert.Row
