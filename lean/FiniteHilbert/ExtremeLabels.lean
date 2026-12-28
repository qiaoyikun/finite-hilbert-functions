import FiniteHilbert.LocusFormula

/-! The two extremal dimensions can be queried without listing a diagram. -/

open HilbertModality
namespace FiniteHilbert
open Fixed

variable {H : HF}

namespace Row

def smallest (r : Row H) : r.diagram.V :=
  match r with
  | .field | .f1 .. => (0 : Fin 1)
  | .f2 n _ hn _ | .f3 n hn => (⟨0,by omega⟩ : Fin n)
  | .f4zero t _ => (0 : Fin (t+1))
  | .f4one t _ => (Binary.ladder t).bot
  | .f4long t .. => (Binary.triangle t).bot
  | .f5 .. => (0 : Fin 3)
  | .f6 .. => Fixed.f6.enum 4
  | .f7short => Fixed.f7short.enum 12
  | .f7long .. => Fixed.f7long.enum 13
  | .f8a => f8_1.enum 2
  | .f8b => f8_2.enum 5
  | .f8c => f8_3.enum 8
  | .f9zero | .f11a => pencils.enum 7
  | .f9tail .. => Fixed.f9tail.enum 17
  | .f10 m _ => (Ternary.layers m).bot
  | .f11b => (0 : Fin 7)
  | .f12 .. => Fixed.f12.enum 9

theorem smallest_bot (r : Row H) : IsBot r.smallest := by
  cases r with
  | field | f1 | f4zero | f5 | f11b => exact Fin.zero_le
  | f2 n _ _ _ | f3 n _ =>
    intro x
    exact Nat.zero_le (x : Fin n).val
  | f4one t _ => exact (Binary.ladder t).bottom
  | f4long t _ _ _ => exact (Binary.triangle t).bottom
  | f6 => exact f6_bottom
  | f7short => exact f7short_bottom
  | f7long => exact f7long_bottom
  | f8a => exact f8_1_bottom
  | f8b => exact f8_2_bottom
  | f8c => exact f8_3_bottom
  | f9zero | f11a => exact pencils_bottom
  | f9tail => exact f9tail_bottom
  | f10 m _ => exact (Ternary.layers m).bottom
  | f12 => exact f12_bottom

end Row

namespace Calculator

/-- The largest and smallest orbit, respectively. No enumeration of unbounded lists. -/
def extremeKeys (r : Row H) : Key × Key :=
  match r with
  | .f2 n .. => ((0,.inl (n-1)),(0,.inl 0))
  | .f3 n .. => ((0,.inl n),(0,.inl 1))
  | .f4zero t _ => ((0,.inl 2),(0,.inl (t+2)))
  | .f4one t _ => ((0,.inl 2),(1,.inl (t+3)))
  | .f4long t .. => ((0,.inl 1),(t,.inl (t+2)))
  | .f10 m _ => ((0,.inr "22"),(m+1,.inr "00-"))
  | r => ((listRow r).name r.largest,(listRow r).name r.smallest)

theorem grid_first (j a m : ℕ) :
    (grid j a m).name ((Binary.rows j m).first.send (Fin.last j)) = (0,.inl a) := by
  cases m <;> change (0,Sum.inl (a+(j+1-1-j))) = ((0,Sum.inl a) : Key) <;>
    simp

theorem grid_last (j a m : ℕ) :
    (grid j a m).name (Binary.rows j m).bot = (m,.inl (a+(j+m))) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    change Listing.next ((grid (j+1) a m).name (Binary.rows (j+1) m).bot) = _
    rw [ih,Listing.next]
    simp only [show j+1+m = j+(m+1) by omega]

theorem tower_first (m : ℕ) :
    (tower m).name ((Ternary.layers m).first.send (body.enum 0)) = (0,.inr "22") := by
  cases m <;> rfl

theorem tower_last (m : ℕ) :
    (tower m).name (Ternary.layers m).bot = (m+1,.inr "00-") := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Listing.next ((tower m).name (Ternary.layers m).bot) = _
    rw [ih]
    rfl

theorem extremeKeys_eq (r : Row H) :
    extremeKeys r = ((listRow r).name r.largest,(listRow r).name r.smallest) := by
  cases r <;> try rfl
  · rename_i n s hn hs
    change ((0,.inl (n-1)),(0,.inl 0)) = (((0,.inl (0+(n-1))),(0,.inl 0)) : Key × Key)
    simp
  · rename_i n hn
    change ((0,.inl n),(0,.inl 1)) = (((0,.inl (1+(n-1))),(0,.inl 1)) : Key × Key)
    rw [show 1+(n-1) = n by omega]
  · rename_i t ht
    change ((0,.inl 2),(0,.inl (t+2))) =
      (((0,.inl (2+(t+1-1-t))),(0,.inl (2+(t+1-1-0)))) : Key × Key)
    simp [Nat.add_comm]
  · rename_i t ht
    simp only [extremeKeys,listRow,Row.largest,Row.smallest,Binary.ladder,grid_first,grid_last]
    rw [show 2+(t+1) = t+3 by omega]
  · rename_i t s ht hs
    simp only [extremeKeys,listRow,Row.largest,Row.smallest,Binary.triangle,grid_first,grid_last]
    rw [show 1+(1+t) = t+2 by omega]
  simp only [extremeKeys,listRow,Row.largest,Row.smallest,tower_first,tower_last]

end Calculator
end FiniteHilbert
