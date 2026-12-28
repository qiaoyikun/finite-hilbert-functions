import FiniteHilbert.Listing
import FiniteHilbert.Grid

open HilbertModality
namespace FiniteHilbert.Calculator

/-!
# Executable class and cover lists for the rows of Theorem 1.1
-/

open Listing Fixed

def numbers (n first : ℕ) : Listing (Fin n) :=
  chain (fun i ↦ .inl (first+i.val)) (by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (Sum.inl.inj h)))

def increasing (n first : ℕ) : Listing (Fin n) :=
  chain (fun i ↦ .inl (first+(n-1-i.val))) (by
    intro i j h
    have := Sum.inl.inj h
    omega)

def named {n : ℕ} (f : Fin n → String) (h : ∀ i j, f i = f j → i = j) :
    Listing (Fin n) :=
  chain (fun i ↦ .inr (f i)) (fun i j he ↦ h i j (Sum.inr.inj he))

/-- Binary layers. The first displayed column is 2 for the ladder
and 1 for the triangular diagram. -/
def grid (j start : ℕ) : (m : ℕ) → Listing (Binary.rows j m).V
  | 0 => increasing (j+1) start
  | m+1 => prepend (Binary.joinRows j m) (increasing (j+1) start)
      (grid (j+1) start m) (fun _ ↦ rfl)

def bodyTable : Listing body.Vertex := small body (by decide)
def finalTable : Listing terminal.Vertex := small terminal (by decide)

/-- A six-element layer is attached at each step. -/
def tower : (m : ℕ) → Listing (Ternary.layers m).V
  | 0 => prepend Ternary.lastStep bodyTable finalTable (fun _ ↦ rfl)
  | m+1 => prepend (Ternary.layers m).first bodyTable (tower m) (fun _ ↦ rfl)

set_option maxHeartbeats 2000000 in
def listRow {H : HF} (r : Row H) : Listing r.diagram.V :=
  match r with
  | .field => named !["C"] (by decide)
  | .f1 .. => named !["T"] (by decide)
  | .f2 n .. => numbers n 0
  | .f3 n .. => numbers n 1
  | .f4zero t _ => increasing (t+1) 2
  | .f4one t _ => grid t 2 1
  | .f4long t .. => grid 1 1 t
  | .f5 s _ => if s = 1 then named !["3","21","111"] (by decide)
      else named !["0","1","z"] (by decide)
  | .f6 .. => small Fixed.f6 (by decide)
  | .f7short => small f7short (by decide)
  | .f7long .. => small f7long (by decide)
  | .f8a => small f8_1 (by decide)
  | .f8b => small f8_2 (by decide)
  | .f8c => small f8_3 (by decide)
  | .f9zero | .f11a => small pencils (by decide)
  | .f9tail .. => small f9tail (by decide)
  | .f10 m _ => tower m
  | .f11b => named !["E1,0","E1,1","E1,2","E1,3","E2,0","E2,1","E3"] (by decide)
  | .f12 .. => small Fixed.f12 (by decide)

end FiniteHilbert.Calculator
