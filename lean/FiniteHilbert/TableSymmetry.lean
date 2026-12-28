import FiniteHilbert.SymmetryProbes
import FiniteHilbert.Fixed

/-!
# All symmetries of the exceptional fixed tables
-/

noncomputable section
namespace FiniteHilbert.Symmetry
open Fixed

def six : Swaps f6 1 where
  mark := ![1]
  mate := ![2]
  diff := by decide
  options := by decide +kernel
  separate := by decide +kernel
  move s := ![0, (if s 0 then 2 else 1), (if s 0 then 1 else 2), 3, 4]
  marks := by decide +kernel
  undo := by decide +kernel
  add := by decide +kernel
  order := by decide +kernel

def sevenShort : Swaps f7short 1 where
  mark := ![1]
  mate := ![2]
  diff := by decide
  options := by decide +kernel
  separate := by decide +kernel
  move s := ![0, (if s 0 then 2 else 1), (if s 0 then 1 else 2), 3, (if s 0 then 5 else 4),
    (if s 0 then 4 else 5), 6, 7, (if s 0 then 9 else 8), (if s 0 then 8 else 9), 10, 11, 12]
  marks := by decide +kernel
  undo := by decide +kernel
  add := by decide +kernel
  order := by decide +kernel

def sevenLong : Swaps f7long 1 where
  mark := ![1]
  mate := ![2]
  diff := by decide
  options := by decide +kernel
  separate := by decide +kernel
  move s := ![0, (if s 0 then 2 else 1), (if s 0 then 1 else 2), 3, (if s 0 then 5 else 4),
    (if s 0 then 4 else 5), 6, 7, (if s 0 then 9 else 8), (if s 0 then 8 else 9), 10, 11, 12, 13]
  marks := by decide +kernel
  undo := by decide +kernel
  add := by decide +kernel
  order := by decide +kernel

def eight : Swaps f8_2 1 where
  mark := ![2]
  mate := ![3]
  diff := by decide
  options := by decide +kernel
  separate := by decide +kernel
  move s := ![0, 1, (if s 0 then 3 else 2), (if s 0 then 2 else 3), 4, 5]
  marks := by decide +kernel
  undo := by decide +kernel
  add := by decide +kernel
  order := by decide +kernel

def twelve : Swaps f12 3 where
  mark := ![1,3,6]
  mate := ![2,4,7]
  diff := by decide
  options := by decide +kernel
  separate := by decide +kernel
  move s := ![0, (if s 0 then 2 else 1), (if s 0 then 1 else 2), (if s 1 then 4 else 3), (if s 1 then 3 else 4),
    5, (if s 2 then 7 else 6), (if s 2 then 6 else 7), 8, 9]
  marks := by decide +kernel
  undo := by decide +kernel
  add := by decide +kernel
  order := by decide +kernel

end FiniteHilbert.Symmetry
