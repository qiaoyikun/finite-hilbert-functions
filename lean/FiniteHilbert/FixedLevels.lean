import FiniteHilbert.Fixed

/-!
# Numerical data for the fixed orders

Ranks and orbit dimensions use the same indexing as the vertex
lists. They can be evaluated without loading the proofs for the
individual families.
-/

namespace FiniteHilbert

def ScalarTail.Four.level : Fin 5 → ℕ := ![3,2,2,1,0]

def Seven.shortLevel : Fin 13 → ℕ := ![5,4,4,4,3,3,3,3,2,2,2,1,0]
def Seven.longLevel : Fin 14 → ℕ := ![5,4,4,4,3,3,3,3,2,2,2,2,1,0]

def Eight.level3 : Fin 3 → ℕ := ![2,1,0]
def Eight.level4 : Fin 6 → ℕ := ![4,3,2,2,1,0]
def Eight.level5 : Fin 9 → ℕ := ![6,5,4,4,3,3,2,1,0]

def Fixed.f9rank : Fin 18 → ℕ := ![6,5,5,5,4,4,4,4,4,3,3,3,3,2,2,2,1,0]

def Ternary.ordinaryRank : Fin 6 → ℕ := ![4,3,2,2,1,0]
def Ternary.terminalRank : Fin 10 → ℕ := ![5,4,4,3,3,2,2,1,1,0]

def Twelve.level : Fin 10 → ℕ := ![6,5,5,4,4,3,2,2,1,0]
def Twelve.pairDimension : Fin 10 → ℕ := ![7,6,6,5,5,4,3,3,2,0]

def Pencils.dimensions : Fin 8 → ℕ := ![8,7,6,6,5,4,4,3]

def Eleven.values : Fin 7 → ℕ := ![5,7,8,9,10,11,12]

end FiniteHilbert
