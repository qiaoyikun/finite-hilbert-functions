import FiniteHilbert.MinorReadout

/-! The six pairs and four triples. The first evaluation is always at infinity. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

def pairs : Fin 6 → Fin 2 → Fin 4 :=
  ![![0,1],![0,2],![0,3],![1,2],![1,3],![2,3] ]

def triples : Fin 4 → Fin 3 → Fin 4 :=
  ![![0,1,2],![0,1,3],![0,2,3],![1,2,3] ]

theorem complete_pairs : Complete pairs := by
  unfold Complete Function.Injective
  decide

theorem complete_triples : Complete triples := by
  unfold Complete Function.Injective
  decide

def two : Vec 2 := ![0,1]
def three : Vec 3 := ![0,1,-1]

theorem two_inj : Function.Injective two := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [two]

theorem three_inj : Function.Injective three := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [three]

end FiniteHilbert.Segre.Four.Probe
