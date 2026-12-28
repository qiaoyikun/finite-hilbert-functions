import FiniteHilbert.MinorRootReadout

/-! The singular branch of the decision rule. Index 0 denotes D, index i+1 denotes E_i. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {R : Type} [CommRing R]
variable [DecidableEq R]

def chooseSingular (r₂ r₃ q c : ℕ) : Fin 9 :=
  if r₃ = 3 then 0 else
  if r₃ = 0 then
    if r₂ = 3 then 6 else if q = 2 then 7 else 8
  else
    if c = 2 then 1 else if c = 1 then (if r₂ = 3 then 2 else 3)
    else if r₂ = 3 then 4 else 5

def singular (A B : Gram R) :=
  chooseSingular (measure (quadratic A B)) (measure (cubic A B))
    (quadraticRank A B) (cubicRank A B)

theorem sing_table (i : Fin 8) (q c : ℕ)
    (hc : i.val < 5 → c = typeThree i)
    (hq : 6 ≤ i.val → q = if i = 6 then 2 else 1) :
    chooseSingular (fixedRanks (ternaryIndex i)).1 (fixedRanks (ternaryIndex i)).2 q c = i.succ := by
  fin_cases i <;> first
    | rfl
    | (rw [hc (by decide)]; rfl)
    | (rw [hq (by decide)]; rfl)

theorem singular_correct (φ : R →+* ℂ) (hφ : Function.Injective φ)
    {A B : Gram R} {j : Fin 9} (ha : law (systemOf φ A B) ∈ orbit (fixed (sing j))) :
    singular A B = j := by
  have hw := fixed_width ha
  have h₂ : width (systemOf φ A B) 2 = (fixedRanks (sing j)).1 := congrArg Prod.fst hw
  have h₃ : width (systemOf φ A B) 3 = (fixedRanks (sing j)).2 := congrArg Prod.snd hw
  rw [singular,width_two A B φ hφ,width_three A B φ hφ,h₂,h₃]
  clear h₂ h₃ hw
  revert ha
  refine Fin.cases (by intro; rfl) (fun i ha ↦ ?_) j
  exact sing_table i _ _ (fun hi ↦ cubic_correct A B φ hφ hi ha)
    (fun hi ↦ quadratic_correct A B φ hφ hi ha)

end FiniteHilbert.Segre.Four.Probe
