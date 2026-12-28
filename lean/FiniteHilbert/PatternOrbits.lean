import FiniteHilbert.CodedOrbits
import FiniteHilbert.TupleCodes

/-!
# Simultaneous conjugation on ordered diagram patterns

Use one field automorphism for the whole tuple. Parameters shared
by several entries are counted only once.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n r : ℕ} {P : (Fin n → Classes H) → Prop} {k : Subfield ℂ}

def tupleOrbit (k : Subfield ℂ) (x : Fin n → Classes H) :=
  {y | ∃ σ, Fixes k ∅ σ ∧ twistOrder σ H ∘ x = y}

def patternOrbits (k : Subfield ℂ) (P : (Fin n → Classes H) → Prop) (r : ℕ) :=
  tupleOrbit k '' atRank k P r

theorem code_tupleOrbit (k : Subfield ℂ) (x : Fin n → Classes H) :
    tupleCode '' tupleOrbit k x = conjugates k (tupleCode x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
    exact ⟨σ,hσ,(tupleCode_twist _ _).symm⟩
  rintro _ ⟨σ,hσ,rfl⟩
  exact ⟨_,⟨σ,hσ,rfl⟩,tupleCode_twist _ _⟩

def patternOrbitsEquiv (k : Subfield ℂ) (P : (Fin n → Classes H) → Prop) (r : ℕ) :
    patternOrbits k P r ≃ pointOrbits k (codeSet P) r :=
  codedOrbitsEquiv tupleCode_injective (tupleCode_rank k) (code_tupleOrbit k) {x | P x} r

theorem patternOrbits_nonempty (hp : Testable P) (ha : Preserved k P) (r : ℕ) :
    (patternOrbits k P r).Nonempty ↔ natDim r ≤ affineDim (codeSet P) ∧ Available k r :=
  (nonempty_by_code (patternOrbitsEquiv k P r)).trans
    (ha.code_stable.orbits_nonempty (testable_codes.mp hp) r)

theorem patternOrbits_finite_iff (hp : Testable P) (ha : Preserved k P)
    (hav : Available k r) :
    (patternOrbits k P r).Finite ↔ ¬natDim (r+1) ≤ affineDim (codeSet P) :=
  (finite_by_code (patternOrbitsEquiv k P r)).trans
    (ha.code_stable.orbits_finite_iff (testable_codes.mp hp) hav)

theorem patternOrbits_top (hp : Testable P) (ha : Preserved k P) :
    (patternOrbits k P r).Finite ∧ (patternOrbits k P r).Nonempty ↔
      affineDim (codeSet P) = natDim r ∧ Available k r := by
  rw [finite_by_code (patternOrbitsEquiv k P r),nonempty_by_code (patternOrbitsEquiv k P r)]
  exact ha.code_stable.orbits_finite_nonempty_iff (testable_codes.mp hp)

theorem patternOrbits_equiv (hp : Testable P) (ha : Preserved k P)
    (hd : natDim (r+1) ≤ affineDim (codeSet P)) (hav : Available k r) :
    Nonempty (patternOrbits k P r ≃ k) :=
  cardinal_by_code (patternOrbitsEquiv k P r) ha.code_stable (testable_codes.mp hp) hd hav

end FiniteHilbert.Diagrams
