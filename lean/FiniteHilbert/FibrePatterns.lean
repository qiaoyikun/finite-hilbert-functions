import FiniteHilbert.ClassSystem
import FiniteHilbert.PatternCodes
import FiniteHilbert.TupleCodes

/-!
# Patterns realized inside a finite parameter fibre

A test on a tuple of classes can be pushed down to a test on the
common parameter. The field of coefficients of the test is retained.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Moduli FiniteHilbert.Projection
namespace FiniteHilbert.Diagrams

variable {H : HF} {m n : ℕ} {k : Subfield ℂ} {P : (Fin n → Classes H) → Prop}

def realizedAt (p : LinearParameters H m) (P : (Fin n → Classes H) → Prop) :=
  {u | ∃ x, P x ∧ ∀ i, p.project (x i) = u}

theorem Testable.realized (hp : Testable P) (hs : Preserved k P)
    (p : LinearParameters H m) : DefinedOver k (realizedAt p P) := by
  let I := Fin m ⊕ CodeIndex H n
  let f (i : Fin n) (j : Box (radicalDim H)) : I := .inr (i,j)
  have h := p.codeFibre_defined k
  have hv := (hs.code_stable.defined (testable_codes.mp hp)).reindex (Sum.inr : CodeIndex H n → I)
  have he (i) := h.reindex (Sum.elim Sum.inl (f i))
  convert (hv.inter (DefinedOver.iInter he)).project using 1
  ext u
  constructor
  · rintro ⟨x,hx,hu⟩
    refine ⟨tupleCode x,⟨x,hx,rfl⟩,Set.mem_iInter.mpr fun i ↦ ?_⟩
    exact ⟨Set.mem_range_self (x i),hu i⟩
  rintro ⟨z,⟨x,hx,heq⟩,hz⟩
  change tupleCode x = z at heq
  subst z
  exact ⟨x,hx,fun i ↦ (Set.mem_iInter.mp hz i).2⟩

theorem pattern_test (x : Fin n → Classes H) : Testable (fun y ↦ code y = code x) := by
  simp_rw [code_eq_iff]
  apply Testable.every
  intro i
  apply Testable.and (Testable.unary (constructible_stratum H (orbitDimension (x i))) i)
  apply Testable.and (Testable.unary (valency_locus H (valencies (x i))) i)
  apply Testable.every
  intro j
  exact Testable.and
    (Testable.iff_const (Testable.binary (specialization_graph H).flip i j) _)
    (Testable.iff_const (Testable.binary (hasse_graph H) i j) _)

theorem pattern_twist (σ : ℂ ≃+* ℂ) (x : Fin n → Classes H) :
    code (twistOrder σ H ∘ x) = code x := by
  apply (code_eq_iff _ _).mpr
  intro i
  exact ⟨(fixes_prime σ).dimension _,twist_valencies _ _,fun j ↦
    ⟨(twistOrder σ H).le_iff_le,twist_arrow _ _ _⟩⟩

theorem pattern_defined (p : LinearParameters H m) (x : Fin n → Classes H) :
    DefinedOver ⊥ (realizedAt p fun y ↦ code y = code x) :=
  Testable.realized (pattern_test x) (fun σ _ y hy ↦ (pattern_twist σ y).trans hy) p

end FiniteHilbert.Diagrams
