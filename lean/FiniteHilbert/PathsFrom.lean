import FiniteHilbert.PatternPairs
import FiniteHilbert.ClassField

/-!
# Prescribing the source and total dimension drop of a saturated path

Here neither endpoint is required to be extremal in the ambient order.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}

variable {d δ : ℕ} {a : Classes H}

/-- The cover direction is from the last entry to the first. -/
def descendingBy (δ : ℕ) (x : Fin (d+1) → Classes H) :=
  (∀ i : Fin d, x i.castSucc ⋖ x i.succ) ∧
    orbitDimension (x 0) + δ = orbitDimension (x (Fin.last d))

def pathsFrom (a : Classes H) (d δ : ℕ) : Set (Fin (d+1) → Classes H) :=
  anchored (descendingBy δ) (Fin.last d) a

theorem dimension_test (i j : Fin n) (δ : ℕ) :
    Testable (fun x : Fin n → Classes H ↦
      orbitDimension (x i) + δ = orbitDimension (x j)) := by
  let S := Set.range (orbitDimension (H := H))
  haveI : Finite S := (dimensions_finite H).to_subtype
  have h : Testable (fun x : Fin n → Classes H ↦ ∀ t : S,
      orbitDimension (x i) = t.val → orbitDimension (x j) = t.val + δ) := by
    apply Testable.every
    intro t
    apply Testable.imp
    · exact Testable.unary (constructible_stratum H t.val) i
    exact Testable.unary (constructible_stratum H (t.val+δ)) j
  apply Testable.congr h
  intro x
  exact ⟨fun hx ↦ (hx ⟨_,Set.mem_range_self (x i)⟩ rfl).symm,
    fun hx t he ↦ hx.symm.trans (congrArg (· + δ) he)⟩

theorem testable_drop (H : HF) (d δ : ℕ) :
    Testable (descendingBy (H := H) (d := d) δ) := by
  unfold descendingBy
  apply Testable.and
  · exact Testable.every fun i ↦ Testable.binary (hasse_graph H) i.succ i.castSucc
  exact dimension_test _ _ _

theorem testable_paths (a : Classes H) (d δ : ℕ) :
    Testable (fun x ↦ x ∈ pathsFrom a d δ) :=
  Testable.anchored (testable_drop H d δ) (Fin.last d) a

theorem preserved_paths (k : Subfield ℂ) (a : Classes H) (d δ : ℕ) :
    Preserved (classField k a) (fun x ↦ x ∈ pathsFrom a d δ) := by
  rintro σ hσ x ⟨⟨hc,hd⟩,ha⟩
  refine ⟨⟨fun i ↦ (apply_covBy_apply_iff (twistOrder σ H)).mpr (hc i),?_⟩,?_⟩
  · simpa only [Function.comp_apply,hσ.dimension] using hd
  exact (congrArg (twistOrder σ H) ha).trans hσ.classField_fixed

end FiniteHilbert.Diagrams
