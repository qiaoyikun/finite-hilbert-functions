import FiniteHilbert.FlagPaths
import FiniteHilbert.PatternPairs
import FiniteHilbert.Neighbours

/-!
# Endpoints and covers as constructible conditions on chains
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters FiniteHilbert.Diagrams
namespace FiniteHilbert.Flags

variable {H : HF} {d : ℕ}

theorem minimal_classes (H : HF) : Constructible {a : Classes H | IsMin a} := by
  convert (constructible_classes H).minima using 1
  ext a
  exact ⟨fun h ↦ ⟨trivial,fun _ _ hl ↦ h hl⟩,fun h _ hl ↦ h.2 trivial hl⟩

theorem maximal_classes (H : HF) : Constructible {a : Classes H | IsMax a} := by
  convert (constructible_classes H).maxima using 1
  ext a
  exact ⟨fun h ↦ ⟨trivial,fun _ _ hl ↦ h hl⟩,fun h _ hl ↦ h.2 trivial hl⟩

theorem testable (H : HF) (d : ℕ) : Testable (FullPath (P := Classes H) (d := d)) := by
  have ha : Testable (fun x : Fin (d+1) → Classes H ↦
      ∀ i : Fin d, x i.castSucc ⋖ x i.succ) :=
    Testable.every fun i ↦ Testable.binary (hasse_graph H) i.succ i.castSucc
  unfold FullPath
  apply Testable.and
  · exact Testable.unary (minimal_classes H) 0
  apply Testable.and
  · exact Testable.unary (maximal_classes H) (Fin.last d)
  exact ha

theorem preserved (k : Subfield ℂ) (H : HF) (d : ℕ) :
    Preserved k (FullPath (P := Classes H) (d := d)) :=
  fun σ _ _ h ↦ ⟨(twistOrder σ H).isMin_apply.mpr h.1,
    (twistOrder σ H).isMax_apply.mpr h.2.1,
    fun i ↦ (apply_covBy_apply_iff (twistOrder σ H)).mpr (h.2.2 i)⟩

end FiniteHilbert.Flags
