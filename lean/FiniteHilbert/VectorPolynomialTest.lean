import FiniteHilbert.Specialization

/-! Polynomial maps to a vector space with no finite-dimensionality restriction on the target. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.SymSq.Fixed

variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {F : Law d → V}

inductive PolyValue {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] :
    (Law d → V) → Prop
  | const (v : V) : PolyValue (fun _ ↦ v)
  | add {F G : Law d → V} (h : PolyValue F) (g : PolyValue G) :
      PolyValue (fun b ↦ F b + G b)
  | smul {f : Law d → ℂ} {F : Law d → V} (h : PolyOn lawCoordinates f)
      (g : PolyValue F) : PolyValue (fun b ↦ f b • F b)

theorem PolyValue.coord (h : PolyValue F) (l : Dual ℂ V) :
    PolyOn lawCoordinates (fun b ↦ l (F b)) := by
  induction h with
  | const v => exact PolyOn.const _ _
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig
  | smul hp _ ih => simp only [map_smul,smul_eq_mul]; exact hp.mul ih

theorem PolyValue.closure (h : PolyValue F) {S : Set (Law d)} {b : Law d}
    (hb : b ∈ lawClosure S) {U : Submodule ℂ V} (hs : ∀ a ∈ S, F a ∈ U) :
    F b ∈ U := by
  by_contra hn
  obtain ⟨l,hl,hu⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨p,hp⟩ := h.coord l
  exact hl ((hp b).trans (mem_lawClosure.mp hb p (mem_equations.mpr
    fun a ha ↦ (hp a).symm.trans (LinearMap.mem_ker.mp (hu (hs a ha))))))

theorem PolyValue.sum {ι : Type} {G : Law d → ι → V} (s : Finset ι)
    (h : ∀ i, PolyValue (fun b ↦ G b i)) : PolyValue (fun b ↦ ∑ i ∈ s, G b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

theorem PolyValue.linear (f : Law d →ₗ[ℂ] V) : PolyValue f := by
  let B := finBasis ℂ (Law d)
  have he : (f : Law d → V) = fun b ↦ ∑ i, B.repr b i • f (B i) := by
    funext b
    simpa only [map_sum,map_smul] using congrArg f (B.sum_repr b).symm
  rw [he]
  exact PolyValue.sum _ fun i ↦ .smul (law_linear (B.coord i)) (.const _)

end FiniteHilbert.SymSq.Fixed
