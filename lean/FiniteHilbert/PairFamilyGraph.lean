import FiniteHilbert.CodeRelations

/-! Recognize a constructible relation from a joint polynomial family of representatives. -/
noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Kronecker

variable {H K : HF} {I : Type} [Fintype I] {T : Set (I → ℂ)}
variable {ρ : Classes H → Classes K → Prop}

theorem orbit_code {d : Law (radicalDim H)} {x : Classes H} (h : d ∈ orbit x) :
    tableCode _ (lawCoordinates d) = code x :=
  tableCode_eq (a := x) (encodes_iff_tables.mpr (by rw [tablesOf_eq]; exact ⟨_,h,rfl⟩))

theorem relation_of_family (f : (I → ℂ) → Law (radicalDim H))
    (g : (I → ℂ) → Law (radicalDim K)) (hc : ConstructibleSet T)
    (hf : ∀ i, PolyOn id (fun v ↦ lawCoordinates (f v) i))
    (hg : ∀ i, PolyOn id (fun v ↦ lawCoordinates (g v) i))
    (hin : ∀ v ∈ T, ∃ x y, f v ∈ orbit x ∧ g v ∈ orbit y ∧ ρ x y)
    (hout : ∀ x y, ρ x y → ∃ v ∈ T, f v ∈ orbit x ∧ g v ∈ orbit y) :
    ConstructibleRel ρ := by
  let d (v) := Sum.elim (lawCoordinates (f v)) (lawCoordinates (g v))
  have hp : ∀ i, PolyOn id (fun v ↦ d v i) := by
    rintro (i | i)
    · exact hf i
    exact hg i
  apply code_relation_iff.mp
  let c := parallel (tableCode (radicalDim H)) (tableCode (radicalDim K))
  have he : Fibers.graph (pairCodes ρ) = c '' (d '' T) := by
    ext z
    constructor
    · rintro ⟨x,y,hx,hy,h⟩
      obtain ⟨v,hv,hu,hw⟩ := hout x y h
      refine ⟨_,⟨v,hv,rfl⟩,funext ?_⟩
      rintro (i|i)
      · exact congrFun ((orbit_code hu).trans hx.symm) i
      exact congrFun ((orbit_code hw).trans hy.symm) i
    rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨x,y,hx,hy,h⟩ := hin v hv
    exact ⟨x,y,orbit_code hx,orbit_code hy,h⟩
  rw [he]
  exact ((tableCode_graph _).prod (tableCode_graph _)).image (hc.image hp)

end FiniteHilbert.Segre.Kronecker
