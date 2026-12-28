import HilbertModality.Line

/-! Package a polynomial line with finite orbit fibres for any Hilbert function. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four.Chart

variable {H : HF} {f : ℂ → Law (radicalDim H)}

theorem line_family (hf : ∀ w, f w ∈ X H)
    (hp : ∀ c, ∃ p : Poly 1, ∀ z : Vec 1, lawCoordinates (f (z 0)) c = MvPolynomial.eval z p)
    (hfin : ∀ β, {w | f w ∈ lawOrbit β}.Finite) :
    LawFamily H (Set.univ : Set (Vec 1)) (fun z ↦ f (z 0)) := by
  refine ⟨affineLine.1,fun _ _ ↦ hf _,?_,?_⟩
  · intro c
    obtain ⟨p,h⟩ := hp c
    exact ⟨p,fun z _ ↦ h z⟩
  intro β _
  apply ((hfin β).image (fun t : ℂ ↦ fun _ : Fin 1 ↦ t)).subset
  intro z hz
  exact ⟨z 0,hz.2,funext fun i ↦ congrArg z (Subsingleton.elim 0 i)⟩

theorem line_modality {g : Vec 1 → Law (radicalDim H)}
    (hg : LawFamily H Set.univ g) : ModalityAtLeast H 1 :=
  modalityAtLeast_one_of_family ⟨1,_,_,hg,affineLine.2⟩

end FiniteHilbert.Segre.Four.Chart
