import FiniteHilbert.WordDerivations
import FiniteHilbert.ClosedEnumeration
import FiniteHilbert.LocalDerivations

/-!
# Dimensions for monomial quotients in arbitrary degree

All nonconstant standard monomials may occur as terms of generator
images. Counting forbidden substitutions therefore computes presentation
orbit dimensions, including those of all closed orbits.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial

variable {n e d : ℕ} {β : Law d} {H : HF}

namespace Table

variable (T : Table n e β)

theorem obstruction_count :
    Fintype.card {p // T.blocked p} = (obstructions T.diagram).card := by
  rw [Fintype.card_subtype]
  apply Finset.card_bij (fun p _ ↦ (p.1,T.label p.2))
  · intro p h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_erase.mpr ⟨T.ne_zero _,T.label_mem _⟩⟩,(Finset.mem_filter.mp h).2⟩
  · intro p _ q _ he
    exact Prod.ext (Prod.mk.inj he).1 (T.injective (Prod.mk.inj he).2)
  rintro ⟨i,w⟩ h
  obtain ⟨hm,hb⟩ := Finset.mem_filter.mp h
  obtain ⟨hn,hw⟩ := Finset.mem_erase.mp (Finset.mem_product.mp hm).2
  obtain ⟨j,hj⟩ := ((T.mem_diagram _).mp hw).resolve_left hn
  change T.label j = w at hj
  subst w
  exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩

theorem derivation_dim :
    (obstructions T.diagram).card + derivationDim β = n*d := by
  rw [← T.obstruction_count,derivationDim,T.freeCoordinates.finrank_eq,finrank_pi,
    Fintype.card_subtype_compl,Nat.add_sub_of_le (Fintype.card_subtype_le _),
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem local_dimension {A : LocalModel} (ha : ModelsLaw A β) :
    (obstructions T.diagram).card + finrank ℂ (Derivation ℂ A.carrier A.carrier) = n*d :=
  (local_derivations ha) ▸ T.derivation_dim

theorem presentation_dim {b : Law (radicalDim H)} (B : Table (embDim H) e b)
    {a : Classes H} (ha : b ∈ orbit a) :
    Presentation.fiberDimension a = (obstructions B.diagram).card :=
  Nat.add_right_cancel ((class_dimensions a b ha).2.trans B.derivation_dim.symm)

end Table

theorem Diagram.dimension {D : Finset (Word (embDim H))} (h : Diagram H D)
    (hw : wellFormed H = true) :
    Presentation.fiberDimension (ofLaw (h.point hw)) = (obstructions D).card := by
  have he := Table.presentation_dim h.table ((eq_ofLaw_iff (ofLaw (h.point hw)) _).mp rfl)
  rwa [h.diagram_eq] at he

theorem Enumerate.classify_dim (D : ↥(Enumerate.diagrams H)) :
    Presentation.fiberDimension (Enumerate.classify H D).val = (obstructions D.val).card :=
  (Enumerate.mem_diagrams.mp D.property).2.1.dimension
    (Enumerate.mem_diagrams.mp D.property).1.wellFormed

theorem closed_dimension (a : Closed H) :
    Presentation.fiberDimension a.val = (obstructions (closedDiagram H a).val).card := by
  have he := Enumerate.classify_dim ((Enumerate.classify H).symm a)
  rw [Equiv.apply_symm_apply] at he
  exact he

end FiniteHilbert.Monomial
