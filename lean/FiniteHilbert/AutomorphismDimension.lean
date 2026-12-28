import FiniteHilbert.IsomFull
import FiniteHilbert.IsomDimension
import FiniteHilbert.LocalDerivations

/-!
# Dimension of the group of unital algebra automorphisms

The full matrix locus uses actual algebra equivalences as its
parameters. The result holds in every pair of bases, which may be
unrelated to one another or to the radical filtration.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

variable {A B : LocalModel} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace RadicalFrame

variable {d : ℕ} {b : Law d} (F : RadicalFrame A b)

def transfer (e : A.carrier ≃ₐ[ℂ] B.carrier) : RadicalFrame B b where
  f := e.toLinearMap.comp F.f
  inj := e.injective.comp F.inj
  range := by
    ext y
    rw [powerSpace,pow_one]
    change (∃ u, e (F.f u) = y) ↔ ¬ IsUnit y
    constructor
    · rintro ⟨u,rfl⟩ h
      exact (show ¬IsUnit (F.f u) from (F.mem _).mp ⟨u,rfl⟩) (by simpa using h.map e.symm)
    intro h
    have hh : e.symm y ∈ maximal A := by
      change ¬IsUnit (e.symm y)
      exact fun k ↦ h (by simpa using k.map e)
    obtain ⟨u,hu⟩ := (F.mem _).mpr hh
    exact ⟨u,by rw [hu,e.apply_symm_apply]⟩
  mul := by intro u v; simp [F.mul]

theorem aut_dim : affineDim (Set.range (F.isoCoords F)) =
    natDim (finrank ℂ (Derivation ℂ A.carrier A.carrier)) := by
  rw [F.isoCoords_range, ← F.equivalence.finrank_eq]
  exact LawIsom.stabilizer_dimension b

end RadicalFrame

theorem isomorphism_dimension (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)
    (h : Isomorphic A B) :
    affineDim (Set.range (fullMatrix U V)) =
      natDim (finrank ℂ (Derivation ℂ A.carrier A.carrier)) := by
  obtain ⟨e⟩ := h
  obtain ⟨b,hb⟩ := exists_law_of_rank A _ rfl
  obtain ⟨F⟩ := RadicalFrame.nonempty hb
  rw [RadicalFrame.full_dim U V F (F.transfer e), ← local_derivations hb]
  exact LawIsom.stabilizer_dimension b

/-- The automorphism group in an arbitrary basis, including the unit. -/
theorem automorphism_dimension (U : Basis ι ℂ A.carrier) :
    affineDim (Set.range (fullMatrix U U)) =
      natDim (finrank ℂ (Derivation ℂ A.carrier A.carrier)) :=
  isomorphism_dimension U U ⟨AlgEquiv.refl⟩

omit [Fintype ι] [Fintype κ] in
theorem empty_isomorphism_dimension (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)
    (h : ¬ Isomorphic A B) : affineDim (Set.range (fullMatrix U V)) = ⊥ := by
  have he : Set.range (fullMatrix U V) = ∅ := by
    ext x
    exact ⟨fun ⟨e,_⟩ ↦ (h ⟨e⟩).elim,False.elim⟩
  rw [he,affineDim_empty]

end FiniteHilbert
