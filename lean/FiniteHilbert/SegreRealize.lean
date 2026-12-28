import FiniteHilbert.SegrePairSum

/-! Symmetric realization of arbitrary block lists, and of every split similarity class. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {L M : Blocks K}

theorem empty_record (K : Type*) [Field K] :
    Records (jordan (0 : K) 0) [] := by
  refine ⟨valid_nil,by simp,fun t j ↦ ?_⟩
  exact (finrank_zero_iff.mpr inferInstance).symm

theorem realize (h : valid L) :
    ∃ T : End K (Fin (size L) → K), Records T L ∧ Admits T := by
  induction L with
  | nil => exact ⟨jordan 0 0,empty_record K,admits_block _ _⟩
  | cons x L ih =>
    obtain ⟨t,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp h
    obtain ⟨S,hs,hb⟩ := ih hL
    let T := (jordan t m).prodMap S
    let e := LinearEquiv.ofFinrankEq (R := K)
      ((Fin m → K) × (Fin (size L) → K)) (Fin (size ((t,m)::L)) → K)
      (by simp [finrank_prod])
    have he := transport T e
    exact ⟨_,((jordan_record t hm).prod hs).transfer he,
      ((admits_block t m).prod hb).transfer he⟩

theorem Records.admits [FiniteDimensional K U] [IsAlgClosed K] (h : Records T L) :
    Admits T := by
  obtain ⟨S,hs,hb⟩ := realize h.pos
  exact hb.transfer ((hs.similar_iff h).mpr (List.Perm.refl L))

theorem admits [FiniteDimensional K U] [IsAlgClosed K] (T : End K U) :
    Admits T := by
  obtain ⟨L,h⟩ := record T
  exact h.admits

end FiniteHilbert.Segre
