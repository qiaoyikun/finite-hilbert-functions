import FiniteHilbert.TransferClasses

/-! A chosen pair of unequal lengths can be moved to the front. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

theorem pair_of_blocks (hg : q < p) (hp : (a,p) ∈ L) (hq : 0 < q → (a,q) ∈ L) :
    ∃ R, L.Perm (withPair a p q R) := by
  have he := List.perm_cons_erase hp
  by_cases hz : q = 0
  · refine ⟨L.erase (a,p),?_⟩
    simpa [withPair,single_pos a (show 0 < p by omega),hz,
      show singleBlock a 0 = [] by rfl] using he
  have hm : (a,q) ∈ L.erase (a,p) :=
    (List.mem_erase_of_ne (by simp [show q ≠ p by omega])).mpr (hq (by omega))
  refine ⟨(L.erase (a,p)).erase (a,q),?_⟩
  rw [withPair,single_pos _ (show 0 < p by omega),single_pos _ (show 0 < q by omega)]
  exact he.trans ((List.perm_cons_erase hm).cons (a,p))

end FiniteHilbert.Segre.Deformation
