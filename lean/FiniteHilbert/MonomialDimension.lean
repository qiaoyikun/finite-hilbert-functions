import FiniteHilbert.MonomialStabilizer
import FiniteHilbert.QuadraticDerivations

/-!
# Counting dimensions by replacements

The unrestricted matrix entries give linear coordinates on the stabilizer.
Taking the complementary set of monomials transposes the blocked entries.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq
open OrbitParam

variable {n q : ℕ} {K : Submodule ℂ (Space n)} {I : Finset (Sym2 (Fin n))}

def Supported.coordinates (h : Supported K I) :
    stabilizer K ≃ₗ[ℂ] ({p // ¬ forbidden I p} → ℂ) := by
  let φ : stabilizer K →ₗ[ℂ] ({p // ¬ forbidden I p} → ℂ) := {
    toFun := fun T p ↦ T.val (basisVector p.val.1) p.val.2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective φ ⟨?_,?_⟩
  · intro T U he
    apply Subtype.ext
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    rw [← bv]
    funext j
    by_cases hf : forbidden I (i,j)
    · rw [h.forced_zero T.property hf,h.forced_zero U.property hf]
    exact congrFun he ⟨(i,j),hf⟩
  · intro a
    let y : Fin n → Vec n := fun i j ↦ if h : ¬ forbidden I (i,j) then a ⟨(i,j),h⟩ else 0
    let T : Endom n := (Pi.basisFun ℂ (Fin n)).constr ℂ y
    have ht (i) : T (basisVector i) = y i := by rw [bv]; exact Basis.constr_basis _ _ _ _
    have hm : T ∈ stabilizer K := by
      refine (h.mem_iff T).mpr fun i j hf ↦ ?_
      rw [ht]
      simp [y,hf]
    refine ⟨⟨T,hm⟩,?_⟩
    funext p
    rcases p with ⟨⟨i,j⟩,hp⟩
    change T (basisVector i) j = _
    rw [ht]
    exact dif_pos hp

theorem Supported.dim (h : Supported K I) :
    (blocked I).card + finrank ℂ (stabilizer K) = n^2 := by
  rw [h.coordinates.finrank_eq,finrank_pi,Fintype.card_subtype_compl,Fintype.card_subtype]
  change (blocked I).card + (Fintype.card (Fin n × Fin n) - (blocked I).card) = _
  rw [Nat.add_sub_of_le (Finset.card_le_univ _),Fintype.card_prod,Fintype.card_fin,sq]

theorem monomial_dim {A : Projection n q} (ha : Function.Surjective A)
    (hk : Supported (LinearMap.ker A) I) {a : Classes [1,n,q]} (h : law A ∈ orbit a) :
    Presentation.fiberDimension a = (blocked I).card :=
  Nat.add_right_cancel ((presentation_dim ha h).trans hk.dim.symm)

theorem blocked_compl (I : Finset (Sym2 (Fin n))) :
    (blocked Iᶜ).card = (blocked I).card := by
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · rintro ⟨i,j⟩ h
    simp only [blocked,Finset.mem_filter,Finset.mem_univ,true_and,forbidden,
      Finset.mem_compl,not_not] at h ⊢
    exact h.imp fun _ hk ↦ hk.symm
  · rintro ⟨i,j⟩ h
    refine ⟨(j,i),?_,rfl⟩
    simp only [blocked,Finset.mem_filter,Finset.mem_univ,true_and,forbidden,
      Finset.mem_compl,not_not] at h ⊢
    exact h.imp fun _ hk ↦ hk.symm

end FiniteHilbert.SymSq
