import FiniteHilbert.FourthFixed
import FiniteHilbert.OrderedSlopeMatch

/-! Add a fourth point and control the fibres over actual simple classes. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}
variable {A B : Vec 3}

def fourth (A : Vec 3) (x : ℂ) : Vec 4 := ![A 0,A 1,A 2,x]

theorem fourth_range (A : Vec 3) (x : ℂ) :
    Set.range (fourth A x) = insert x (Set.range A) := by
  ext z
  simp [Set.mem_range,Fin.exists_fin_succ,fourth]
  tauto

theorem fourth_injective (hA : Function.Injective A) (hx : x ∉ Set.range A) :
    Function.Injective (fourth A x) := by
  have ht : Triple (A 0) (A 1) (A 2) := triple_of_injective hA
  obtain ⟨h₁,h₂,h₃⟩ := ht
  have hn (i : Fin 3) : A i ≠ x := fun he ↦ hx ⟨i,he⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [fourth,h₁,h₂,h₃,h₁.symm,h₂.symm,h₃.symm,hn,(hn 0).symm,(hn 1).symm,(hn 2).symm]

theorem fourth_stable (hs : StableScalars k (Set.range A)) (hx : x ∈ k) :
    StableScalars k (Set.range (fourth A x)) := by
  rw [fourth_range]
  rintro z (rfl|hz) σ hσ
  · rw [hσ.1 _ hx]
    exact .inl rfl
  exact .inr (hs hz hσ)

theorem fourth_finite (hA : Function.Injective A) (t : Parameter) :
    {x | Gives (fourth A x) t}.Finite := by
  obtain ⟨z,hz⟩ := fiber_nonempty t
  let P (π : Equiv.Perm (Fin 4)) := {x | slopes z ∘ π ∈ images (fourth A x)}
  have hp (π) : (P π).Subsingleton := by
    intro x hx y hy
    have he := images.trans hx (images.inverse hy)
    have eq := images.fixed he (i := 0) (j := 1) (k := 2) (triple_of_injective hA) rfl rfl rfl
    exact congrFun eq 3
  refine (Set.finite_iUnion (fun π ↦ (hp π).finite)).subset ?_
  intro x hx
  obtain ⟨π,hπ⟩ := Gives.matching hx hz
  exact Set.mem_iUnion.mpr ⟨π,hπ⟩

end FiniteHilbert.Segre.Four.Chart
