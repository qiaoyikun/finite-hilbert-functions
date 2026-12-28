import FiniteHilbert.QuadraticClassClosure

/-! Closed rank conditions on the quotient for any number of quadrics. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Kronecker

variable {n m q p b : ℕ} {A : Projection n q} {B : Projection m p}
variable {x y : Classes [1,n,q]} {z : Classes [1,m,p]}
open scoped Classical

theorem closed_tests {ι : Type*} {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : Set (Classes [1,n,q])) (F : ι → Projection n q →ₗ[ℂ] U →ₗ[ℂ] V)
    (d : ι → ℕ) (he : ∀ (x : Classes [1,n,q]) (P : Projection n q), law P ∈ orbit x →
      (x ∈ S ↔ ∀ i, finrank ℂ (LinearMap.range (F i P)) ≤ d i)) :
    IsClosed S := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨P,hp⟩ := projection_in_orbit x
  refine (he x P hp).mpr fun i ↦ ?_
  have h := (coordinate_closure S hp).mp hx
  rw [← compress_law P,← LinearMap.comp_apply]
  apply closed_rank_bound ((F i).comp (compressLinear n q)) h
  rintro _ ⟨y,hy,Q,hq,rfl⟩
  rw [LinearMap.comp_apply,compress_law]
  exact (he y Q hq).mp hy i

theorem normal_closed (n q b : ℕ) :
    IsClosed {x : Classes [1,n,q] | normalRank x ≤ b} :=
  closed_tests _ (memberLinear n) (fun _ ↦ b) fun _ _ h ↦ normal_le h

def tensorLinear (n q : ℕ) : Projection n q →ₗ[ℂ] Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] Vec q where
  toFun P := tensor P
  map_add' _ _ := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    simp only [tensor_apply,LinearMap.add_apply]
  map_smul' _ _ := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    simp only [tensor_apply,LinearMap.smul_apply,RingHom.id_apply]

theorem active_closed (n q b : ℕ) :
    IsClosed {x : Classes [1,n,q] | activeDim x ≤ b} := by
  apply closed_tests _ (fun _ : Unit ↦ tensorLinear n q) (fun _ ↦ b)
  intro x P hp
  change activeDim x ≤ b ↔ ∀ _ : Unit, finrank ℂ (LinearMap.range (tensor P)) ≤ b
  rw [active_rank hp]
  exact ⟨fun h _ ↦ h,fun h ↦ h ()⟩

end FiniteHilbert.Segre.Kronecker
