import FiniteHilbert.FlowMatrix
import FiniteHilbert.ConjugateTruncation

/-!
# Coefficient conjugation of a polynomial system

A field automorphism fixing both matrices acts on its solution space.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Parameters FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {n d r : ℕ}

variable (σ : ℂ ≃+* ℂ)
variable {T : Square n} {B : Square r}

theorem poly_smul (c : ℂ) (f : Poly n) :
    polyAut σ n (c • f) = σ c • polyAut σ n f := by
  rw [smul_eq_C_mul,smul_eq_C_mul,map_mul]
  exact congrArg (· * _) (MvPolynomial.map_C σ.toRingHom c)

theorem field_commutes (ht : ∀ i j, σ (T i j) = T i j) (f : Poly n) :
    polyAut σ n (fieldMap _ T f) = fieldMap _ T (polyAut σ n f) := by
  have hc (c : ℂ) : polyAut σ n (C c) = C (σ c) := MvPolynomial.map_C σ.toRingHom c
  have hz (c : ℂ) : fieldMap _ T (C c) = 0 := (fieldMap _ T).map_algebraMap c
  have hl (i : Fin n) : polyAut σ n (linearForm (T i)) = linearForm (T i) := by
    simp only [linearForm,map_sum,poly_smul,ht,polyAut_X]
  induction f using MvPolynomial.induction_on with
  | C c => rw [hc,hz,hz,map_zero]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_mul,
      polyAut_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,field_X,hf,hl]

def conjugate (f : Forms n d) : Forms n d :=
  ⟨polyAut σ n f.val,by
    have h := (mem_homogeneousSubmodule d _).mp f.property
    apply (mem_homogeneousSubmodule _ _).mpr
    intro m hm
    apply h
    intro he
    apply hm
    exact (MvPolynomial.coeff_map σ.toRingHom f.val m).trans (by rw [he,map_zero])⟩

theorem conjugate_solution (ht : ∀ i j, σ (T i j) = T i j) (hb : ∀ i j, σ (B i j) = B i j)
    {f : Fin r → Forms n d} (hf : f ∈ solutions (fieldMap _ T) B d) :
    (fun i ↦ conjugate σ (f i)) ∈ solutions (fieldMap _ T) B d := by
  intro i
  change fieldMap _ T (polyAut σ n (f i).val) = ∑ j, B i j • polyAut σ n (f j).val
  rw [← field_commutes σ ht,hf i,map_sum]
  simp only [poly_smul,hb]

end FiniteHilbert.Terminal.Flow
