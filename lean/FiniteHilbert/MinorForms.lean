import FiniteHilbert.TensorEquivalence

/-! The linear system of all minors of a fixed size. Both index sets may vary. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

variable {n q k : ℕ}

abbrev Forms (q : ℕ) := Dual ℂ (Vec q) → ℂ

def minor (A : Projection n q) (X Y : Fin k → Vec n) : Forms q :=
  fun z ↦ (Matrix.of fun i j ↦ z (tensor A (X i) (Y j))).det

def system (A : Projection n q) (k : ℕ) : Submodule ℂ (Forms q) :=
  Submodule.span ℂ (Set.range fun p : (Fin k → Vec n) × (Fin k → Vec n) ↦ minor A p.1 p.2)

theorem mem (A : Projection n q) (X Y : Fin k → Vec n) :
    minor A X Y ∈ system A k :=
  Submodule.subset_span ⟨(X,Y),rfl⟩

theorem minor_symm (A : Projection n q) (X Y : Fin k → Vec n) :
    minor A X Y = minor A Y X := by
  funext z
  unfold minor
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  exact congrArg z (tensor_symm A _ _)

def rows (A : Projection n q) (Y : Fin k → Vec n) : Vec n [⋀^Fin k]→ₗ[ℂ] Forms q :=
  AlternatingMap.pi fun z ↦ Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun j ↦ z.comp ((tensor A).flip (Y j)))

theorem rows_apply (A : Projection n q) (Y X : Fin k → Vec n) :
    rows A Y X = minor A X Y := rfl

theorem of_basis {S : Submodule ℂ (Forms q)} {A : Projection n q} {Y : Fin k → Vec n}
    (hs : ∀ i : Fin k → Fin n, Function.Injective i → minor A (basisVector ∘ i) Y ∈ S)
    (X : Fin k → Vec n) : minor A X Y ∈ S := by
  have hz : S.mkQ.compAlternatingMap (rows A Y) = 0 := by
    apply (Pi.basisFun ℂ (Fin n)).ext_alternating
    intro i hi
    simp only [LinearMap.compAlternatingMap_apply,rows_apply,Pi.basisFun_apply]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hs i hi)
  exact (Submodule.Quotient.mk_eq_zero S).mp
    (congrArg (fun f : Vec n [⋀^Fin k]→ₗ[ℂ] (Forms q ⧸ S) ↦ f X) hz)

end FiniteHilbert.SymSq.Minors
