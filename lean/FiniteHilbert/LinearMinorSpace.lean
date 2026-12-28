import FiniteHilbert.MinorProfile

/-! The linear entries of any surjective system span the full dual-coordinate space. -/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq.Minors

variable {n m q : ℕ} {A : Projection n q} {B : Projection m q}

def evaluation (q : ℕ) : Vec q →ₗ[ℂ] Forms q where
  toFun x z := z x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem linear_minor (A : Projection n q) (v w : Fin 1 → Vec n) :
    minor A v w = evaluation q (tensor A (v 0) (w 0)) := by
  funext z
  rw [minor,Matrix.det_fin_one]
  rfl

theorem first_space (ha : Function.Surjective A) :
    system A 1 = LinearMap.range (evaluation q) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,w⟩,rfl⟩
    exact ⟨_,(linear_minor A v w).symm⟩
  have hz : ((system A 1).mkQ.comp (evaluation q)).comp A = 0 := by
    apply SymSq.hom_ext
    intro x y
    change (system A 1).mkQ (evaluation q (tensor A x y)) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    rw [← linear_minor A (fun _ ↦ x) (fun _ ↦ y)]
    exact mem _ _ _
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,rfl⟩ := ha x
  rw [← Submodule.ker_mkQ (system A 1),LinearMap.mem_ker]
  exact DFunLike.congr_fun hz u

theorem linear_change (ha : Function.Surjective A) (hb : Function.Surjective B)
    (w : Vec q ≃ₗ[ℂ] Vec q) :
    (system A 1).map (change w).toLinearMap = system B 1 := by
  rw [first_space ha,first_space hb,← LinearMap.range_comp]
  ext F
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨w x,rfl⟩
  rintro ⟨x,rfl⟩
  obtain ⟨u,rfl⟩ := w.surjective x
  exact ⟨u,rfl⟩

end FiniteHilbert.SymSq.Minors
