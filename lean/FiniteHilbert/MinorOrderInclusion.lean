import FiniteHilbert.MinorCompleteSeries
import FiniteHilbert.MinorMinimum

/-! Compare arbitrary regular pencils in a single minor size. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2} {F G : Forms 2}

variable {m : ℕ} {P : Projection m 2}
open scoped ENat

theorem system_le_iff (h : Regular (tensor A) first) (g : Regular (tensor P) first)
    (hk : k ≤ n) (hj : k ≤ m) :
    system A k ≤ system P k ↔
      ∀ t, commonOrder t (system P k) ≤ commonOrder t (system A k) := by
  have hb (M N : Submodule ℂ (Forms 2)) (t : ℂ)
      (hm : M ≤ localSpace t 0 0) (hn : N ≤ localSpace t 0 0) :
      commonOrder t N ≤ commonOrder t M ↔
        ∀ r, N ≤ localSpace t 0 r → M ≤ localSpace t 0 r := by
    rw [← ENat.forall_natCast_le_iff_le]
    simp only [le_commonOrder hm,le_commonOrder hn]
  simp_rw [fun t ↦ hb _ _ t (polynomial_space h hk t) (polynomial_space g hj t)]
  refine ⟨fun he t r hr ↦ he.trans hr,fun he F hf ↦ ?_⟩
  obtain ⟨q,hq⟩ := chart hf
  have him : restrictLine F ∈ (allSpace (op h) k).map evalLine := by
    rw [← ratio_image h]
    exact ⟨_,hf,rfl⟩
  obtain ⟨p,_,hp⟩ := him
  exact (complete_series g hj hq hp).mpr
    ⟨((complete_series h hk hq hp).mp hf).1,fun t r hr ↦ he t r hr hf⟩

theorem system_eq_iff (h : Regular (tensor A) first) (g : Regular (tensor P) first)
    (hk : k ≤ n) (hj : k ≤ m) :
    system A k = system P k ↔
      ∀ t, commonOrder t (system A k) = commonOrder t (system P k) := by
  refine ⟨fun he t ↦ by rw [he],fun he ↦ le_antisymm ?_ ?_⟩
  · exact (system_le_iff h g hk hj).mpr fun t ↦ (he t).ge
  exact (system_le_iff g h hj hk).mpr fun t ↦ (he t).le

end FiniteHilbert.SymSq.Minors
