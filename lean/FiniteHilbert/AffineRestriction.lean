import FiniteHilbert.FixedRestriction

/-! Keep a constant summand while replacing the residual block by an ordered limit. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}

theorem law_sum (B C : Projection m k) : law (B+C) = law B + law C := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.add_apply,law_tensor,tensor_apply,map_add]

theorem cut_affine {s : ℕ} {T : Projection s k} (C : Projection m k)
    (h : ∀ f : Vec m →ₗ[ℂ] Vec s, Cut A (C + pull T f LinearMap.id))
    (hd : Cut T D) (w : Vec m →ₗ[ℂ] Vec r) :
    Cut A (C + pull D w LinearMap.id) := by
  let F : Law (r+k) → Law (m+k) := fun z ↦ law C + restrictLaw w LinearMap.id z
  have hp (i : LawIndex (m+k)) : PolyOn lawCoordinates (fun z ↦ lawCoordinates (F z) i) :=
    (PolyOn.const _ (lawCoordinates (law C) i)).add (restrict_poly w LinearMap.id i)
  have hs : Set.MapsTo F (cuts T r) (lawClosure (cuts A m)) := by
    rintro _ ⟨f,rfl⟩
    simp only [F,restrict_eq,pull_comp,← law_sum]
    exact h (f.comp w)
  have he := map_closure F hp hs hd
  unfold Cut
  rw [law_sum,← restrict_eq]
  exact mem_lawClosure.mpr fun u hu ↦ mem_lawClosure.mp he u (by rwa [equations_closure])

end FiniteHilbert.Segre.Compression
