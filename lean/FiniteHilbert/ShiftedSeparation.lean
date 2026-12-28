import FiniteHilbert.WordTest

/-!
# Separation of shifted diagrams under arbitrary degeneration

A nonvanishing word basis determinant at the special law is nonzero
somewhere on the source orbit. Moving that tuple back to the original
source table gives the forbidden substitution unless the diagrams agree.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial

variable {n d e : ℕ} {β γ : Law d} {H : HF}

theorem span_backwards (h : Degenerates γ β) (F : Law d → Fin d → Vec d)
    (hp : ∀ i, PolyVector (fun b ↦ F b i)) (hb : Submodule.span ℂ (Set.range (F β)) = ⊤) :
    ∃ b ∈ lawOrbit γ, Submodule.span ℂ (Set.range (F b)) = ⊤ := by
  let r := fun b ↦ finrank ℂ (Submodule.span ℂ (Set.range (F b)))
  have hf : (r '' lawOrbit γ).Finite := by
    refine (Set.finite_Iic (finrank ℂ (Vec d))).subset ?_
    rintro _ ⟨b,_,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨k,⟨b,hb',rfl⟩,hk⟩ := hf.exists_maximalFor id _
    ((show (lawOrbit γ).Nonempty from ⟨_,lawOrbit_refl _⟩).image r)
  have hh := h.rank_bound F hp (r b) (fun a ha ↦ le_of_not_gt fun hh ↦
    hh.not_ge (hk (Set.mem_image_of_mem _ ha) hh.le))
  rw [hb,finrank_top] at hh
  exact ⟨b,hb',Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hh)⟩

namespace Table

variable (T : Table n e β) (U : Table n e γ)

theorem basis_backwards (h : Degenerates γ β) :
    ∃ x : Fin n → Vec d,
      Submodule.span ℂ (Set.range fun k ↦ evaluateWord γ x (T.label k)) = ⊤ := by
  let F (b : Law d) (k : Fin d) := evaluateWord b T.letters (T.label k)
  have he : F β = (Pi.basisFun ℂ (Fin d) : Fin d → Vec d) := by
    funext k
    rw [show F β k = T.mark _ from T.eval_letters _,T.mark_label,Pi.basisFun_apply]
    rfl
  obtain ⟨b,⟨f,hf⟩,hb⟩ := span_backwards h F (fun _ ↦ poly_evalList _ _)
    (by rw [he,Basis.span_eq])
  let x := f.symm ∘ T.letters
  refine ⟨x,?_⟩
  have ht : F b = f ∘ (fun k ↦ evaluateWord γ x (T.label k)) := by
    funext k
    have hx : f ∘ x = T.letters := funext fun i ↦ f.apply_symm_apply _
    exact (by simpa only [hx,F,evaluateWord,Function.comp_apply] using
      (evalList_equivariant hf x (T.label k).toList).symm)
  apply top_unique
  apply (Submodule.map_le_map_iff_of_injective f.injective _ _).mp
  rw [Submodule.map_span,← Set.range_comp,← ht,hb]
  exact le_top

theorem shifted_eq {R : LocalModel} (hm : ModelsLaw R γ)
    (ht : Diagram H T.diagram) (hu : Diagram H U.diagram)
    (hs : Shifted T.diagram) (hs' : Shifted U.diagram)
    (h : Degenerates γ β) : T.diagram = U.diagram := by
  obtain ⟨x,hx⟩ := T.basis_backwards h
  apply T.shifted_unique U ht hu hs hs' (U.positive_replace x)
  suffices Function.Surjective (T.transition U (U.replace x)) from
    ⟨LinearMap.injective_iff_surjective.mpr this,this⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hx]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨basisVector i,(T.transition_apply U _ i).trans (U.eval_replace hm x _).symm⟩

end Table

/-- The standard sets themselves agree, with the given ordering of
the variables. No permutation of the variables is needed. -/
theorem shifted_separation (b c : Locus H)
    (B : Table n (lastDegree H) b.val) (C : Table n (lastDegree H) c.val)
    (hb : Shifted B.diagram) (hc : Shifted C.diagram)
    (h : ofLaw c ≤ ofLaw b) : C.diagram = B.diagram := by
  obtain ⟨R,_,hm⟩ := (lawRealization H).2.1 b.val b.property
  exact C.shifted_eq B hm (C.isDiagram c.property) (B.isDiagram b.property) hc hb
    ((ofLaw_le_iff b c).mp h)

end FiniteHilbert.Monomial
