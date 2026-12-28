import FiniteHilbert.CoordinatePlanes
import HilbertModality.Chevalley

/-!
# Finite intersections with coordinate slices

Given a nonempty constructible S, no descent assumption on S is needed
to cut it down to finitely many points by equations xᵢ = c with c in k.
The plane is retained explicitly for the uniform finite cover.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable (k : Subfield ℂ)

private def Cut (ι : Type) : Prop :=
  ∀ S : Set (ι → ℂ), ConstructibleSet S → S.Nonempty →
    ∃ p : ι → Option k, (S ∩ plane p).Nonempty ∧ (S ∩ plane p).Finite

private theorem cut_transfer {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ih : Cut k ι) : Cut k κ := by
  intro S hs hn
  let T := (fun x : ι → ℂ ↦ x ∘ e.symm) ⁻¹' S
  have ht : ConstructibleSet T := hs.preimage
    (f := fun x : ι → ℂ ↦ x ∘ e.symm) (fun i ↦ PolyOn.coord id (e.symm i))
  have he (x : κ → ℂ) : (x ∘ e) ∘ e.symm = x := by funext i; simp
  have hn' : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x ∘ e,by change (x ∘ e) ∘ e.symm ∈ S; rwa [he]⟩
  obtain ⟨p,⟨x,hx,hp⟩,hf⟩ := ih T ht hn'
  refine ⟨p ∘ e.symm,⟨x ∘ e.symm,hx,(plane_relabel e p _).mpr ?_⟩,?_⟩
  · rwa [show (x ∘ e.symm) ∘ e = x by funext i; simp]
  apply (hf.image (fun z ↦ z ∘ e.symm)).subset
  rintro y ⟨hy,hyc⟩
  exact ⟨y ∘ e,⟨by change (y ∘ e) ∘ e.symm ∈ S; rwa [he],(plane_relabel e p y).mp hyc⟩,he y⟩

private theorem cut_step {ι : Type} [Fintype ι] (ih : Cut k ι) : Cut k (ι ⊕ Unit) := by
  intro S hs hn
  let P := {x | ∃ y : Unit → ℂ, Sum.elim x y ∈ S}
  have hp (w : ι ⊕ Unit → ℂ) (hw : w ∈ S) : w ∘ Sum.inl ∈ P :=
    ⟨fun _ ↦ w (.inr ()),by change Line.join _ _ ∈ S; rwa [Line.join_proj]⟩
  obtain ⟨w,hw⟩ := hn
  obtain ⟨p,⟨u,⟨v,hv⟩,hu⟩,hf⟩ := ih P hs.project ⟨_,hp _ hw⟩
  by_cases h : ∀ x ∈ P ∩ plane p, (lineFiber S x).Finite
  · refine ⟨Sum.elim p (fun _ ↦ none),⟨Sum.elim u v,hv,(plane_step _ _ _).mpr
      ⟨hu,by simp⟩⟩,?_⟩
    have hfin := hf.biUnion (t := fun x ↦ Line.join x '' lineFiber S x)
      (fun x hx ↦ (h x hx).image _)
    apply hfin.subset
    rintro y ⟨hy,hy'⟩
    exact Set.mem_biUnion (show y ∘ Sum.inl ∈ P ∩ plane p from ⟨hp _ hy,((plane_step _ _ _).mp hy').1⟩)
      ⟨y (.inr ()),by change Line.join _ _ ∈ S; rwa [Line.join_proj],Line.join_proj y⟩
  push_neg at h
  obtain ⟨x,hx,hi⟩ := h
  obtain ⟨z,hz,hk⟩ := large_fiber_base (k := k) (x := x) hs hi
  let c : k := ⟨z,hk⟩
  refine ⟨Sum.elim p (fun _ ↦ some c),⟨Line.join x z,hz,(plane_step _ _ _).mpr
    ⟨hx.2,fun _ he ↦ (congrArg Subtype.val (Option.some.inj he))⟩⟩,?_⟩
  apply (hf.image (fun t ↦ Line.join t z)).subset
  rintro y ⟨hy,hh⟩
  obtain ⟨hy',he⟩ := (plane_step _ _ _).mp hh
  have he' := he c rfl
  refine ⟨y ∘ Sum.inl,⟨hp _ hy,hy'⟩,?_⟩
  change y (.inr ()) = z at he'
  rw [← he']
  exact Line.join_proj y

theorem plane_cut {ι : Type} [Fintype ι] {S : Set (ι → ℂ)}
    (hs : ConstructibleSet S) (hn : S.Nonempty) :
    ∃ p : ι → Option k, (S ∩ plane p).Nonempty ∧ (S ∩ plane p).Finite := by
  suffices h : Cut k ι from h S hs hn
  refine Fintype.induction_empty_option (P := fun α _ ↦ Cut k α) ?_ ?_ ?_ ι
  · intro α β _ e ih
    letI := Fintype.ofEquiv β e.symm
    exact cut_transfer k e ih
  · intro T _ ht
    obtain ⟨x,hx⟩ := ht
    exact ⟨fun _ ↦ none,⟨x,hx,fun i ↦ isEmptyElim i⟩,Set.toFinite _⟩
  intro α _ ih
  let e : α ⊕ Unit ≃ Option α :=
    ⟨Sum.elim some (fun _ ↦ none), fun a ↦ Option.elim a (.inr ()) Sum.inl,
      by rintro (a|⟨⟩) <;> rfl, by rintro (_|_) <;> rfl⟩
  exact cut_transfer k e (cut_step k ih)

theorem finite_cut {ι : Type} [Fintype ι] {S : Set (ι → ℂ)}
    (hs : ConstructibleSet S) (hn : S.Nonempty) :
    ∃ C, ConstructibleSet C ∧ Stable k ∅ C ∧ (S ∩ C).Nonempty ∧ (S ∩ C).Finite := by
  obtain ⟨p,hp,hf⟩ := plane_cut k hs hn
  exact ⟨_,plane_def p,plane_stable le_rfl p,hp,hf⟩

end FiniteHilbert.Parameters
