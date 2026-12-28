import FiniteHilbert.LawSpace

/-!
# The quotient topology on unmarked classes

The laws and the presentations induce the same topology. Both maps
are open quotient maps, without any finiteness assumption on the
set of orbits. The order used in the classification is specialization.
-/

noncomputable section
open HilbertModality Topology
namespace FiniteHilbert

scoped instance classTopology (H : HF) : TopologicalSpace (Classes H) :=
  .coinduced LawSpace.classOf (inferInstance : TopologicalSpace (LawSpace H))

namespace Moduli

variable {H : HF}

private theorem open_of_saturated {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hq : IsQuotientMap f)
    (hs : ∀ S : Set Y, ∀ {x y}, f x = f y →
      x ∈ closure (f ⁻¹' S) → y ∈ closure (f ⁻¹' S)) : IsOpenMap f := by
  intro U hU
  rw [← hq.isOpen_preimage,← isClosed_compl_iff,← Set.preimage_compl]
  have hu : f ⁻¹' (f '' U)ᶜ ⊆ Uᶜ := fun x hx h ↦ hx ⟨x,h,rfl⟩
  apply isClosed_of_closure_subset
  intro x hx
  rintro ⟨y,hy,he⟩
  exact (closure_minimal hu hU.isClosed_compl (hs _ he.symm hx)) hy

theorem quotient_laws (H : HF) : IsQuotientMap (LawSpace.classOf (H := H)) :=
  ⟨LawSpace.surjective _,rfl⟩

theorem open_laws (H : HF) : IsOpenMap (LawSpace.classOf (H := H)) :=
  open_of_saturated (quotient_laws H) LawSpace.sat_closure

theorem closure_laws (S : Set (Classes H)) :
    LawSpace.classOf ⁻¹' closure S = closure (LawSpace.classOf ⁻¹' S) :=
  (open_laws H).preimage_closure_eq_closure_preimage (quotient_laws H).continuous S

theorem mem_closure (S : Set (Classes H)) (b : LawSpace H) :
    b.classOf ∈ closure S ↔ b.val ∈ lawClosure (Presentation.laws S) := by
  rw [← Set.mem_preimage,closure_laws,LawSpace.mem_closure,LawSpace.val_image]

theorem closure_ideals (S : Set (Classes H)) :
    Presentation.classOf ⁻¹' closure S = closure (Presentation.classOf ⁻¹' S) := by
  ext K
  let b : LawSpace H := ⟨(Presentation.law K).val,(Presentation.law K).property⟩
  exact (mem_closure S b).trans (Presentation.closure_comparison S (K := K)
    (b := Presentation.law K) rfl).symm

theorem quotient_ideals (H : HF) : IsQuotientMap (Presentation.classOf (H := H)) := by
  refine ⟨Presentation.classOf_surjective H,TopologicalSpace.ext_iff_isClosed.mpr ?_⟩
  intro S
  rw [isClosed_coinduced (f := Presentation.classOf (H := H))]
  constructor
  · intro hs
    exact isClosed_of_closure_subset (by rw [← closure_ideals,hs.closure_eq])
  intro hs
  have he := (Presentation.classOf_surjective H).preimage_injective
    ((closure_ideals S).trans hs.closure_eq)
  exact isClosed_of_closure_subset he.subset

theorem open_ideals (H : HF) : IsOpenMap (Presentation.classOf (H := H)) := by
  apply open_of_saturated (quotient_ideals H)
  intro S x y he
  rw [← closure_ideals,Set.mem_preimage,Set.mem_preimage,he]
  exact id

theorem specializes_iff (a b : Classes H) : a ⤳ b ↔ b ≤ a := by
  obtain ⟨K,rfl⟩ := Presentation.classOf_surjective H b
  rw [specializes_iff_mem_closure,← Set.mem_preimage,closure_ideals]
  exact Presentation.mem_orbit_closure K a

scoped instance t0 (H : HF) : T0Space (Classes H) :=
  (t0Space_iff_inseparable _).mpr fun a b h ↦
    le_antisymm ((specializes_iff b a).mp h.symm.specializes)
      ((specializes_iff a b).mp h.specializes)

theorem closure_eq {S : Set (Classes H)} (hs : S.Finite) :
    closure S = (lowerClosure S : Set (Classes H)) :=
  (Presentation.classOf_surjective H).preimage_injective
    ((closure_ideals S).trans (Presentation.closure_finite hs))

theorem closed_iff_lower [Finite (Classes H)] (S : Set (Classes H)) :
    IsClosed S ↔ IsLowerSet S :=
  (quotient_ideals H).isClosed_preimage.symm.trans
    (Presentation.closed_iff_lower (Set.toFinite S))

end Moduli
end FiniteHilbert
