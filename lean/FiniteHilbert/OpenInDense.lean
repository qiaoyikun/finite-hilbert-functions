import FiniteHilbert.FullFamilies

/-!
# Dense constructible families contain a relative open

Use a principal open in law space and the openness of the map to
isomorphism classes. No Hausdorff or finiteness assumption is needed.
-/

open HilbertModality FiniteHilbert.Presentation MvPolynomial
namespace FiniteHilbert.Moduli

variable {H : HF} {S T : Set (Classes H)}

theorem Constructible.contains_open (hc : Constructible S) (hi : IsIrreducible T)
    (hs : S ⊆ T) (hd : T ⊆ closure S) :
    ∃ U : Set (Classes H), IsOpen U ∧ (T ∩ U).Nonempty ∧ T ∩ U ⊆ S := by
  have he := Set.Subset.antisymm (closure_mono hs) (closure_minimal hd isClosed_closure)
  have hir : IsIrreducible S := isIrreducible_iff_closure.mp (he.symm ▸ hi.closure)
  obtain ⟨p,hp,h⟩ := principal_open_of_constructible hc ((irreducible_iff_prime S).mp hir)
  refine ⟨_,open_laws H _ (LawSpace.basic_open p),?_,?_⟩
  · have hn : p ∉ equations (laws S) := hp
    rw [mem_equations] at hn
    push_neg at hn
    obtain ⟨b,hb,he⟩ := hn
    let x : LawSpace H := ⟨b,laws_subset _ hb⟩
    exact ⟨x.classOf,hs ((mem_laws S x.locus).mp hb),x,he,rfl⟩
  rintro _ ⟨ha,⟨b,hb,rfl⟩⟩
  have hv := h _ ((Moduli.mem_closure S b).mp (hd ha)) hb
  obtain ⟨c,hc,he⟩ := hv
  obtain rfl := lawCoordinates_injective he
  exact (mem_laws S b.locus).mp hc

theorem Constructible.meets_dense {V : Set (Classes H)} (hc : Constructible S)
    (hi : IsIrreducible T) (hs : S ⊆ T) (hd : T ⊆ closure S)
    (hv : V ⊆ T) (he : T ⊆ closure V) : (S ∩ V).Nonempty := by
  obtain ⟨U,hu,⟨x,hx,hxu⟩,h⟩ := hc.contains_open hi hs hd
  obtain ⟨a,ha,hv'⟩ := mem_closure_iff.mp (he hx) U hu hxu
  exact ⟨a,h ⟨hv hv',ha⟩,hv'⟩

end FiniteHilbert.Moduli
