import FiniteHilbert.PatternCodes

/-!
# One finite set and one finite extension for all patterns of fixed size

The finite set is chosen independently of the tuple. A prescribed
finite set of algebraic classes can be named in every pattern.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} (k : Subfield ℂ)

/-- Codes on the enlarged tuple record all comparisons with the named
vertices as well. In particular, they detect equality with a named vertex. -/
theorem uniform_patterns (ι : Type*) [Finite ι] {A : Set (Classes H)} (hf : A.Finite)
    (ha : ∀ a ∈ A, count k a = 0) :
    ∃ (S : Set (Classes H)) (L : IntermediateField k ℂ), S.Finite ∧ A ⊆ S ∧
      FiniteDimensional k L ∧ (∀ a ∈ S, count k a = 0 ∧ Descent.HasForm L a) ∧
      ∀ x : ι → Classes H, ∃ y : ι → Classes H, (∀ i, y i ∈ S) ∧
        code (Sum.elim y (Subtype.val (p := (· ∈ A)))) =
        code (Sum.elim x (Subtype.val (p := (· ∈ A)))) := by
  letI := hf.to_subtype
  letI := finite_codes H (ι ⊕ A)
  let f (x : ι → Classes H) : ι ⊕ A → Classes H := Sum.elim x Subtype.val
  let C := Set.range (fun x ↦ code (f x))
  have rep : ∀ p : C, ∃ x, code (f x) = p.val := fun p ↦ p.property
  choose r hr using rep
  have aux (p : C) : ∃ y, (∀ i, count k (y i) = 0) ∧ code (f y) = p.val := by
    obtain ⟨v,_,hv,_,ha',_⟩ := finite_pattern k (f (r p))
    refine ⟨fun i ↦ v (.inl i),fun i ↦ ha' _,?_⟩
    have he : f (fun i ↦ v (.inl i)) = v := by
      funext i
      cases i with
      | inl i => rfl
      | inr a => exact ((hv (.inr a)).1 (ha _ a.property)).symm
    rw [he,hv.code_eq,hr]
  choose v hv he using aux
  let S := A ∪ ⋃ p : C, Set.range (v p)
  have hs : S.Finite := hf.union (Set.finite_iUnion fun p ↦ Set.finite_range (v p))
  have h0 : ∀ a ∈ S, count k a = 0 := by
    rintro a (h|h)
    · exact ha a h
    obtain ⟨p,i,rfl⟩ := Set.mem_iUnion.mp h
    exact hv p i
  obtain ⟨L,hL,hl⟩ := common_extension k hs h0
  refine ⟨S,L,hs,Set.subset_union_left,hL,fun a h ↦ ⟨h0 a h,hl a h⟩,fun x ↦ ?_⟩
  let p : C := ⟨code (f x),x,rfl⟩
  exact ⟨v p,fun i ↦ Or.inr (Set.mem_iUnion.mpr ⟨p,i,rfl⟩),he p⟩


/-- All realized triples of dimension, incoming valency and outgoing
valency have representatives over the *same* finite extension. -/
theorem uniform_valencies (H : HF) :
    ∃ L : IntermediateField k ℂ, FiniteDimensional k L ∧
      ∀ a : Classes H, ∃ b : Classes H, Descent.HasForm L b ∧
        orbitDimension b = orbitDimension a ∧ valencies b = valencies a := by
  obtain ⟨_,L,_,_,hL,hb,h⟩ := uniform_patterns k Unit (Set.finite_empty (α := Classes H))
    (fun _ h ↦ h.elim)
  refine ⟨L,hL,fun a ↦ ?_⟩
  obtain ⟨y,hy,he⟩ := h (fun _ ↦ a)
  have ht := (code_eq_iff _ _).mp he (.inl ())
  exact ⟨y (),(hb _ (hy ())).2,ht.1,ht.2.1⟩

end FiniteHilbert.Diagrams
