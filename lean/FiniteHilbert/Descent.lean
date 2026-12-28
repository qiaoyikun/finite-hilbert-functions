import FiniteHilbert.IntegralForm
import FiniteHilbert.CountableForms
import FiniteHilbert.Tables

/-!
# Finite type detected by fields of definition

Every closed class, and every class in a finite diagram, descends to
the integers. Off the list even a fixed countable ring of coefficients
misses continuum many classes.
-/

open HilbertModality Module TensorProduct Cardinal
namespace FiniteHilbert.Descent

variable {H : HF} {a : Classes H} {S : SparseTable}

theorem hasForm_of_sparse (h : S.Represents a) : HasForm ℤ a := by
  obtain ⟨L,C,_,_,f,_⟩ := h.integral_form
  exact ⟨L,inferInstance,inferInstance,Fintype.card S.Index,
    ⟨C.reindex (Fintype.equivFin _)⟩,⟨f⟩⟩

theorem closed_integral (a : Monomial.Closed H) : HasForm ℤ a.val :=
  hasForm_of_sparse (Monomial.closed_tableZ a).sparse

theorem finite_integral (h : Finite (Classes H)) (a : Classes H) : HasForm ℤ a := by
  obtain ⟨r⟩ := (classification_theorem H).1.mp ⟨⟨a⟩,h⟩
  obtain ⟨T,hT⟩ := r.integral a
  exact hasForm_of_sparse hT.sparse

variable (K : Type) [CommRing K] [Algebra K ℂ]

/-- An integral form gives a form over any coefficient ring mapping to ℂ. -/
theorem HasForm.extend (h : HasForm ℤ a) : HasForm K a := by
  obtain ⟨R,_,alg,n,⟨C⟩,⟨f⟩⟩ := h
  have he : alg = Ring.toIntAlgebra R := Subsingleton.elim _ _
  subst alg
  refine ⟨K ⊗[ℤ] R,inferInstance,inferInstance,n,⟨C.baseChange K⟩,?_⟩
  exact ⟨(Algebra.TensorProduct.cancelBaseChange ℤ K ℂ ℂ R).trans f⟩

variable [Countable K]

theorem avoid_forms {S : Set (Classes H)} (hs : Nonempty (S ≃ ℂ)) :
    Nonempty (↥{a ∈ S | ¬ HasForm K a} ≃ ℂ) := by
  obtain ⟨e⟩ := hs
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  letI : Uncountable S := e.symm.injective.uncountable
  letI := countable_forms K H
  let T := {a : S | HasForm K a.val}
  let f : T → {a : Classes H // HasForm K a} := fun a ↦ ⟨a.val.val,a.property⟩
  have hi : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun a : {a : Classes H // HasForm K a} ↦ a.val) h))
  obtain ⟨g⟩ := Cardinal.eq.mp (mk_compl_of_infinite T
    ((mk_le_aleph0_iff.mpr hi.countable).trans_lt aleph0_lt_mk))
  let p := Equiv.subtypeSubtypeEquivSubtypeInter (fun a ↦ a ∈ S) (fun a ↦ ¬ HasForm K a)
  exact ⟨p.symm.trans (g.trans e)⟩

theorem continuum_without_form (h : Infinite (Classes H)) :
    Nonempty ({a : Classes H // ¬ HasForm K a} ≃ ℂ) := by
  obtain ⟨e⟩ := infinite_classes_continuum h
  obtain ⟨f⟩ := avoid_forms K (S := Set.univ) ⟨(Equiv.Set.univ _).trans e⟩
  have p (a : Classes H) : ¬ HasForm K a ↔ a ∈ (Set.univ : Set (Classes H)) ∧ ¬ HasForm K a :=
    ⟨fun h ↦ ⟨Set.mem_univ _,h⟩, And.right⟩
  exact ⟨(Equiv.subtypeEquivRight p).trans f⟩

theorem finite_iff_forms (H : HF) :
    Finite (Classes H) ↔ ∀ a : Classes H, HasForm K a := by
  refine ⟨fun hf a ↦ (finite_integral hf a).extend K,fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨e⟩ := continuum_without_form K (not_finite_iff_infinite.mp hn)
  exact (e.symm 0).property (h _)

theorem forms_iff_integral (H : HF) :
    (∀ a : Classes H, HasForm K a) ↔ ∀ a : Classes H, HasForm ℤ a :=
  (finite_iff_forms K H).symm.trans (finite_iff_forms ℤ H)

theorem forms_iff_shape (ha : Admissible H) :
    (∀ a : Classes H, HasForm K a) ↔ FiniteShape H :=
  (finite_iff_forms K H).symm.trans (finite_classes_iff_shape ha)

theorem finite_iff_tables (H : HF) :
    Finite (Classes H) ↔ ∀ a : Classes H, ∃ S : SparseTable, S.Represents a := by
  constructor
  · intro h a
    obtain ⟨r⟩ := (classification_theorem H).1.mp ⟨⟨a⟩,h⟩
    obtain ⟨T,hT⟩ := r.integral a
    exact ⟨T.sparse,hT.sparse⟩
  intro h
  apply (finite_iff_forms ℤ H).mpr
  intro a
  obtain ⟨S,hS⟩ := h a
  exact hasForm_of_sparse hS

end FiniteHilbert.Descent
