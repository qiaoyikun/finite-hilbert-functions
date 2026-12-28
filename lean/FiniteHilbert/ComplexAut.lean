import FiniteHilbert.ExtendScalarsAut

/-!
# Moving a transcendental coordinate

Any two transcendental elements over the same subfield are conjugate.
If such an element exists the set of them has cardinality continuum,
regardless of the cardinality of the subfield.
-/

noncomputable section
open Cardinal
namespace FiniteHilbert.Parameters

variable (k : Subfield ℂ) (B : Set ℂ)

/-- Automorphisms fixing k and each given parameter. -/
def Fixes (σ : ℂ ≃+* ℂ) : Prop := (∀ z ∈ k, σ z = z) ∧ ∀ z ∈ B, σ z = z

variable {k B}

theorem Fixes.symm {σ : ℂ ≃+* ℂ} (h : Fixes k B σ) : Fixes k B σ.symm :=
  ⟨fun z hz ↦ σ.symm_apply_eq.mpr (h.1 z hz).symm,
   fun z hz ↦ σ.symm_apply_eq.mpr (h.2 z hz).symm⟩

theorem Fixes.union {C : Set ℂ} {σ : ℂ ≃+* ℂ} (h : Fixes k B σ) (hc : ∀ z ∈ C, σ z = z) :
    Fixes k (B ∪ C) σ :=
  ⟨h.1,fun z hz ↦ hz.elim (h.2 z) (hc z)⟩

theorem Fixes.mono {C : Set ℂ} {σ : ℂ ≃+* ℂ} (h : Fixes k B σ) (hc : C ⊆ B) :
    Fixes k C σ := ⟨h.1,fun z hz ↦ h.2 z (hc hz)⟩

theorem conjugate_transcendentals {z w : ℂ} (hz : z ∉ fieldOf k B) (hw : w ∉ fieldOf k B) :
    ∃ σ, Fixes k B σ ∧ σ z = w := by
  classical
  let R := Algebra.adjoin k B
  have hi {x : ℂ} (hx : x ∉ fieldOf k B) : AlgebraicIndepOn R id {x} := by
    apply (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set ℂ))).mpr
    exact fun h ↦ hx ((mem_fieldOf k).mpr h)
  obtain ⟨S,hzS,hS⟩ := exists_isTranscendenceBasis_superset (hi hz)
  obtain ⟨T,hwT,hT⟩ := exists_isTranscendenceBasis_superset (hi hw)
  obtain ⟨p⟩ := Cardinal.eq.mp (hS.cardinalMk_eq hT)
  let i : S := ⟨z,hzS rfl⟩
  let j : T := ⟨w,hwT rfl⟩
  obtain ⟨σ,hσ,h⟩ := match_basis hS hT (p.trans (Equiv.swap (p i) j))
  refine ⟨σ,⟨fun x hx ↦ hσ ⟨x,R.algebraMap_mem (⟨x,hx⟩ : k)⟩,
    fun x hx ↦ hσ ⟨x,Algebra.subset_adjoin hx⟩⟩,?_⟩
  exact (h i).trans (congrArg Subtype.val (Equiv.swap_apply_left (p i) j))

theorem complement_equiv {F : Subfield ℂ} {z : ℂ} (hz : z ∉ F) :
    Nonempty (ℂ ≃ ↥((F : Set ℂ)ᶜ)) := by
  let f : F → ↥((F : Set ℂ)ᶜ) := fun x ↦ ⟨z + x.val,fun h ↦ hz (by
    simpa using F.sub_mem h x.property)⟩
  have h : Function.Injective f :=
    fun _ _ e ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val e))
  have he := mk_le_of_injective h
  apply Cardinal.eq.mp
  exact (mk_sum_compl (F : Set ℂ)).symm.trans
    (add_eq_right ((aleph0_le_mk F).trans he) he)

/-- A transcendental coordinate has continuum many conjugates. -/
theorem many_conjugates {z : ℂ} (hz : z ∉ fieldOf k B) :
    ∃ T : Set ℂ, Nonempty (ℂ ≃ T) ∧ ∀ t ∈ T, ∃ σ, Fixes k B σ ∧ σ z = t :=
  ⟨_,complement_equiv hz,fun _ ht ↦ conjugate_transcendentals hz ht⟩

theorem algebraic_of_countable {T : Set ℂ}
    (ht : T.Countable) {z : ℂ} (h : ∀ σ, Fixes k B σ → σ z ∈ T) :
    z ∈ fieldOf k B := by
  by_contra hn
  obtain ⟨S,⟨e⟩,hs⟩ := many_conjugates hn
  have he : S ⊆ T := by
    intro t hT
    obtain ⟨σ,hσ,rfl⟩ := hs _ hT
    exact h σ hσ
  letI : Countable S := (ht.mono he).to_subtype
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact not_countable e.injective.countable

theorem algebraic_of_finite {T : Set ℂ} (ht : T.Finite)
    {z : ℂ} (h : ∀ σ, Fixes k B σ → σ z ∈ T) : z ∈ fieldOf k B :=
  algebraic_of_countable ht.countable h

end FiniteHilbert.Parameters
