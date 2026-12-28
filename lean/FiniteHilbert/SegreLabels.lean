import FiniteHilbert.SegreParameter

/-! Bijections for the two modality-one profiles of quaternary pencils. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

open SingularPencil SingularPencil.FourVariables

abbrev Core := Fin 12 ⊕ Fin 9
abbrev Index := Core ⊕ Parameter

def singularPoint (i : Fin 9) : Classes [1,4,2] := (diagram (nine.enum i)).val

theorem point_in_locus (i : Fin 9) : singularPoint i ∈ locus 4 :=
  (FourVariables.diagram (nine.enum i)).property

theorem singular_iff (x : Classes [1,4,2]) :
    x ∈ locus 4 ↔ ∃ i, x = singularPoint i := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := diagram.surjective ⟨x,h⟩
    exact ⟨v.idx,congrArg Subtype.val hv.symm⟩
  rintro ⟨i,rfl⟩
  exact point_in_locus _

theorem singular_injective : Function.Injective singularPoint :=
  fun _ _ h ↦ nine.enum.injective (diagram.injective (Subtype.ext h))

def fixedPoint : Core → Classes [1,4,2] := Sum.elim discrete singularPoint

theorem discrete_regular (i : Fin 12) : discrete i ∉ locus 4 := (table_represents i).regular
theorem generic_regular (t : Parameter) : generic t ∉ locus 4 := (simple_represents _).regular

theorem fixed_injective : Function.Injective fixedPoint := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (discrete_injective h)
  · exact (discrete_regular i ((show discrete i = singularPoint j from h).symm ▸
      point_in_locus j)).elim
  · exact (discrete_regular j ((show singularPoint i = discrete j from h) ▸
      point_in_locus i)).elim
  exact congrArg Sum.inr (singular_injective h)

theorem generic_ne_fixed (t : Parameter) (i : Core) : generic t ≠ fixedPoint i := by
  rcases i with i|i
  · exact generic_ne t i
  exact fun he ↦ generic_regular t (he.symm ▸ point_in_locus i)

theorem full (x : Classes [1,4,2]) :
    (∃ i, x = fixedPoint i) ∨ ∃ t, x = generic t := by
  by_cases h : x ∈ locus 4
  · obtain ⟨i,hi⟩ := (singular_iff x).mp h
    exact .inl ⟨.inr i,hi⟩
  rcases (regular_classes x).mp h with ⟨i,hi⟩|h'
  · exact .inl ⟨.inl i,hi⟩
  exact .inr h'

def labels : Index ≃ Classes [1,4,2] := by
  apply Equiv.ofBijective (Sum.elim fixedPoint generic)
  constructor
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (fixed_injective h)
    · exact (generic_ne_fixed j i h.symm).elim
    · exact (generic_ne_fixed i j h).elim
    exact congrArg Sum.inr (generic_injective h)
  intro x
  rcases full x with ⟨i,h⟩|⟨t,h⟩
  · exact ⟨.inl i,h.symm⟩
  exact ⟨.inr t,h.symm⟩

def dualLabels : Index ≃ Classes [1,4,8] := labels.trans polar.toEquiv

theorem labels_dual (i : Index) : DualPair (labels i) (dualLabels i) := polar_pair _

theorem complement :
    (Set.range generic)ᶜ = Set.range fixedPoint := by
  ext x
  constructor
  · intro h
    rcases full x with ⟨i,rfl⟩ | ⟨t,rfl⟩
    · exact Set.mem_range_self _
    exact False.elim (h (Set.mem_range_self t))
  rintro ⟨i,rfl⟩ ⟨t,he⟩
  exact generic_ne_fixed t i he

theorem repeated_iff (a : Classes [1,4,2]) :
    a ∈ (Set.range generic)ᶜ ∧ a ∉ locus 4 ↔ a ∈ Set.range discrete := by
  constructor
  · rintro ⟨hn,hr⟩
    rcases (regular_classes a).mp hr with ⟨i,rfl⟩|⟨t,rfl⟩
    · exact Set.mem_range_self _
    exact False.elim (hn (Set.mem_range_self t))
  rintro ⟨i,rfl⟩
  exact ⟨fun ⟨t,he⟩ ↦ generic_ne t i he,discrete_regular i⟩

theorem repeated_count :
    Nat.card {a : Classes [1,4,2] // a ∈ (Set.range generic)ᶜ ∧ a ∉ locus 4} = 12 := by
  convert Nat.card_congr (Equiv.ofInjective discrete discrete_injective).symm |>.trans
    (Nat.card_fin 12) using 2
  exact congrArg Subtype (funext fun x ↦ propext (repeated_iff x))

theorem counts :
    Nat.card ↥((Set.range generic)ᶜ) = 21 ∧
    Nat.card ↥((Set.range (polar ∘ generic))ᶜ) = 21 := by
  have hc : Nat.card ↥((Set.range generic)ᶜ) = 21 := by
    rw [complement,← Nat.card_congr (Equiv.ofInjective fixedPoint fixed_injective)]
    simp [Core,Nat.card_sum]
  have e : ↥((Set.range generic)ᶜ) ≃ ↥((Set.range (polar ∘ generic))ᶜ) :=
    polar.toEquiv.subtypeEquiv fun x ↦ by
      change (x ∉ Set.range generic) ↔ polar x ∉ Set.range (polar ∘ generic)
      simp [Set.mem_range,polar.injective.eq_iff]
  exact ⟨hc,(Nat.card_congr e.symm).trans hc⟩

end FiniteHilbert.Segre.Four
