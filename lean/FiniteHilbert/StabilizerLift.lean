import FiniteHilbert.FieldFiltration
import FiniteHilbert.StabilizerRank

/-! Every linear stabilizer and every independent correction lifts to the algebra. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ} {a : Space H} {A : LocalModel}

variable (h : Shape H r) (Q : QuotientMap a A)
variable {T : Square (embDim H)} {p : Poly (embDim H)}

theorem in_cutoff {p : Poly (embDim H)} (hp : p ∈ cutoff H) : proj H p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr hp

include h in
theorem split_kernel (hp : proj H p ∈ a.J) :
    ∃ f : relations a, p - f.val.val ∈ cutoff H := by
  have hz : proj H p ∈ W H := (h.subspace a.mem).1 hp
  obtain ⟨g,hg,he⟩ := PlaneCubic.top (H := H) rfl hz
  let F : Forms (embDim H) (lastDegree H) := ⟨g,hg⟩
  have hf : F ∈ relations a := (relation_mem a _).mpr (by change proj H g ∈ _; rwa [he])
  exact ⟨⟨F,hf⟩,Ideal.Quotient.eq.mp he.symm⟩

include h in
theorem field_kernel (ht : T ∈ stabilizer a) (hp : proj H p ∈ a.J) :
    proj H (fieldMap _ T p) ∈ a.J := by
  obtain ⟨f,hf⟩ := split_kernel h hp
  have he := in_cutoff (H := H) (linear_order T (d := lastDegree H+1) hf)
  rw [map_sub,map_sub,sub_eq_zero] at he
  rw [he]
  exact ht f

include h in
theorem high_kernel (D : Derivation ℂ (Poly (embDim H)) (Poly (embDim H)))
    (hD : ∀ i, D (X i) ∈ variableIdeal (embDim H) ^ 2) (hp : proj H p ∈ a.J) :
    proj H (D p) = 0 := by
  obtain ⟨f,hf⟩ := split_kernel h hp
  have hm : p ∈ variableIdeal (embDim H) ^ lastDegree H := by
    rw [← sub_add_cancel p f.val.val]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) hf)
      (homogeneous_mem_variable_power f.val.property)
  exact in_cutoff (field_order (k := 1) hD hm)

include Q in
theorem correction (u : powerSpace A 2) :
    ∃ p ∈ variableIdeal (embDim H) ^ 2, Q.π (proj H p) = u.val := by
  have hm : u.val ∈ maximal A ^ 2 := u.property
  rw [← Q.radical,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective Q.π Q.onto] at hm
  obtain ⟨x,hx,he⟩ := hm
  rw [plusIdeal,← Ideal.map_pow] at hx
  obtain ⟨p,hp,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (Ideal.Quotient.mkₐ_surjective ℂ (cutoff H))).mp hx
  exact ⟨p,hp,he⟩

include h in
theorem lift_assignment (T : stabilizer a) (u : Fin (embDim H) → powerSpace A 2) :
    ∃ D : Derivation ℂ A.carrier A.carrier, generatorValues Q.π D = generatorSpace Q (T,u) := by
  choose v hv he using fun i ↦ correction Q (u i)
  let d := mkDerivation ℂ v
  have hd (i) : d (X i) ∈ variableIdeal (embDim H) ^ 2 := by
    rw [show d (X i) = v i from mkDerivation_X _ _ _]
    exact hv i
  let q := Q.π.comp (proj H)
  have hs : Function.Surjective q := Q.onto.comp projects
  have hk (p) (hp : q p = 0) : q ((fieldMap _ T.val+d) p) = 0 := by
    have h₀ := (Q.kernel _).mp hp
    change Q.π (proj H _) = 0
    rw [Derivation.add_apply,map_add,high_kernel h d hd h₀,add_zero,Q.kernel]
    exact field_kernel h T.property h₀
  obtain ⟨D,hD⟩ := descend q hs _ hk
  refine ⟨D,?_⟩
  funext i
  change D (q (X i)) = Q.π (lin H (T.val i)) + (u i).val
  rw [hD,Derivation.add_apply,field_X,show d (X i) = v i from mkDerivation_X _ _ _]
  simp only [q,AlgHom.comp_apply,map_add,linearForm_proj,he]

end FiniteHilbert.Terminal.Flow
