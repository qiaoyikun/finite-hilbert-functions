import FiniteHilbert.TerminalMonomial
import FiniteHilbert.FormEigenspace

/-! The tangent directions to the affine cone over a projective orbit. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} (h : Shape H 1) {z : W H}

def motion (z : W H) : Square (embDim H) →ₗ[ℂ] W H where
  toFun T := homogeneousEquiv H (induced h.degree T ((homogeneousEquiv H).symm z))
  map_add' T U := by
    rw [← map_add]
    apply congrArg (homogeneousEquiv H)
    apply Subtype.ext
    simp only [induced_apply,Submodule.coe_add,map_add,Derivation.add_apply]
  map_smul' c T := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg (homogeneousEquiv H)
    apply Subtype.ext
    simp only [induced_apply,Submodule.coe_smul,map_smul,Derivation.smul_apply]

theorem motion_stabilizes (hz : z ≠ 0) (T : Square (embDim H)) :
    T ∈ stabilizer (h.line hz) ↔ motion h z T ∈ Submodule.span ℂ {z} := by
  rw [← h.plane_line hz]
  let a := h.line hz
  let p := (homogeneousEquiv H).symm z
  have he : relations a = Submodule.span ℂ {p} := by
    simp only [a,relations,h.plane_line,Submodule.map_span,Set.image_singleton,p]
    rfl
  change _ ↔ proj H (induced h.degree T p).val ∈ a.J
  rw [← relation_mem,he]
  constructor
  · intro ht
    rw [← he,relation_mem]
    exact ht ⟨p,by rw [he]; exact Submodule.mem_span_singleton_self _⟩
  intro hf f
  have hf' : f.val ∈ Submodule.span ℂ {p} := by rw [← he]; exact f.property
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hf'
  change proj H (induced h.degree T f.val).val ∈ a.J
  rw [← relation_mem,← hc,he,map_smul]
  exact Submodule.smul_mem _ _ hf

def augmented (z : W H) : (Square (embDim H) × ℂ) →ₗ[ℂ] W H :=
  (motion h z).comp (LinearMap.fst _ _ _) + (LinearMap.snd _ _ _).smulRight z

theorem augmented_apply (z : W H) (T : Square (embDim H)) (c : ℂ) :
    augmented h z (T,c) = motion h z T + c • z := rfl

def forgetScalar (hz : z ≠ 0) :
    LinearMap.ker (augmented h z) →ₗ[ℂ] stabilizer (h.line hz) :=
  ((LinearMap.fst _ _ _).comp (LinearMap.ker (augmented h z)).subtype).codRestrict _
    (by
      rintro ⟨⟨T,c⟩,hp⟩
      rw [LinearMap.mem_ker,augmented_apply] at hp
      apply (motion_stabilizes h hz T).mpr
      exact Submodule.mem_span_singleton.mpr ⟨-c,by
        rw [neg_smul,eq_neg_of_add_eq_zero_left hp]⟩)

private theorem zero_augmented {M : Type} [AddCommGroup M] [Module ℂ M]
    {z : M} (hz : z ≠ 0) {c : ℂ} (h : 0 + c • z = 0) : c = 0 :=
  (smul_eq_zero.mp ((zero_add _).symm.trans h)).resolve_right hz

private theorem minus_augmented {M : Type} [AddCommGroup M] [Module ℂ M]
    {z u : M} {c : ℂ} (h : c • z = u) : u + (-c) • z = 0 := by
  rw [neg_smul,h,add_neg_cancel]

theorem forget_bijective (hz : z ≠ 0) : Function.Bijective (forgetScalar h hz) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨⟨T,c⟩,hp⟩ he
    have ht : T = 0 := congrArg Subtype.val he
    subst T
    rw [LinearMap.mem_ker,augmented_apply,map_zero] at hp
    have hc := zero_augmented hz hp
    subst c
    rfl
  rintro ⟨T,hT⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((motion_stabilizes h hz T).mp hT)
  refine ⟨⟨(T,-c),?_⟩,rfl⟩
  rw [LinearMap.mem_ker,augmented_apply]
  exact minus_augmented hc

theorem affine_rank (hz : z ≠ 0) :
    finrank ℂ (LinearMap.range (augmented h z)) = fiberDimension (h.point hz) + 1 := by
  have he := (augmented h z).finrank_range_add_finrank_ker
  have hk := (LinearEquiv.ofBijective _ (forget_bijective h hz)).finrank_eq
  have hs := stabilizer_dimension h (a := h.line hz) (b := h.point hz) rfl
  rw [hk] at he
  simp [Square,Module.finrank_prod,Module.finrank_pi_fintype,← sq] at he
  rw [← hs] at he
  exact Nat.add_right_cancel (he.trans (add_right_comm _ _ _))

end FiniteHilbert.Terminal.Flow
