import FiniteHilbert.SegreAlgebras

/-! A regular ratio can be identified before proving that the chosen vectors form a basis. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Deformation

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {n : ℕ} {A : Projection n 2} {L M : Blocks ℂ}

abbrev Form (U : Type) [AddCommGroup U] [Module ℂ U] := U →ₗ[ℂ] Dual ℂ U

def Presents (T : End ℂ U) (B C : Form V) : Prop :=
  ∃ (F : Form U) (f : V →ₗ[ℂ] U), (∀ x y, B x y = F (f x) (f y)) ∧
    ∀ x y, C x y = F (T (f x)) (f y)

variable [FiniteDimensional ℂ U] {T : End ℂ U}

theorem ratio_similar (h : Regular (tensor A) first)
    (hp : Presents T (member (tensor A) first) (member (tensor A) second))
    (hd : finrank ℂ U = n) : Similar T (op h) := by
  obtain ⟨F,f,hf,hg⟩ := hp
  have hi : Function.Injective f := by
    intro x y he
    apply h.1
    apply LinearMap.ext
    intro z
    rw [hf,hf,he]
  have hd' : finrank ℂ (Vec n) = finrank ℂ U := by simp [Vec,hd]
  let e := LinearEquiv.ofBijective f
    ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank hd').mp hi⟩
  refine ⟨e.symm,fun x ↦ ?_⟩
  apply h.ext
  intro y
  rw [op,ratio_spec]
  change member (tensor A) first _ y = member (tensor A) second _ y
  rw [hf,hg]
  have he (z) : f (e.symm z) = z := e.apply_symm_apply z
  rw [he,he]

theorem ratio_records (h : Regular (tensor A) first)
    (hp : Presents T (member (tensor A) first) (member (tensor A) second))
    (hl : Records T L) (hd : size L = n) : Records (op h) L :=
  hl.transfer (ratio_similar h hp (hl.dim.symm.trans hd))

end FiniteHilbert.Segre.Deformation
