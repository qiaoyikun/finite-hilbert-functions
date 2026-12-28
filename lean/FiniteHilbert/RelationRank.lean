import FiniteHilbert.PowerVariation
import FiniteHilbert.LinearRanks

/-!
# Dimension by differentiation in a monomial basis

Let a linear map E on generator images record the differentiated relations.
Necessity alone gives a lower bound. Sufficiency alone gives an upper bound.
The theorem permits any target space for the equations.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Variation
open OrbitParam

variable {n d : ℕ} {β : Law d} {W : Powers n → Vec d} {I : Type}
  {B : Basis I ℂ (Vec d)}

structure Chart (β : Law d) (W : Powers n → Vec d) (B : Basis I ℂ (Vec d))
    extends Table β W where
  label : I → Powers n
  positive : ∀ i, label i ≠ 0
  basis : ∀ i, W (label i) = B i

namespace Chart

variable (C : Chart β W B)

def extend : Images n d →ₗ[ℂ] Endom d :=
  (B.constr ℂ (fun i ↦ vary β W (C.label i))).flip

theorem extend_basis (u : Images n d) (i : I) :
    C.extend u (B i) = vary β W (C.label i) u := by
  rw [extend,flip_apply,B.constr_basis]

def Agree (u : Images n d) (m : Powers n) := C.extend u (W m) = vary β W m u

theorem agree_label (u : Images n d) (i : I) : C.Agree u (C.label i) := by
  rw [Agree,C.basis,C.extend_basis]

theorem agree_high {e : ℕ} (he : powerFromOne β e = ⊥) (u : Images n d)
    {m : Powers n} (hm : e < degree m) : C.Agree u m := by
  obtain ⟨h₁,h₂⟩ := C.stop he u hm
  rw [Agree,h₁,map_zero,h₂]

def test : Images n d →ₗ[ℂ] ({m : Powers n // m ≠ 0} → Vec d) :=
  LinearMap.pi fun m ↦ (C.extend.flip (W m.val)) - vary β W m.val

theorem test_iff {u : Images n d} :
    u ∈ ker C.test ↔ ∀ m, m ≠ 0 → C.Agree u m := by
  rw [mem_ker]
  exact ⟨fun h m hm ↦ sub_eq_zero.mp (congrFun h ⟨m,hm⟩),
    fun h ↦ funext fun m ↦ sub_eq_zero.mpr (h _ m.property)⟩

theorem forced {D : Endom d} (h : D ∈ lawDerivations β) :
    C.extend (images W D) = D := by
  apply B.ext
  intro i
  rw [C.extend_basis,← C.on_words h (C.positive i),C.basis]

theorem necessary {D : Endom d} (h : D ∈ lawDerivations β) :
    images W D ∈ ker C.test := by
  rw [C.test_iff]
  intro m hm
  rw [Agree,C.forced h,C.on_words h hm]

theorem recover {u : Images n d} (h : u ∈ ker C.test) :
    images W (C.extend u) = u := by
  funext i
  change C.extend u (W (gen i)) = u i
  rw [(C.test_iff.mp h _ (gen_ne i) : C.extend u (W (gen i)) = _),vary_gen]

theorem sufficient {u : Images n d} (h : u ∈ ker C.test) :
    C.extend u ∈ lawDerivations β := by
  rw [mem_ker]
  apply B.ext
  intro i
  apply B.ext
  intro j
  have hi := C.positive i
  have hj := C.positive j
  have hn : C.label i + C.label j ≠ 0 := fun he ↦ hi (add_eq_zero.mp he).1
  have hh := C.test_iff.mp h _ hn
  rw [Agree,C.product hi hj,← C.mul hi hj,C.basis,C.basis] at hh
  rw [leibniz_apply,C.extend_basis,C.extend_basis,hh,add_sub_cancel_left,sub_self]
  rfl

def derivationEquiv : lawDerivations β ≃ₗ[ℂ] ker C.test :=
  LinearEquiv.ofLinear
    (((images W).domRestrict _).codRestrict _ fun D ↦ C.necessary D.property)
    ((C.extend.domRestrict _).codRestrict _ fun u ↦ C.sufficient u.property)
    (LinearMap.ext fun u ↦ Subtype.ext (C.recover u.property))
    (LinearMap.ext fun D ↦ Subtype.ext (C.forced D.property))

theorem test_rank : finrank ℂ (range C.test) + derivationDim β = n*d := by
  rw [derivationDim,C.derivationEquiv.finrank_eq,finrank_range_add_finrank_ker]
  simp [Images,finrank_pi_fintype,Vec]

section
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]

/-- Any collection of necessary linear equations gives a lower bound. -/
theorem lower (E : Images n d →ₗ[ℂ] Z)
    (h : ∀ u, (∀ m, m ≠ 0 → C.Agree u m) → E u = 0) :
    finrank ℂ (range E) ≤ finrank ℂ (range C.test) :=
  rank_le_of_ker _ _ fun u hu ↦ mem_ker.mpr (h u (C.test_iff.mp hu))

/-- Any sufficient linear system gives an upper bound. -/
theorem upper (E : Images n d →ₗ[ℂ] Z)
    (h : ∀ u, E u = 0 → ∀ m, m ≠ 0 → C.Agree u m) :
    finrank ℂ (range C.test) ≤ finrank ℂ (range E) :=
  rank_le_of_ker _ _ fun u hu ↦ C.test_iff.mpr (h u (mem_ker.mp hu))

theorem rank_eq (E : Images n d →ₗ[ℂ] Z)
    (h : ∀ u, E u = 0 ↔ ∀ m, m ≠ 0 → C.Agree u m) :
    finrank ℂ (range C.test) = finrank ℂ (range E) :=
  le_antisymm (C.upper E fun u ↦ (h u).mp) (C.lower E fun u ↦ (h u).mpr)

end

theorem presentation_rank {H : HF} {b : Law (radicalDim H)} {w : Powers n → Vec (radicalDim H)}
    {B : Basis I ℂ (Vec (radicalDim H))} (C : Chart b w B) (a : Classes H)
    (hn : embDim H = n) (ha : b ∈ orbit a) :
    Presentation.fiberDimension a = finrank ℂ (range C.test) := by
  have he := (class_dimensions a b ha).2
  rw [hn] at he
  exact Nat.add_right_cancel (he.trans C.test_rank.symm)

theorem fiber_rank {H : HF} {b : Law (radicalDim H)} {w : Powers n → Vec (radicalDim H)}
    {B : Basis I ℂ (Vec (radicalDim H))} (C : Chart b w B) (hn : embDim H = n) (hb : b ∈ X H) :
    Presentation.fiberDimension (ofLaw (H := H) ⟨b,hb⟩) = finrank ℂ (range C.test) :=
  C.presentation_rank _ hn ((eq_ofLaw_iff _ (⟨b,hb⟩ : Locus H)).mp rfl)

end Chart
end FiniteHilbert.Variation
