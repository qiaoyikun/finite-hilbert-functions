import FiniteHilbert.CoordinateVariation

/-!
# Lifting a relation through multiplication

Fix the images of all generators. For a word t on which the derivative is
already correct, the condition that the derivative remain correct on t+k
is linear in the value of t. Thus a reduction rule for t can be used on
all its multiples.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Variation.Chart

variable {n d : ℕ} {β : Law d} {W : Powers n → Vec d} {I : Type} {B : Basis I ℂ (Vec d)}
  (C : Chart β W B) {u : Images n d} {m k : Powers n}

def residual (m : Powers n) := C.extend.flip (W m) - vary β W m

theorem residual_zero : C.residual m u = 0 ↔ C.Agree u m := by
  rw [residual,sub_apply,flip_apply,sub_eq_zero,Agree]

theorem single_relation (hm : m ≠ 0)
    (h : ∀ u, C.Agree u m → ∀ v, v ≠ 0 → C.Agree u v) :
    finrank ℂ (range C.test) = finrank ℂ (range (C.residual m)) :=
  C.rank_eq _ fun u ↦ C.residual_zero.trans ⟨h u,fun g ↦ g _ hm⟩

def compatible (u : Images n d) (k : Powers n) : Submodule ℂ (Vec d) :=
  ker ((C.extend u).comp (β (W k)) - (β (W k)).comp (C.extend u) - β (vary β W k u))

theorem compatible_iff (hm : m ≠ 0) (hk : k ≠ 0) (h : C.Agree u m) :
    W m ∈ C.compatible u k ↔ C.Agree u (m+k) := by
  rw [compatible,mem_ker,sub_apply,sub_apply,comp_apply,comp_apply,sub_sub,sub_eq_zero,
    Agree,← C.mul hm hk,C.product hm hk,C.comm (W m) (W k),C.comm _ (W k),
    C.comm (W m) (vary β W k u),show C.extend u (W m) = _ from h]

theorem reduce (hm : m ≠ 0) (hk : k ≠ 0) (h : C.Agree u m)
    (hr : ∀ S : Submodule ℂ (Vec d),
      (∀ t, t ≠ 0 → C.Agree u t → C.Agree u (t+k) → W t ∈ S) → W m ∈ S) :
    C.Agree u (m+k) := by
  apply (C.compatible_iff hm hk h).mp
  apply hr
  exact fun _ ht hh ↦ (C.compatible_iff ht hk hh).mpr

/-- Independent basis vectors known to occur in an image give a lower bound. -/
theorem basis_lower (B : Basis I ℂ (Vec d)) {J : Type} [Fintype J]
    (f : J → I) (hi : Function.Injective f) {S : Submodule ℂ (Vec d)} (h : ∀ i, B (f i) ∈ S) :
    Fintype.card J ≤ finrank ℂ S := by
  have hl : Submodule.span ℂ (Set.range (B ∘ f)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  rw [← finrank_span_eq_card (B.linearIndependent.comp f hi)]
  exact Submodule.finrank_mono hl

/-- A filtration given in terms of the chosen monomial basis is
preserved by the linear extension even before imposing the relations. -/
theorem extend_filtered (u : Images n d) {t : ℕ} {S : Set I}
    (hs : powerFromOne β t = Submodule.span ℂ (B '' S))
    (hd : ∀ i ∈ S, t < degree (C.label i)) {v : Vec d} (hv : v ∈ powerFromOne β t) :
    C.extend u v ∈ powerFromOne β t := by
  have hl : powerFromOne β t ≤ (powerFromOne β t).comap (C.extend u) := by
    conv_lhs => rw [hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,C.extend_basis]
    exact (C.filtration u (hd i hi)).2
  exact hl hv

end FiniteHilbert.Variation.Chart
