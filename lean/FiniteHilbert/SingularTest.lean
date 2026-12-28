import FiniteHilbert.PencilLink

/-! Detecting a singular pencil by any five affine parameters in dimension at most four. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {t : Fin 5 → K} {z : Fin 5 → V}

def Essential (A B : V →ₗ[K] Dual K V) : Prop :=
  ∀ x, A x = 0 → B x = 0 → x = 0

def AllSingular (A B : V →ₗ[K] Dual K V) : Prop :=
  ∀ r s : K, r ≠ 0 ∨ s ≠ 0 → ∃ v : V, v ≠ 0 ∧ (r • A + s • B) v = 0

variable [FiniteDimensional K V]

theorem five_link (hs : ∀ x y, A x y = A y x) (hs' : ∀ x y, B x y = B y x)
    (hd : finrank K V ≤ 4) (he : Essential A B) (ht : Function.Injective t)
    (hz : ∀ i, ∃ v : V, v ≠ 0 ∧ A v = t i • B v) : ∃ x y, Link A B x y := by
  choose z hn hv using hz
  have ha (i) : B (z i) ≠ 0 := by
    intro h
    exact hn i (he _ (by rw [hv,h,smul_zero]) h)
  exact Five.link ⟨hs,hs',ht,hv,ha⟩ hd

theorem five_iff (hs : ∀ x y, A x y = A y x) (hs' : ∀ x y, B x y = B y x)
    (hd : finrank K V ≤ 4) (ht : Function.Injective t) :
    AllSingular A B ↔ ∀ i, ∃ v : V, v ≠ 0 ∧ A v = t i • B v := by
  constructor
  · intro h i
    obtain ⟨v,hv,he⟩ := h 1 (-t i) (Or.inl one_ne_zero)
    exact ⟨v,hv,by simpa only [add_apply,smul_apply,one_smul,neg_smul,
      ← sub_eq_add_neg,sub_eq_zero] using he⟩
  intro hz r s hn
  by_cases he : Essential A B
  · obtain ⟨x,y,h⟩ := five_link hs hs' hd he ht hz
    exact h.singular hn
  unfold Essential at he
  push_neg at he
  obtain ⟨v,hv,hv',hn⟩ := he
  exact ⟨v,hn,by rw [add_apply,smul_apply,smul_apply,hv,hv',smul_zero,smul_zero,zero_add]⟩

theorem AllSingular.link [Infinite K] (h : AllSingular A B) (hs : ∀ x y, A x y = A y x)
    (hs' : ∀ x y, B x y = B y x) (hd : finrank K V ≤ 4) (he : Essential A B) :
    ∃ x y, Link A B x y := by
  have ht : Function.Injective (fun i : Fin 5 ↦ Infinite.natEmbedding K i.val) :=
    (Infinite.natEmbedding K).injective.comp Fin.val_injective
  exact five_link hs hs' hd he ht ((five_iff hs hs' hd ht).mp h)

end FiniteHilbert.SingularPencil
