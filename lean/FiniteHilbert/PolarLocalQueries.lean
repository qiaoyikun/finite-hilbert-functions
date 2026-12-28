import FiniteHilbert.EssentialLocalQueries
import FiniteHilbert.EssentialMinorSizes

/-! Pass sharpness to the polar output and isolate the size-two exception. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
open FiniteHilbert.RegularPencil FiniteHilbert.Congruence FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre.LocalTest

variable {n k b m : ℕ} {A B D : Projection n 2} {x y : Classes [1,n,2]}
variable {P Q : Blocks ℂ} {t z : ℂ} {L M : List ℕ} {mode : ℂ → Bool}
variable {S : Finset ℂ} {X : Σ _ : ℂ, ℕ}

def SeparatesPolar (D : Projection n 2) (m : ℕ) (mode : ℂ → Bool)
    (C : Finset (Σ _ : ℂ, ℕ)) : Prop :=
  ∀ (U V : Fiber D) {a b : Classes [1,n,m]}, DualPair U.algebraClass a →
    DualPair V.algebraClass b → (∀ X ∈ C, value U mode X = value V mode X) → a = b

theorem polar_equiv (hn : 0 < n) (hm : 0 < m) (he : 2+m = monomialCount n 2)
    (mode : ℂ → Bool) (C : Finset (Σ _ : ℂ, ℕ)) :
    SeparatesPolar D m mode C ↔ Separates D mode C := by
  constructor
  · intro h U V hv
    obtain ⟨a,ha⟩ := dual_exists hn hm he U.algebraClass
    obtain ⟨b,hb⟩ := dual_exists hn hm he V.algebraClass
    obtain rfl := h U V ha hb hv
    exact ha.symm.unique hb.symm
  intro h U V a b ha hb hv
  exact ha.unique ((h U V hv).symm ▸ hb)

theorem essential_polar (hn : 3 ≤ n) (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (hm : 0 < m) (he : 2+m = monomialCount n 2)
    (mode : ℂ → Bool) (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0)
    {C : Finset (Σ _ : ℂ, ℕ)} (hc : C ⊆ queries D S) :
    SeparatesPolar D m mode C ↔ C = queries D S :=
  (polar_equiv (by omega) hm he mode C).trans (essential hn g hd mode hs hc)

theorem size_two {D : Projection 2 2} (mode : ℂ → Bool) : Separates D mode ∅ := by
  intro U V _
  have hr (Z : Fiber D) : Z.algebraClass ∉ locus 2 :=
    fun e ↦ (regular_at Z.pencil first).mp Z.regular
      (congrFun ((determinant_zero Z.realized).mpr e) _)
  have hu : Recognizes 2 {2} := recognizes_two.mpr (Set.mem_singleton _)
  apply (hu U.realized V.realized (hr U) (hr V)).mpr
  refine ⟨_,selected_refl ?_⟩
  intro i hi
  rw [Set.mem_singleton_iff.mp hi,U.line,V.line]

end FiniteHilbert.Segre.LocalTest
