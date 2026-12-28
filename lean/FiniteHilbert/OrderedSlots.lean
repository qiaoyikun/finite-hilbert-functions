import FiniteHilbert.OrderedChange
import FiniteHilbert.MarkSwaps

/-! The slots choose representatives of distinct marked classes.
No uniqueness of the representing support points is needed. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}

structure Family (L : Subfield ℂ) (u : Vec d) (B : Finset (Vec (d+1))) : Prop where
  occurs : ∀ z ∈ B, ∃ i, Marked.vector u i = z
  stable : ∀ σ, Fixes L ∅ σ → ∀ z ∈ B, σ ∘ z ∈ B

def Family.representative (h : Family L u B) (z : ↥B) := (h.occurs z z.property).choose

theorem Family.chosen (h : Family L u B) (z : ↥B) :
    Marked.vector u (h.representative z) = z.val :=
  (h.occurs z z.property).choose_spec

def Family.perm (h : Family L u B) (hs : Fixes L ∅ σ) : Equiv.Perm ↥B :=
  let f (z : ↥B) : ↥B := ⟨_,h.stable σ hs z.val z.property⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i ↦ σ.injective (congrFun (congrArg Subtype.val he) i))
  Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩

abbrev Places (q r : ℕ) := Fin q ⊕ (Fin r ⊕ Fin r)

theorem places_card (q r : ℕ) : Fintype.card (Places q r) = q + 2*r := by
  simp [Places,two_mul]

abbrev Layout (B : Finset (Vec (d+1))) (q r : ℕ) := Places q r ≃ ↥B

def layout (h : B.card = q + 2*r) : Layout B q r :=
  Fintype.equivOfCardEq (by rw [places_card,Fintype.card_coe,h])

theorem Family.marked (h : Family L u B) (e : Layout B q r) (ht : t ∈ conjugates L (invariant u))
    (hv : v ∈ lists u t) :
    ∃ f : Layout B q r, ∀ i, Marked.vector v (h.representative (e i)) = (f i).val := by
  obtain ⟨σ,hs,rfl⟩ := ht
  refine ⟨e.trans (h.perm hs),fun i ↦ ?_⟩
  rw [mark_eq hv,h.chosen]
  rfl

theorem Family.inj (h : Family L u B) (e : Layout B q r)
    (ht : t ∈ conjugates L (invariant u)) (hv : v ∈ lists u t) :
    Function.Injective (v ∘ h.representative ∘ e) := by
  obtain ⟨f,hf⟩ := h.marked e ht hv
  intro a b hab
  apply f.injective
  apply Subtype.ext
  rw [← hf,← hf]
  exact Marked.same_point hab

def denominator (M : Change u σ) (h : Family L u B) :=
  ∏ b : ↥B, ∏ v ∈ lists u (invariant u), M.bot (v (h.representative b))

theorem denominator_ne (M : Change u σ) (h : Family L u B) : denominator M h ≠ 0 := by
  unfold denominator
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr
    fun _ hv ↦ M.bot_list (mem_lists.mp hv).1 _

theorem common_denominator (O : Orbit L u) (M : Change u σ) (h : Family L u B)
    (e : Layout B q r) (t : ↥O.keys) :
    (∏ v ∈ lists u t.val, ∏ i, M.bot (v (h.representative (e i)))) = denominator M h := by
  obtain ⟨v,hv⟩ := O.occurs _ t.property
  obtain ⟨f,hf⟩ := h.marked e (O.mem.mp t.property) hv
  rw [Finset.prod_comm,denominator]
  apply Fintype.prod_equiv f
  intro i
  exact product_at hv (lists_self u) ((hf i).trans (h.chosen (f i)).symm) M.bot

end FiniteHilbert.BinaryForms.Ordered
