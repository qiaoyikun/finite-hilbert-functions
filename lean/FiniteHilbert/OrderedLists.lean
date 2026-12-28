import FiniteHilbert.OrderedInvariant
import FiniteHilbert.RootBag
import FiniteHilbert.MarkedRecover

/-! Each ordered projective class in the set of reorderings has the same
size. A permutation matching two marks identifies the products at those slots. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}

def reorderings (u : Vec d) : Finset (Vec d) :=
  Finset.univ.image fun π : Equiv.Perm (Fin d) ↦ u ∘ π

def lists (u : Vec d) (t : Index d → ℂ) : Finset (Vec d) :=
  (reorderings u).filter fun v ↦ invariant v = t

def size (u : Vec d) := (lists u (invariant u)).card

theorem mem_reorderings : v ∈ reorderings u ↔ ∃ π : Equiv.Perm (Fin d), v = u ∘ π := by
  simp [reorderings,eq_comm]

theorem mem_lists : v ∈ lists u t ↔ v ∈ reorderings u ∧ invariant v = t :=
  Finset.mem_filter

theorem lists_self (u : Vec d) : u ∈ lists u (invariant u) :=
  mem_lists.mpr ⟨mem_reorderings.mpr ⟨Equiv.refl _,rfl⟩,rfl⟩

theorem size_pos (u : Vec d) : 0 < size u := Finset.card_pos.mpr ⟨_,lists_self u⟩

theorem perm_injective (π : Equiv.Perm (Fin d)) :
    Function.Injective (fun v : Vec d ↦ v ∘ π) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (π.symm i)

theorem mem_permute (hv : v ∈ reorderings u) (π : Equiv.Perm (Fin d)) :
    v ∘ π ∈ reorderings u := by
  obtain ⟨τ,rfl⟩ := mem_reorderings.mp hv
  exact mem_reorderings.mpr ⟨π.trans τ,rfl⟩

theorem image_lists (hv : v ∈ lists u s) (π : Equiv.Perm (Fin d))
    (ht : invariant (v ∘ π) = t) :
    (lists u s).image (fun y ↦ y ∘ π) = lists u t := by
  obtain ⟨_,rfl⟩ := mem_lists.mp hv
  subst t
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact mem_lists.mpr ⟨mem_permute (mem_lists.mp hz).1 π,
      reindex_of_eq (mem_lists.mp hz).2 π⟩
  intro hy
  obtain ⟨hy',he⟩ := mem_lists.mp hy
  refine Finset.mem_image.mpr ⟨y ∘ π.symm,mem_lists.mpr ⟨mem_permute hy' _,?_⟩,?_⟩
  · simpa [Function.comp_def] using reindex_of_eq he π.symm
  simp [Function.comp_def]

theorem lists_card (hv : v ∈ lists u s) : (lists u s).card = size u := by
  obtain ⟨hv',rfl⟩ := mem_lists.mp hv
  obtain ⟨π,rfl⟩ := mem_reorderings.mp hv'
  rw [← image_lists (lists_self u) π rfl,Finset.card_image_of_injective _ (perm_injective π)]
  rfl

theorem product_at (hv : v ∈ lists u s) (hw : w ∈ lists u t)
    (he : Marked.vector v i = Marked.vector w j) (f : ℂ → ℂ) :
    (∏ z ∈ lists u s, f (z i)) = ∏ z ∈ lists u t, f (z j) := by
  obtain ⟨π,hπ,rfl⟩ := Marked.same_vector.mp he
  have h := (invariant_eq.mpr hπ).symm.trans (mem_lists.mp hv).2
  rw [← image_lists hw π h,Finset.prod_image (perm_injective π).injOn]
  rfl

end FiniteHilbert.BinaryForms.Ordered
