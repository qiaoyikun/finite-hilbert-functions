import FiniteHilbert.AtomTriples

/-!
# Permutation of the atoms induced by a diagram isomorphism

Use natural indices and extend by the identity outside the valid range.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T)

theorem atom_image (hi : Valid d i) :
    ∃ j, ∃ hj : Valid d j, q (atom h hi) = atom g hj := by
  have hd : 0 < d := by unfold Valid at hi; omega
  apply exists_atom g hd
  rw [← bottom_eq h g hd hd q]
  exact (apply_covBy_apply_iff q).mpr (atom_arrow h hd hi)

def index (i : ℕ) := if hi : Valid d i then (atom_image h g q hi).choose else i

theorem index_valid (hi : Valid d i) : Valid d (index h g q i) := by
  rw [index,dif_pos hi]
  exact (atom_image h g q hi).choose_spec.choose

theorem map_atom (hi : Valid d i) :
    q (atom h hi) = atom g (index_valid h g q hi) := by
  have he := (atom_image h g q hi).choose_spec.choose_spec
  simpa [index,hi] using he

theorem index_symm (i : ℕ) : index g h q.symm (index h g q i) = i := by
  by_cases hi : Valid d i
  · have he := map_atom g h q.symm (index_valid h g q hi)
    rw [← map_atom h g q hi,OrderIso.symm_apply_apply] at he
    exact D.two_inj (index_valid g h q.symm (index_valid h g q hi)) hi
      (congrArg Subtype.val he.symm)
  simp [index,hi]

def action : Equiv.Perm ℕ where
  toFun := index h g q
  invFun := index g h q.symm
  left_inv := index_symm h g q
  right_inv := index_symm g h q.symm

theorem index_inj : Function.Injective (index h g q) := (action h g q).injective

theorem index_ne (hne : i ≠ j) : index h g q i ≠ index h g q j :=
  (index_inj h g q).ne hne

theorem colour_map (hi : Valid d i) (ha : Valid d a) (hb : Valid d b)
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    colour d (i+a+b) = colour d (index h g q i + index h g q a + index h g q b) := by
  rw [← triple_size h hi ha hb hia hib hab,triple_congr q,map_atom h g q hi,
    map_atom h g q ha,map_atom h g q hb]
  exact triple_size g _ _ _ (index_ne h g q hia) (index_ne h g q hib) (index_ne h g q hab)

theorem colour_strict {x y : ℕ} (hx : x ≤ d) (hy : d ≤ y) (hxy : x < y) :
    colour d y < colour d x := by
  unfold colour
  split_ifs <;> first | omega | simp

theorem colour_anti {x y : ℕ} (hxy : x ≤ y) : colour d y ≤ colour d x := by
  unfold colour
  split_ifs <;> first | omega | simp

theorem compare_indices (hi : Valid d i) (hj : Valid d j)
    (ha : Valid d a) (hb : Valid d b) (hij : i < j)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b)
    (hs : i+a+b ≤ d) (ht : d ≤ j+a+b) :
    index h g q i < index h g q j := by
  have he := colour_strict hs ht (by omega)
  rw [colour_map h g q hi ha hb hia hib hab, colour_map h g q hj ha hb hja hjb hab] at he
  by_contra! hle
  exact he.not_ge (colour_anti (by omega))

end FiniteHilbert.BinaryForms.Common
