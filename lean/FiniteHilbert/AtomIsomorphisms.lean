import FiniteHilbert.AtomLift

/-!
# All isomorphisms of terminal binary degeneration orders

The choice of bijections on the exact sets is independent for each J.
No compatibility with the projective coordinates of roots is needed.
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
variable (q : S ≃o T) {J : Finset ℕ}

abbrev Data := Σ p : {p // Admissible d p}, Matching h g p.val

theorem action_admissible : Admissible d (action h g q) := by
  intro i hi
  change index h g q i = i
  simp [index,hi]

def extract : Data h g := ⟨⟨action h g q,action_admissible h g q⟩,onExact h g q⟩

variable {h g}

def fromData (hd : 0 < d) (x : Data h g) : S ≃o T :=
  lift hd x.1.property x.2

theorem from_extract (hd : 0 < d) : fromData hd (extract h g q) = q := by
  ext x
  rcases disjunction h hd x with rfl | ⟨i,hi,rfl⟩ | ⟨J,hx⟩
  · exact congrArg Subtype.val ((lift_bottom _ _ _).trans (bottom_eq h g hd hd q).symm)
  · exact congrArg Subtype.val ((lift_atom _ _ _ hi).trans (map_atom h g q hi).symm)
  exact congrArg Subtype.val (lift_source (action_admissible h g q) (onExact h g q)
    hd ⟨x,hx⟩)

theorem action_lift (hd : 0 < d) {p : Equiv.Perm ℕ} (hp : Admissible d p)
    (f : Matching h g p) : action h g (lift hd hp f) = p := by
  ext i
  by_cases hi : Valid d i
  · have he := map_atom h g (lift hd hp f) hi
    rw [lift_atom] at he
    exact E.two_inj (index_valid h g _ hi) ((hp.valid i).mp hi) (congrArg Subtype.val he.symm)
  exact (action_admissible h g _ i hi).trans (hp _ hi).symm

theorem data_injective (hd : 0 < d) :
    Function.Injective (fromData (h := h) (g := g) hd) := by
  rintro ⟨⟨p,hp⟩,f⟩ ⟨⟨p',hp'⟩,f'⟩ he
  change lift hd hp f = lift hd hp' f' at he
  have ht : p = p' := by rw [← action_lift hd hp f,he,action_lift]
  subst p'
  have hf : f = f' := by
    funext J
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rw [← lift_source hp f hd x,← lift_source hp' f' hd x,he]
  subst f'
  rfl

def allIsos (h : FieldVertices D k S) (g : FieldVertices E K T)
    (hd : 0 < d) : (S ≃o T) ≃ Data h g where
  toFun := extract h g
  invFun := fromData hd
  left_inv q := from_extract q hd
  right_inv x := data_injective hd (from_extract (fromData hd x) hd)

end FiniteHilbert.BinaryForms.Common
