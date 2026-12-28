import FiniteHilbert.AtomPermutations

/-!
# Compatible choices of bijections on the maximal vertices

Number each infinite exact neighbourhood by the ground field,
using just zero on a singleton. Transport at fixed number then
commutes with composition of permutations on the labels.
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

def palette (k : Subfield ℂ) (n : ℕ∞) : Set k :=
  if n = ⊤ then Set.univ else if n = 1 then {0} else ∅

theorem exists_numbering (J : Finset ℕ) :
    Nonempty (↥(exactSet h J) ≃ ↥(palette k (exactSet h J).encard)) := by
  by_cases ht : (exactSet h J).encard = ⊤
  · obtain ⟨f⟩ := exact_large h ht
    rw [palette,if_pos ht]
    exact ⟨f.trans (Equiv.Set.univ _).symm⟩
  by_cases hs : (exactSet h J).encard = 1
  · obtain ⟨a,ha⟩ := Set.encard_eq_one.mp hs
    rw [palette,if_neg ht,if_pos hs,ha]
    exact ⟨(Equiv.Set.singleton.{1} _).trans (Equiv.Set.singleton _).symm⟩
  have hz : (exactSet h J).encard = 0 := by
    rw [exact_card] at ht hs ⊢
    split_ifs at * <;> simp_all
  rw [palette,if_neg ht,if_neg hs, Set.encard_eq_zero.mp hz]
  exact ⟨(Equiv.Set.empty _).trans (Equiv.Set.empty _).symm⟩

def numbering (J : Finset ℕ) : ↥(exactSet h J) ≃ ↥(palette k (exactSet h J).encard) :=
  (exists_numbering h J).some

def number {J : Finset ℕ} (x : ↥(exactSet h J)) : k := (numbering h J x).val

theorem number_unique {I J : Finset ℕ} {x : ↥(exactSet h I)} {y : ↥(exactSet h J)}
    (he : I = J) (hn : number h x = number h y) : x.val = y.val := by
  subst J
  exact congrArg Subtype.val ((numbering h I).injective (Subtype.ext hn))

variable {p : Equiv.Perm ℕ} (ht : permitted d p)

def consistent (ht : permitted d p) : Matching h h p :=
  fun J ↦
    let f := (permitted_matching h h ht (Equiv.refl k)).some J
    let e := congrArg (palette k) (Set.encard_congr f)
    ((numbering h J).trans (Equiv.setCongr e)).trans (numbering h (J.image p)).symm

theorem consistent_number (x : ↥(exactSet h J)) :
    number h (consistent h ht J x) = number h x := by
  simp [number,consistent]

end FiniteHilbert.BinaryForms.Common
