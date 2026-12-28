import FiniteHilbert.CommonCounts
import FiniteHilbert.SplitValencies

/-! Two distinct upper covers of the pure power have just one
common source exactly for the last two indices in even degree.
In all other cases they have a whole base field of sources. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}
open Presentation Parameters Descent
variable {H : HF} (D : Diagram H d) {x y : Classes H}
variable {k : Subfield ℂ} {S : Set (Classes H)}
variable {i j : ℕ} {G : HF} {e : ℕ} {T : Set (Classes G)} {L : Subfield ℂ}
variable {D} {E : Diagram G e} (h : FieldVertices D k S) (g : FieldVertices E L T)

def bottom (hd : 0 < d) (h : FieldVertices D k S) : S :=
  ⟨D.one,h.split (D.split_few k (u := pure d) (by rw [pure_count hd]; decide))⟩

def atom (h : FieldVertices D k S) (hi : Valid d i) : S :=
  ⟨D.twoPoint i,h.split (D.split_few k (u := pair d i) (by rw [pair_count hi]; decide))⟩

theorem atom_arrow (hd : 0 < d) (hi : Valid d i) :
    Arrow (atom h hi) (bottom hd h) :=
  (D.induced_arrow hd h.split _ _).mpr ((D.arrow_one hd _).mpr (pair_count hi))

theorem atom_ne (hi : Valid d i) (hj : Valid d j) (hne : i ≠ j) :
    atom h hi ≠ atom h hj := fun he ↦ hne (D.two_inj hi hj (congrArg Subtype.val he))

theorem exists_atom (hd : 0 < d) {a : S} (ha : Arrow a (bottom hd h)) :
    ∃ i, ∃ hi : Valid d i, a = atom h hi := by
  have ha' : Arrow a.val D.one := (D.induced_arrow hd h.split a (bottom hd h)).mp ha
  obtain ⟨u,hu⟩ := D.onto a.val
  rw [← hu,D.arrow_one hd] at ha'
  let l : Fin d := ⟨0,hd⟩
  have hl : minor u l ∈ sizes u := mem_sizes.mpr ⟨l,rfl⟩
  have hi : Valid d (minor u l) := Diagram.lower_labels ha'.ge hl
  exact ⟨_,hi,Subtype.ext (hu.symm.trans ((D.two_iff hi u).mpr ⟨ha',hl⟩))⟩

def joint {α : Type*} [PartialOrder α] (a b : α) : Set α :=
  {x | Arrow x a ∧ Arrow x b}

theorem labels_pair (hi : Valid d i) (hj : Valid d j) : Labels d {i,j} :=
  fun l hl ↦ by simp only [Finset.mem_insert,Finset.mem_singleton] at hl; rcases hl with rfl|rfl <;> assumption

def jointEquiv (hi : Valid d i) (hj : Valid d j) :
    ↥(joint (atom h hi) (atom h hj)) ≃ ↥(sources D {i,j} ∩ S) :=
  restrictEquiv (p := fun x ↦ x ∈ sources D {i,j})
    (q := fun x ↦ Arrow x (atom h hi) ∧ Arrow x (atom h hj)) fun x ↦ by
      have hd : 0 < d := by unfold Valid at hi; omega
      dsimp only
      rw [D.induced_arrow hd h.split,D.induced_arrow hd h.split,
        arrows_iff D (labels_pair hi hj) (by simp)]
      simp [atom]

theorem pair_bounds (hi : Valid d i) (hj : Valid d j) (hne : i ≠ j) :
    demand {i,j} ≤ d ∧ 3 ≤ capacity d {i,j} ∧
      (capacity d {i,j} = 3 ↔ i+j+1 = d) := by
  unfold Valid at hi hj
  simp only [capacity,demand,Finset.card_pair hne,Finset.sum_pair hne]
  omega

theorem joint_size (hi : Valid d i) (hj : Valid d j) (hne : i ≠ j) :
    (joint (atom h hi) (atom h hj)).encard = if i+j+1 = d then 1 else ⊤ := by
  obtain ⟨hw,hs,he⟩ := pair_bounds hi hj hne
  rw [Set.encard_congr (jointEquiv h hi hj),size D h (labels_pair hi hj),
    if_pos ⟨hw,hs⟩]
  simp only [he]

theorem joint_large (hi : Valid d i) (hj : Valid d j) (hne : i ≠ j) (hl : i+j+1 < d) :
    Nonempty (↥(joint (atom h hi) (atom h hj)) ≃ k) := by
  obtain ⟨hw,hs,he⟩ := pair_bounds hi hj hne
  obtain ⟨e⟩ := large D h (labels_pair hi hj) hw (by omega)
  exact ⟨(jointEquiv h hi hj).trans e⟩

theorem same_size (hi : Valid d i) :
    (joint (atom h hi) (atom h hi)).encard =
      if d-i = 1 then 0 else if d-i = 2 then 1 else ⊤ := by
  have hd : 0 < d := by unfold Valid at hi; omega
  have he := congrArg Prod.fst ((D.valencies_over hd h.split h.algebraic (atom h hi)).trans
    (D.valencies_two hi))
  simpa only [joint,and_self] using he

theorem bottom_size (hd : 0 < d) :
    {x : S | Arrow x (bottom hd h)}.encard = ↑(d/2) :=
  congrArg Prod.fst ((D.valencies_over hd h.split h.algebraic (bottom hd h)).trans
    (D.valencies_one hd))

end FiniteHilbert.BinaryForms.Common
