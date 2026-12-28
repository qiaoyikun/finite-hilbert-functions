import FiniteHilbert.FlagSteps
import FiniteHilbert.Stack

/-!
# Counting paths through consecutive layers

The first step either crosses to the linked vertex or lies entirely
in the upper layer. The lower interval of a vertex in the second
layer does not change.
-/

noncomputable section
namespace FiniteHilbert.Flags

open Glue

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

def belowLower (f : Link P Q) (b : Q) :
    Set.Iio b ≃o Set.Iio (Glue.lower b : Glue f) where
  toFun x := ⟨Glue.lower x.val,lower_lt.mpr x.property⟩
  invFun
    | ⟨upper _,ha⟩ => (not_back ha.le).elim
    | ⟨Glue.lower a,ha⟩ => ⟨a,lower_lt.mp ha⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a|a,ha⟩
    · exact (not_back ha.le).elim
    · rfl
  map_rel_iff' := Iff.rfl

theorem ways_lower (f : Link P Q) (b : Q) : ways (Glue.lower b : Glue f) = ways b :=
  Nat.card_congr (Flag.map (belowLower f b).symm)

theorem children_upper (f : Link P Q) (a : P) :
    children (upper a : Glue f) = insert (Glue.lower (f.send a)) (upper '' children a) := by
  ext z
  cases z <;> simp [children,upper_cov,cross_cov]

theorem ways_upper [Finite P] [Finite Q] (f : Link P Q) (a : P) :
    ways (upper a : Glue f) = ways (f.send a) +
      total (children a) (fun y ↦ ways (upper y : Glue f)) := by
  have h : ¬ IsMin (upper a : Glue f) :=
    not_isMin_iff.mpr ⟨Glue.lower (f.send a),cross_lt.mpr le_rfl⟩
  rw [ways_step h,children_upper,total_insert (by simp),ways_lower,
    total_image _ (fun _ _ h ↦ upper.inj h)]
  rfl

theorem prepend_ways [Finite P] {p : P} {q : Q} (S : Stack q) (f : Link P Q)
    (hp : IsTop p) (h : f.send p = q) (a : P) :
    ways ((S.prepend f hp h).first.send a) = ways (S.first.send (f.send a)) +
      total (children a) (fun y ↦ ways ((S.prepend f hp h).first.send y)) :=
  ways_upper (⟨S.first.send ∘ f.send, S.first.strict.comp f.strict⟩ : Link P S.V) a

end FiniteHilbert.Flags
