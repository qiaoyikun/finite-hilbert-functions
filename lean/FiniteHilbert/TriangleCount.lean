import FiniteHilbert.SignedForms

/-!
# Upper-triangular entries, with and without the diagonal
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}

def triangle (n : ℕ) (s : Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ if s then p.1 < p.2 else p.1 ≤ p.2

theorem triangle_count (n : ℕ) :
    2 * (triangle n false).card = n^2+n ∧
    2 * (triangle n true).card + n = n^2 := by
  let F := fun s ↦ (triangle n s).image Prod.swap
  have hm (p : Fin n × Fin n) (s : Bool) : p ∈ F s ↔ p.swap ∈ triangle n s := by
    rw [show F s = _ from rfl,Finset.mem_image]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    exact fun hp ↦ ⟨_,hp,rfl⟩
  have hc (s : Bool) := Finset.card_union_add_card_inter (triangle n s) (F s)
  have hF (s : Bool) : (F s).card = (triangle n s).card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  constructor
  · have hu : triangle n false ∪ F false = Finset.univ := by
      ext p
      rw [Finset.mem_union,hm]
      simp only [triangle,Finset.mem_filter,Finset.mem_univ,true_and,Prod.fst_swap,
        Prod.snd_swap,Bool.false_eq_true,if_false,iff_true]
      exact le_total _ _
    have hi : triangle n false ∩ F false = Finset.univ.diag := by
      ext p
      rw [Finset.mem_inter,hm]
      simp [triangle]
      omega
    have := hc false
    rw [hu,hi,hF,Finset.diag_card,Finset.card_univ,Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin,← sq] at this
    omega
  have hu : triangle n true ∪ F true = Finset.univ.offDiag := by
    ext p
    rw [Finset.mem_union,hm]
    simp [triangle]
  have hi : triangle n true ∩ F true = ∅ := by
    ext p
    rw [Finset.mem_inter,hm]
    simp [triangle]
    omega
  have := hc true
  rw [hu,hi,hF,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,
    Finset.card_empty,← sq] at this
  have : n ≤ n^2 := by nlinarith
  omega

end FiniteHilbert.Terminal.Quadrics
