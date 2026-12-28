import FiniteHilbert.ReplaceBlockRoot

/-! Projective changes preserve the global multiset of lengths. -/
noncomputable section
open scoped Classical
namespace FiniteHilbert.Segre.LocalTest

variable {n m b : ℕ} {P Q : Blocks ℂ} {t z : ℂ} {L M : List ℕ} {mode : Bool}

theorem lengths (h : Match P Q) : (P.map Prod.snd).Perm (Q.map Prod.snd) := by
  obtain ⟨a,b,c,d,_,_,he⟩ := h
  simpa [moved,Function.comp_def] using he.map Prod.snd

theorem Contrast.separates (h : Contrast n m b mode L M) (P : Blocks ℂ) (t : ℂ) :
    ¬ Match (replace P t L) (replace P t M) := by
  intro he
  apply h.not_perm
  apply (List.perm_append_right_iff ((rest P t).map Prod.snd)).mp
  simpa [replace,atRoot,Function.comp_def] using lengths he

end FiniteHilbert.Segre.LocalTest
