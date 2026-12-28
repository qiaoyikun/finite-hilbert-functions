import FiniteHilbert.SegreClassification
import FiniteHilbert.SegreScoreChange

/-! The numerical classification in size four fails already in size five. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Five

open scoped Classical

def left : Lists 5 :=
  ⟨[(0,2),(0,1),(1,1),(1,1)],⟨by simp,fun t ↦ by simp; split_ifs <;> omega⟩,rfl⟩

def right : Lists 5 :=
  ⟨[(0,2),(1,1),(1,1),(1,1)],⟨by simp,fun t ↦ by simp; split_ifs <;> omega⟩,rfl⟩

theorem different : ¬Match left.val right.val := by
  rintro ⟨a,b,c,d,he,hp,h⟩
  have hm : (move a b c d 0,2) ∈ right.val := h.mem_iff.mp List.mem_cons_self
  simp [right] at hm
  have ht := total_move he hp (x := 0) (hp (0,2) List.mem_cons_self)
  have hk : total (moved left.val a b c d) = total right.val :=
    funext fun _ ↦ (h.map _).sum_eq
  rw [hk,hm] at ht
  norm_num [left,right] at ht

theorem collision :
    score left.val = (7,13) ∧ score right.val = (7,13) ∧ left.classOf ≠ right.classOf :=
  ⟨by norm_num [left],by norm_num [right],fun h ↦ different ((left.eq_iff right).mp h)⟩

end FiniteHilbert.Segre.Five
