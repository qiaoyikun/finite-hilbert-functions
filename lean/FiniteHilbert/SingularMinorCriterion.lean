import FiniteHilbert.SingularReadout
import FiniteHilbert.SharedMinorTest

/-! Sufficiency for arbitrary complex singular pencils, using each minor line separately. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {A B : Projection 4 2} {x y : Classes [1,4,2]}

def rank₂ (F : Forms 2) : ℕ := qrank (coefficients (probe two F))
def rank₃ (F : Forms 2) : ℕ := qrank (hessian (probe three F))

theorem read_singular (ha : law A ∈ orbit x) (hx : x ∈ SingularPencil.locus 4)
    {q c : ℕ} (h₂ : Reading x 2 rank₂ q) (h₃ : Reading x 3 rank₃ c) :
    x = fixed (sing (chooseSingular (width A 2) (width A 3) q c)) := by
  obtain ⟨j,rfl⟩ := (singular_iff x).mp hx
  rw [← fixed_sing] at ha h₂ h₃ ⊢
  have hw := fixed_width ha
  have hr : width A 2 = (fixedRanks (sing j)).1 := congrArg Prod.fst hw
  have hs : width A 3 = (fixedRanks (sing j)).2 := congrArg Prod.snd hw
  rw [hr,hs]
  suffices chooseSingular (fixedRanks (sing j)).1 (fixedRanks (sing j)).2 q c = j by rw [this]
  clear ha hw hr hs hx
  revert h₂ h₃
  refine Fin.cases (by intros; rfl) (fun i h₂ h₃ ↦ ?_) j
  apply sing_table
  · intro hi
    obtain ⟨P,hp,he⟩ := h₃
    obtain ⟨F,hf,hn,rfl⟩ := he ((congrArg Prod.snd (fixed_width hp)).trans (ternary_three i hi))
    exact cubic_type hi hp hf hn
  · intro hi
    obtain ⟨P,hp,he⟩ := h₂
    obtain ⟨F,hf,hn,rfl⟩ := he ((congrArg Prod.fst (fixed_width hp)).trans (ternary_two i hi))
    exact quadratic_type hi hp hf hn

theorem singular_unique (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (hx : x ∈ SingularPencil.locus 4) (hy : y ∈ SingularPencil.locus 4)
    (h₂ : Matches A B 2) (h₃ : Matches A B 3) : x = y := by
  obtain ⟨q,hq,hq'⟩ := h₂.share ha hb rank₂
  obtain ⟨c,hc,hc'⟩ := h₃.share ha hb rank₃
  rw [read_singular ha hx hq hc,read_singular hb hy hq' hc',h₂.1,h₃.1]

end FiniteHilbert.Segre.Four.Probe
