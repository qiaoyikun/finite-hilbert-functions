import FiniteHilbert.EssentialMinorSizes

/-! Polar recognition requires precisely the same sizes. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SingularPencil FiniteHilbert.Segre.MinorSharp
namespace FiniteHilbert.SymSq.Minors

variable {n k m : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]} {S : Set ℕ}

def RecognizesDual (n m : ℕ) (S : Set ℕ) : Prop :=
  ∀ {A B : Projection n 2} {a b : Classes [1,n,2]} {x y : Classes [1,n,m]},
    DualPair a x → DualPair b y → law A ∈ orbit a → law B ∈ orbit b →
      a ∉ locus n → b ∉ locus n → (x = y ↔ ∃ w, Selected A B S w)

theorem recognizes_dual (hn : 0 < n) (hm : 0 < m) (hs : 2 + m = monomialCount n 2) :
    RecognizesDual n m S ↔ Recognizes n S := by
  constructor
  · intro h A B a b ha hb hf hg
    obtain ⟨x,hx⟩ := dual_exists hn hm hs a
    obtain ⟨y,hy⟩ := dual_exists hn hm hs b
    rw [← h hx hy ha hb hf hg]
    constructor
    · rintro rfl; exact hx.unique hy
    rintro rfl; exact hx.symm.unique hy.symm
  intro h A B a b x y hx hy ha hb hf hg
  rw [← h ha hb hf hg]
  constructor
  · rintro rfl; exact hx.symm.unique hy.symm
  rintro rfl; exact hx.unique hy

theorem recognizes_dual_iff (hn : 2 ≤ n) (hm : 0 < m) (hs : 2 + m = monomialCount n 2) :
    RecognizesDual n m S ↔ ∀ k, required n k → k ∈ S :=
  (recognizes_dual (by omega) hm hs).trans (recognizes_iff hn)

end FiniteHilbert.SymSq.Minors
