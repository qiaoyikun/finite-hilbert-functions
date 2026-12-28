import FiniteHilbert.LongScalarSources
import FiniteHilbert.LongScalarModality

/-! Sharp upper bound for the parameters on an incoming family. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
open FiniteHilbert.Moduli FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

variable {j : ℕ}

open scoped Classical

def sourceBound (d j : ℕ) := max (j-2) (d-2-j-1)

theorem support_card (u : Vec r) : (Set.range u).ncard = distinct u := by
  have he : Set.range u = (support u : Set ℂ) := by ext z; simp [Set.mem_range]
  rw [he]
  simp [distinct]

theorem card_with_mult (u : Vec r) (i : Fin r) : distinct u ≤ r - mult u i + 1 := by
  let T := (BinaryForms.block u i)ᶜ
  have hs : support u ⊆ insert (u i) (T.image u) := by
    intro z hz
    obtain ⟨k,rfl⟩ := mem_support.mp hz
    rw [Finset.mem_insert]
    exact or_iff_not_imp_left.mpr fun h ↦
      Finset.mem_image.mpr ⟨k,Finset.mem_compl.mpr (mt mem_block.mp h),rfl⟩
  have hh : T.card = r - mult u i := by rw [Finset.card_compl,Fintype.card_fin]; rfl
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hh.le) _))

theorem count_source_le (k : Subfield ℂ) (hp : 0 < j) (hj : j ≤ d-2)
    {a : Classes (hilbert d e)} (h : Arrow a (monoClass hd hl.le j)) :
    count k a ≤ sourceBound d j := by
  obtain ⟨r,u,hr,hu,he,rfl⟩ := (source_iff hd hl hp hj).mp h
  have ht := count_le_distinct hd hl k hr u
  rw [support_card] at ht
  rw [sourceBound]
  rcases mem_exponents.mp he with rfl|⟨i,rfl⟩
  · have hb := distinct_le u
    omega
  have hb := card_with_mult u i
  omega

end FiniteHilbert.LongScalar
