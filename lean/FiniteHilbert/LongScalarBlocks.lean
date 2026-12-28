import FiniteHilbert.LongScalarModality
import FiniteHilbert.LongScalarTargets

/-! Root lists with a prescribed block of zeros and freely varying remaining entries. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
open FiniteHilbert.Moduli FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

variable {j : ℕ}

def withBlock (j : ℕ) (x : Vec r) : Vec (j + (r+1)) :=
  Fin.append (fun _ : Fin j ↦ 0) (Fin.cons 1 x)

theorem block_range (hp : 0 < j) (x : Vec r) :
    Set.range (withBlock j x) = insert 0 (insert 1 (Set.range x)) := by
  rw [← Fin.range_cons]
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases (m := j) (n := r+1) ?_ ?_ i
    · intro k
      exact .inl (Fin.append_left _ _ k)
    intro k
    exact .inr ⟨k,(Fin.append_right _ _ k).symm⟩
  rintro (rfl|⟨i,rfl⟩)
  · exact ⟨_,Fin.append_left (fun _ : Fin j ↦ (0:ℂ)) (Fin.cons 1 x) ⟨0,hp⟩⟩
  exact ⟨_,Fin.append_right _ _ i⟩

theorem block_many (hp : 0 < j) (x : Vec r) : ¬Constant (withBlock j x) := by
  obtain ⟨a,ha⟩ : 0 ∈ Set.range (withBlock j x) := by simp [block_range hp]
  obtain ⟨b,hb⟩ : 1 ∈ Set.range (withBlock j x) := by simp [block_range hp]
  exact fun h ↦ zero_ne_one (ha.symm.trans ((h a b).trans hb))

theorem block_exponent (hp : 0 < j) (x : Vec r) (hx : ∀ i, x i ≠ 0) :
    j ∈ exponents (withBlock j x) := by
  let a := Fin.castAdd (r+1) (⟨0,hp⟩ : Fin j)
  let b := Fin.natAdd j (0 : Fin (r+1))
  have ha : withBlock j x a = 0 := Fin.append_left _ _ _
  have hb : BinaryForms.block (withBlock j x) a = Finset.Iio b := by
    ext i
    rw [mem_block,ha,Finset.mem_Iio]
    refine Fin.addCases (m := j) (n := r+1) ?_ ?_ i
    · intro k
      rw [withBlock,Fin.append_left]
      exact iff_of_true rfl (show k.val < j+0 by omega)
    intro k
    rw [withBlock,Fin.append_right]
    have hn : ¬ Fin.natAdd j k < b := by change ¬ j + k.val < j+0; omega
    rw [iff_false_intro hn]
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp
    simp [hx]
  exact mem_exponents.mpr (.inr ⟨a,by rw [mult,hb,Fin.card_Iio]; rfl⟩)

theorem block_count (k : Subfield ℂ) (hp : 0 < j) (hr : j+(r+1) ≤ d-2) (x : Vec r) :
    count k (algebra hd hl.le (withBlock j x)) = trSize k (Set.range x) := by
  rw [(normalized_parameters hd hl hr k (withBlock j x)
    (by simp [block_range hp]) (by simp [block_range hp])).2,block_range hp]
  have hf := Set.finite_range x
  rw [trSize_insert_eq k (hf.insert 1) (zero_mem _),trSize_insert_eq k hf (one_mem _)]

end FiniteHilbert.LongScalar
