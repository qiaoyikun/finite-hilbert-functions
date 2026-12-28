import FiniteHilbert.ForceExceptions

/-! All but possibly the last choice must be available in the ordinary part. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Diagrams
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} {S : Set (Classes H)} {m n : ℕ}
variable (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)

/-- Extra ordinary vertices needed in addition to all exceptions. -/
def demand (H : HF) (n : ℕ) : ℕ :=
  if (exceptionalTop H).ncard = 0 then n else n - 1

def minimum (H : HF) (n : ℕ) := (regular H)ᶜ.ncard + demand H n

theorem selected_below (hs : (regular H)ᶜ ⊆ S) : (topLevel H)ᶜ ⊆ S :=
  fun _ he ↦ hs fun hx ↦ he hx.2

theorem regular_count (hs : (regular H)ᶜ ⊆ S) (hf : S.Finite) :
    (regular H)ᶜ.ncard + (S ∩ regular H).ncard = S.ncard := by
  have he := Set.ncard_diff_add_ncard_of_subset hs hf
  rwa [Set.diff_eq,compl_compl,add_comm] at he

include h hp

theorem repetitions (ht : Tests S n) (hm : m+1 ≤ n) :
    ∃ g : Fin m → Classes H, Function.Injective g ∧ (∀ i, g i ∈ S) ∧
      (∀ i, g i ∈ topLevel H) ∧ ∀ i k, ∀ z ∈ S, z < g i ↔ z < g k := by
  obtain ⟨f,hi,hf⟩ := pick_many (h.infinite_regular hp) m
  obtain ⟨g,hg,hs,hl,he⟩ := ht.repetitions hm hi (fun i ↦ top_iff_law.mp (hf i).2)
    (fun i k ↦ (regular_cone (hf k) (hf i).2).mp (hf i))
  exact ⟨g,hg,hs,fun i ↦ top_iff_law.mpr (hl i),he⟩

theorem count_ordinary (ht : Tests S n) (hs : (regular H)ᶜ ⊆ S) (hf : S.Finite)
    (hn : (exceptionalTop H).ncard + 2 ≤ n) : demand H n ≤ (S ∩ regular H).ncard := by
  rw [demand]
  split
  next hz =>
    obtain ⟨g,hg,hs',hl⟩ := h.level_sample hp ht
    apply count_le hg (hf.inter_of_left _)
    intro i
    refine ⟨hs' i,by_contra fun hbad ↦ ?_⟩
    have he : exceptionalTop H = ∅ := (Set.ncard_eq_zero (h.finite_exceptionalTop hp)).mp hz
    exact (Set.eq_empty_iff_forall_notMem.mp he (g i)) ⟨hl i,hbad⟩
  obtain ⟨g,hg,hs',hl,he⟩ := h.repetitions hp ht (m := n-1) (by omega)
  obtain ⟨i,hi⟩ := hit_ordinary (h.finite_exceptionalTop hp) (by omega) hg hl
  exact count_le hg (hf.inter_of_left _) fun k ↦
    ⟨hs' k,(regular_cone hi (hl k)).mpr (match_full (selected_below hs) (he k i))⟩

end FiniteHilbert.Terminal.Shape
