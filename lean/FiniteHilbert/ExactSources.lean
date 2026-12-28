import FiniteHilbert.FoldedTriples
import FiniteHilbert.RootWeightsRealize
import FiniteHilbert.CommonCounts

/-!
# Exact lower neighbourhoods in a terminal binary diagram

The fibre at J consists of those sources whose complete set of
outgoing arrows has labels J. Its three possible sizes can be read
from the multiplicity partitions alone.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Exact
open scoped Classical

variable {d m n : ℕ} {u v : Vec d} {J : Finset ℕ} {l r : List ℕ}
open Presentation Parameters Descent
variable {H G : HF} (D : Diagram H d) {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable {x y : Classes H}

def Fits (d : ℕ) (J : Finset ℕ) (n : ℕ) : Prop :=
  ∃ l, Parts d l ∧ n ≤ l.length ∧ folded d l = J

theorem fits_iff : Fits d J n ↔ ∃ u : Vec d, n ≤ distinct u ∧ sizes u = J := by
  constructor
  · rintro ⟨l,hp,hl,hj⟩
    obtain ⟨u,hu⟩ := realize hp.positive hp.sum
    exact ⟨u,by rw [length_of hu]; exact hl,(folded_of hu).trans hj⟩
  rintro ⟨u,hl,hj⟩
  obtain ⟨l,hp,he⟩ := exists_list u
  exact ⟨l,hp,by rw [← length_of he]; exact hl,(folded_of he).symm.trans hj⟩

def sources (J : Finset ℕ) : Set (Classes H) :=
  {x | ∃ u : Vec d, D.map u = x ∧ 3 ≤ distinct u ∧ sizes u = J}

theorem map_mem : D.map u ∈ sources D J ↔ 3 ≤ distinct u ∧ sizes u = J := by
  constructor
  · rintro ⟨v,hv,hs,hj⟩
    have hp := D.profile hv
    rw [← hp.1,← hp.sizes_eq]
    exact ⟨hs,hj⟩
  exact fun h ↦ ⟨u,rfl,h⟩

theorem nonempty : (sources D J).Nonempty ↔ Fits d J 3 := by
  rw [fits_iff]
  exact ⟨fun ⟨_,u,_,h⟩ ↦ ⟨u,h⟩,fun ⟨u,h⟩ ↦ ⟨_,u,rfl,h⟩⟩

theorem forced (h₄ : ¬ Fits d J 4) (hu : D.map u ∈ sources D J) :
    distinct u = 3 := by
  obtain ⟨h₃,hj⟩ := (map_mem D).mp hu
  exact le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge fun h ↦ h₄ (fits_iff.mpr ⟨u,h,hj⟩))) h₃

theorem unique (h₄ : ¬ Fits d J 4) (hu : D.map u ∈ sources D J)
    (hv : D.map v ∈ sources D J) : D.map u = D.map v := by
  have h₁ := forced D h₄ hu
  have h₂ := forced D h₄ hv
  obtain ⟨l,hp,hl⟩ := exists_list u
  obtain ⟨r,hq,hr⟩ := exists_list v
  have he : folded d l = folded d r := by
    rw [← folded_of hl,← folded_of hr,((map_mem D).mp hu).2,((map_mem D).mp hv).2]
  rcases collision hp hq ((length_of hl).symm.trans h₁)
      ((length_of hr).symm.trans h₂) he with rfl | ⟨t,ht,hs,hj⟩
  · exact D.few (profile (hl.trans hr.symm)) h₁.le
  exact (h₄ ⟨t,ht,hs.ge,hj.trans ((folded_of hl).symm.trans ((map_mem D).mp hu).2)⟩).elim

theorem small (h : D.split k ⊆ S) (h₃ : Fits d J 3) (h₄ : ¬ Fits d J 4) :
    ∃ a ∈ D.split ⊥, sources D J ∩ S = {a} := by
  obtain ⟨u,hu⟩ := fits_iff.mp h₃
  have he := (map_mem D).mpr hu
  have hs := (forced D h₄ he).le
  refine ⟨_,D.split_few ⊥ hs,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨he,h (D.split_few k hs)⟩,?_⟩⟩
  rintro x ⟨hx,_⟩
  obtain ⟨v,rfl⟩ := D.onto x
  exact unique D h₄ hx he

theorem large (h : FieldVertices D k S) (h₄ : Fits d J 4) :
    Nonempty (↥(sources D J ∩ S) ≃ k) := by
  obtain ⟨u,hs,hj⟩ := fits_iff.mp h₄
  have hp : D.profileSet u ⊆ sources D J := by
    rintro _ ⟨v,hv,rfl⟩
    rw [map_mem,← hv.1,← hv.sizes_eq]
    exact ⟨by omega,hj⟩
  obtain ⟨f,hf,hg⟩ := D.motion k hs
  exact card_of_parameters f (fun t ↦
    ⟨hp (hf t).2,h.split (hf t).1⟩) hg (fun _ ht ↦ h.algebraic ht.2)

theorem size (h : FieldVertices D k S) (J : Finset ℕ) :
    (sources D J ∩ S).encard =
    if Fits d J 4 then ⊤ else if Fits d J 3 then 1 else 0 := by
  split
  next h₄ =>
    obtain ⟨e⟩ := large D h h₄
    exact (Set.infinite_coe_iff.mp (e.infinite_iff.mpr inferInstance)).encard_eq
  next h₄ =>
    split
    next h₃ =>
      obtain ⟨a,_,ha⟩ := small D h.split h₃ h₄
      rw [ha,Set.encard_singleton]
    next h₃ =>
      have he := Set.not_nonempty_iff_eq_empty.mp (mt (nonempty D).mp h₃)
      simp [he]

end FiniteHilbert.BinaryForms.Exact
