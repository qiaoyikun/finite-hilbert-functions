import FiniteHilbert.JointSpectrum
import FiniteHilbert.TupleOrbits

/-!
# Transcendence degrees in a tuple of classes

These statements concern the joint field of definition. The different
entries can share parameters.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}
  {k : Subfield ℂ}

def parameters (k : Subfield ℂ) (x : Fin n → Classes H) := jointRank k x Set.univ

def weight (x : Fin n → Classes H) := ∑ i, orbitDimension (x i)

def atRank (k : Subfield ℂ) (P : (Fin n → Classes H) → Prop) (r : ℕ) :=
  {x | P x ∧ parameters k x = r}

theorem parameters_zero (k : Subfield ℂ) (x : Fin n → Classes H) :
    parameters k x = 0 ↔ ∀ i, count k (x i) = 0 := by
  simp only [parameters,jointRank_zero_iff k x (Set.finite_univ),Set.mem_univ,true_implies]

theorem entries_range (x : Fin n → Table H) :
    entries x Set.univ = Set.range (fun p : Fin n × Tensor H ↦ x p.1 p.2) := by
  ext z
  simp only [entries,Set.mem_iUnion,Set.mem_univ,Set.mem_range,exists_prop,true_and]
  exact ⟨fun ⟨i,j,h⟩ ↦ ⟨(i,j),h⟩,fun ⟨p,h⟩ ↦ ⟨p.1,p.2,h⟩⟩

theorem represents_over (k : Subfield ℂ) (x : Fin n → Classes H) (r : ℕ) :
    (∃ z : Tables H n, Represents z x ∧ trSize k (Set.range z) = r) ↔
      r ∈ Set.Icc (parameters k x) (parameters k x + weight x) ∧ Available k r := by
  have he := joint_spectrum_over k x Finset.univ r
  rw [Finset.coe_univ] at he
  rw [parameters,weight,← he]
  constructor
  · rintro ⟨z,hz,hr⟩
    exact ⟨fun i j ↦ z (i,j),fun i _ ↦ encodes_iff_tables.mp (hz i),by rw [entries_range]; exact hr⟩
  rintro ⟨y,hy,hr⟩
  rw [entries_range] at hr
  exact ⟨fun p ↦ y p.1 p.2,fun i ↦ encodes_iff_tables.mpr (hy i trivial),hr⟩

theorem represents_rank (k : Subfield ℂ) [Countable k] (x : Fin n → Classes H) (r : ℕ) :
    (∃ z : Tables H n, Represents z x ∧ trSize k (Set.range z) = r) ↔
      r ∈ Set.Icc (parameters k x) (parameters k x + weight x) := by
  rw [represents_over,and_iff_left (available_countable k _)]

variable [Countable k]

theorem tuples_dimension_iff (hp : Testable P) (hs : Preserved k P) (d : ℕ) :
    natDim d ≤ affineDim (tuples P) ↔ ∃ x, P x ∧ d ≤ parameters k x + weight x := by
  have h := hs.stable.dimension hp.tuples_constructible
  constructor
  · intro hd
    obtain ⟨z,⟨x,hx,hz⟩,he⟩ := (h d).mp hd
    exact ⟨x,hx,((represents_rank k x d).mp ⟨z,hz,he⟩).2⟩
  rintro ⟨x,hx,hd⟩
  apply (natDim_le_natDim.mpr hd).trans
  obtain ⟨z,hz,he⟩ := (represents_rank k x (parameters k x + weight x)).mpr
    ⟨Nat.le_add_right _ _,le_rfl⟩
  exact (h _).mpr ⟨z,⟨x,hx,hz⟩,he⟩

theorem tuples_dimension (hp : Testable P) (hs : Preserved k P) (hn : ∃ x, P x) :
    ∃ y, P y ∧ affineDim (tuples P) = natDim (parameters k y + weight y) ∧
      ∀ x, P x → parameters k x + weight x ≤ parameters k y + weight y := by
  have h := tuples_dimension_iff hp hs
  obtain ⟨x,hx⟩ := hn
  obtain ⟨d,hd⟩ := Fibers.affine_nat (Fibers.nonempty_of_dim
    ((h 0).mpr ⟨x,hx,Nat.zero_le _⟩))
  obtain ⟨y,hy,he⟩ := (h d).mp hd.ge
  have hu : ∀ z, P z → parameters k z + weight z ≤ d := by
    intro z hz
    exact natDim_le_natDim.mp (((h _).mpr ⟨z,hz,le_rfl⟩).trans_eq hd)
  exact ⟨y,hy,hd.trans (congrArg _ (le_antisymm he (hu y hy))),
    fun z hz ↦ (hu z hz).trans he⟩

theorem fixed_weight (hp : Testable P) (hs : Preserved k P) {j : ℕ}
    (hw : ∀ x, P x → weight x = j) (hn : ∃ x, P x) :
    ∃ r, IsGreatest {d | ∃ x, P x ∧ parameters k x = d} r ∧
      affineDim (tuples P) = natDim (r+j) := by
  obtain ⟨y,hy,hd,hu⟩ := tuples_dimension hp hs hn
  rw [hw y hy] at hd
  refine ⟨parameters k y,⟨⟨y,hy,rfl⟩,?_⟩,hd⟩
  rintro _ ⟨x,hx,rfl⟩
  have h := hu x hx
  rw [hw x hx,hw y hy] at h
  exact Nat.le_of_add_le_add_right h

end FiniteHilbert.Diagrams
