import FiniteHilbert.QuarticSmallTests
import FiniteHilbert.SharpSample
import FiniteHilbert.RelationTables

/-!
# Minimum quartic tests with and without the four exceptions as parameters
-/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.BinaryForms
open FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.TerminalQuartic

def panel (named : Bool) (n : ℕ) := if named then sample n else testLabels n

def panelSize (named : Bool) (n : ℕ) := if named then n+4 else minimum n

theorem panel_list (named : Bool) (n : ℕ) :
    (panel named n).Nodup ∧ (panel named n).length = panelSize named n := by
  cases named
  · exact ⟨labels_nodup _,labels_length _⟩
  exact ⟨sample_nodup _,sample_length _⟩

variable {L : HF} {r : ℕ} (e : Vertex ≃o Classes L)
variable (hd : ∀ v, fiberDimension (e v) = 1 + level v)
variable (h : Shape L r) (hp : r * lastSize L = embDim L ^ 2)
variable {S : Set (Classes L)}

noncomputable def panelSet (named : Bool) (n : ℕ) : Set (Classes L) :=
  {x | ∃ l ∈ panel named n, x = e l.vertex}

def TestsNamed (S : Set (Classes L)) (n : ℕ) : Prop :=
  ∃ t : ↥four → subdiagram S, (∀ v, (t v).val = e v.val) ∧
    ∀ p : language.Formula ↥four, depth p ≤ n →
      (p.Realize (Subtype.val ∘ t) ↔ p.Realize t)

include hd h hp

theorem named_iff (hf : S.Finite) (n : ℕ) :
    TestsNamed e S n ↔ e '' four ⊆ S ∧ n + 4 ≤ S.ncard := by
  haveI : Finite ↥four := (show four.Finite from by unfold four; exact Set.toFinite _).to_subtype
  have ht (t : ↥four → subdiagram S) (ha : ∀ v, (t v).val = e v.val) :
      Set.range (Subtype.val ∘ t) = (Shape.regular L)ᶜ := by
    rw [labelled_four e hd]
    ext a
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,v.property,(ha v).symm⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,ha _⟩
  constructor
  · rintro ⟨t,ha,hp'⟩
    have hl := (h.sample_iff hp t hf (ht t ha).ge n).mp hp'
    rw [ht t ha,labelled_count e hd,add_comm] at hl
    refine ⟨?_,hl⟩
    rintro _ ⟨v,hv,rfl⟩
    rw [← ha ⟨v,hv⟩]
    exact (t _).property
  rintro ⟨hs,hn⟩
  let t : ↥four → subdiagram S :=
    fun v ↦ ⟨e v.val,hs (Set.mem_image_of_mem e v.property)⟩
  have he := ht t (fun _ ↦ rfl)
  refine ⟨t,fun _ ↦ rfl,(h.sample_iff hp t hf he.ge n).mpr ?_⟩
  rwa [he,labelled_count e hd,add_comm]

def TestsPanel (named : Bool) (n : ℕ) (S : Set (Classes L)) :=
  if named then TestsNamed e S n else Tests S n

theorem panel_optimal (named : Bool) (n : ℕ) :
    (panelSet e named n).Finite ∧ IsLowerSet (panelSet e named n) ∧
      TestsPanel e named n (panelSet e named n) ∧
      (panelSet e named n).ncard = panelSize named n ∧
      ∀ S : Set (Classes L), S.Finite → TestsPanel e named n S → panelSize named n ≤ S.ncard := by
  cases named
  · exact test_spec e hd n
  have he := sample_contains e hd n
  have hs := sample_size e n
  refine ⟨hs.1,Shape.sample_lower he,(named_iff e hd h hp hs.1 n).mpr
    ⟨?_,hs.2.ge⟩,hs.2,?_⟩
  · rwa [← labelled_four e hd]
  exact fun S hf ht ↦ ((named_iff e hd h hp hf n).mp ht).2

omit hd h hp in
theorem both_panels (named : Bool) (n : ℕ) :
    TestsPanel diagram named n (panelSet diagram named n) ∧
      TestsPanel Relation.diagram named n (panelSet Relation.diagram named n) ∧
      (∀ l ∈ panel named n, l.table.Represents (diagram l.vertex) ∧
        (Relation.tableZ l).Represents (Relation.diagram l.vertex)) := by
  have h : Shape H 4 := shape (n := 2) (d := 4) (q := 1) (r := 4)
    (by decide) (by decide) (by decide) rfl
  have g : Shape Relation.K 1 := shape (n := 2) (d := 4) (q := 4) (r := 1)
    (by decide) (by decide) (by decide) rfl
  exact ⟨(panel_optimal diagram dimensions h (by decide) named n).2.2.1,
    (panel_optimal Relation.diagram Relation.dimensions g (by decide) named n).2.2.1,
    fun l _ ↦ ⟨l.correct,Relation.table_correct l⟩⟩

end FiniteHilbert.TerminalQuartic
