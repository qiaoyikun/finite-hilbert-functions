import FiniteHilbert.DistinctRootTest
import FiniteHilbert.RecordInequalities
import FiniteHilbert.SupportDrop

/-! A finite order and equality test using only records and functions of distinct supports. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
open BinaryForms
variable {u v : Vec n}
variable {g : ℂ → ℂ} {S T : Finset ℂ}
open SymSq SymSq.Minors Congruence RegularPencil
variable {A B : Projection n 2}

def extendMap (p : (↥S) → (↥T)) (a : ℂ) : ℂ :=
  if h : a ∈ S then (p ⟨a,h⟩).val else a

def Pass (n : ℕ) (L M : Blocks ℂ) (p : ↥(rootsOf L) → ↥(rootsOf M)) :=
  DistinctTest L (extendMap p) ∧ RecordBounds n L M (extendMap p)

def Compare (n : ℕ) (L M : Blocks ℂ) :=
  ∃ p, Pass n L M p

theorem record_image (hx : Represents L x) (hy : Represents M y)
    (hb : RecordBounds n L M f) : (rootsOf L).image f = rootsOf M := by
  have hs := hx.properties.2.trans hy.properties.2.symm
  obtain ⟨A,h,_,hl⟩ := hx
  obtain ⟨B,p,_,hm⟩ := hy
  obtain ⟨rows,hr,he⟩ := ranked_exists hl.pos
  have hd := (hr.bounds_iff he h p hl hm f).mp ((record_bounds_iff h p hl hm).mp hb)
  exact hr.support he hm.pos hs hd

theorem Pass.onto {p : ↥(rootsOf L) → ↥(rootsOf M)}
    (hp : Pass n L M p) (hx : Represents L x) (hy : Represents M y) :
    Function.Surjective p := by
  intro a
  have ht : a.val ∈ (rootsOf L).image (extendMap p) :=
    (record_image hx hy hp.2).symm ▸ a.property
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp ht
  exact ⟨⟨t,ht⟩,Subtype.ext (by simpa [extendMap,ht] using he)⟩

theorem compare_iff (hx : Represents L x) (hy : Represents M y) :
    Compare n L M ↔ y ≤ x := by
  have hne := roots_nonempty hx
  obtain ⟨A,h,ha,hl⟩ := hx
  obtain ⟨B,p,hb,hm⟩ := hy
  rw [minor_iff ha hb h p hl hm]
  constructor
  · rintro ⟨q,ht,hq⟩
    obtain ⟨g,hg,he⟩ := (distinct_iff hne).mp ht
    exact ⟨g,hg,(record_bounds_iff h p hl hm).mp ((record_bounds_congr he).mpr hq)⟩
  rintro ⟨f,hf,hq⟩
  have hr := (record_bounds_iff h p hl hm).mpr hq
  have hi := record_image (x := x) (y := y) ⟨A,h,ha,hl⟩ ⟨B,p,hb,hm⟩ hr
  let q : ↥(rootsOf L) → ↥(rootsOf M) := fun a ↦
    ⟨f a, hi ▸ Finset.mem_image_of_mem f a.property⟩
  have he : Set.EqOn f (extendMap q) (rootsOf L) := fun a ha ↦ by
    simp [extendMap,q,show a ∈ rootsOf L from ha]
  exact ⟨q,(distinct_iff hne).mpr ⟨f,hf,he⟩,(record_bounds_congr he).mp hr⟩

theorem compare_eq (hx : Represents L x) (hy : Represents M y) :
    Compare n L M ∧ Compare n M L ↔ x = y := by
  rw [compare_iff hx hy,compare_iff hy hx,← le_antisymm_iff,eq_comm]

end FiniteHilbert.Segre.Collision
