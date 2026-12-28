import FiniteHilbert.SegreLabelDomain
import FiniteHilbert.PolynomialOrbitFamilies

/-! Parametrize one whole regular Segre type by the open domain of relabelings. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable {ι : ℂ → Fin n} {f g : ℂ → ℂ}

open SymSq

theorem law_of_record {A : Projection n 2} (ha : SymSq.Fixed.Has A L) (hx : Represents L x) :
    law A ∈ orbit x := by
  obtain ⟨B,hb,ho,hr⟩ := hx
  exact SymSq.Fixed.input_subset ho ((show SymSq.Fixed.Has B L from ⟨hb,hr⟩).orbit ha)

theorem family_of_type (hx : Represents L x) (ι : ℂ → Fin n) :
    ∃ A : Vec n → Projection n 2,
      (∀ j, PolyOn id (fun v ↦ lawCoordinates (law (A v)) j)) ∧
      ∀ v ∈ labelDomain L ι, SymSq.Fixed.Has (A v) (relabel L (v ∘ ι)) := by
  obtain ⟨rows,hr,he⟩ := ranked_exists hx.properties.1.1
  have hs : size rows.flatten = n := (he.symm.map Prod.snd).sum_eq.trans hx.properties.2
  obtain ⟨A,hp,ha⟩ := hr.projections hs ι
  refine ⟨A,family_coordinate hp,fun v hv ↦ ?_⟩
  have ht : rootsOf rows.flatten = rootsOf L := by
    ext t
    simp only [rootsOf,List.mem_toFinset,(he.map Prod.fst).mem_iff]
  have hi : Set.InjOn (v ∘ ι) (rootsOf rows.flatten) := ht.symm ▸ hv
  exact SymSq.Fixed.Has.perm (ha v) ((hr.joined_perm hi).trans (he.symm.map _))

theorem type_constructible (hx : Represents L x) : Moduli.Constructible (typeSet n L) := by
  obtain ⟨u,hu⟩ := hx.roots
  have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
  obtain ⟨ι,hi⟩ := positions (by omega) hx.properties.1.1 hu
  obtain ⟨A,hp,ha⟩ := family_of_type hx ι
  apply constructible_of_family (H := [1,n,2]) (fun v ↦ law (A v)) (label_constructible L ι) hp
  · intro v hv
    obtain ⟨y,hy⟩ := (admissible_iff (ha v hv).size_eq).mp
      (relabel_admissible hx.properties.1 hv)
    exact ⟨y,⟨_,hv,hy⟩,law_of_record (ha v hv) hy⟩
  rintro y ⟨f,hf,hy⟩
  obtain ⟨hv,he⟩ := on_domain hi hf
  exact ⟨_,hv,law_of_record (ha _ hv) (he.symm ▸ hy)⟩

end FiniteHilbert.Segre.Determinants
