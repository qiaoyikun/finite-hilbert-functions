import FiniteHilbert.RegularPencilFields
import FiniteHilbert.RelabelDeterminant
import FiniteHilbert.ProfileRanks

/-! Realize all possible parameter counts without changing the Segre type. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable (k : Subfield ℂ) {r : ℕ}

theorem support_bound (hx : Represents L x) :
    count k x ≤ (rootsOf L).card - 3 := by
  have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
  obtain ⟨u,hu⟩ := hx.roots
  have hd := BinaryForms.Marked.relation_equivariant hn
  rw [count_from_roots hd k hx hu,root_support hx.properties.1.1 hu]
  exact BinaryForms.count_support_le hd k (by omega) u

theorem type_spectrum (hx : Represents L x) :
    (∃ y ∈ typeSet n L, count k y = r) ↔ r ≤ (rootsOf L).card - 3 ∧ Available k r := by
  constructor
  · rintro ⟨y,⟨f,hf,hy⟩,rfl⟩
    have he := support_bound k hy
    rw [relabel_roots,Finset.card_image_of_injOn hf] at he
    exact ⟨he,count_available k _⟩
  rintro ⟨hr,ha⟩
  by_cases hs : 3 ≤ (rootsOf L).card
  · obtain ⟨u,hu⟩ := hx.roots
    have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
    have hd := BinaryForms.Marked.relation_equivariant hn
    rw [root_support hx.properties.1.1 hu] at hs hr
    obtain ⟨v,hv,he⟩ := BinaryForms.profile_rank hd k (u := u) hs hr ha
    obtain ⟨f,hf,hv',y,hy⟩ := realize_profile hx hu hv
    exact ⟨y,⟨f,hf,hy⟩,(count_from_roots hd k hy hv').trans he⟩
  have hl := support_bound k hx
  exact ⟨x,⟨id,Function.injective_id.injOn,by simpa [relabel] using hx⟩,by omega⟩

end FiniteHilbert.Segre.Determinants
