import FiniteHilbert.RegularFullSupport

/-! Sharp collapse of the parameter bound outside the cyclic upper set. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {P : Blocks ℂ → Prop} {s : ℕ}

theorem thin_relabel {f : ℂ → ℂ} (hf : Set.InjOn f (rootsOf L)) :
    Thin (relabel L f) ↔ Thin L := by
  obtain ⟨g,hg,he⟩ := reverse_relabel hf
  exact ⟨fun ht ↦ he ▸ ht.relabel hg,fun ht ↦ ht.relabel hf⟩

theorem noncyclic_stable : StableLabels (fun L ↦ ¬ Thin L) :=
  fun _ ht _ hi ↦ mt (thin_relabel hi).mp ht

def noncyclic (n : ℕ) := (SingularPencil.locus n)ᶜ \ cyclicSet n

theorem noncyclic_eq (n : ℕ) : noncyclic n = realizeSet n (fun L ↦ ¬ Thin L) := by
  ext x
  constructor
  · rintro ⟨hx,ht⟩
    obtain ⟨L,hl⟩ := (Segre.regular_iff x).mp hx
    exact ⟨L,hl,mt (mem_iff hl).mpr ht⟩
  rintro ⟨L,hx,ht⟩
  exact ⟨hx.regular,mt (mem_iff hx).mp ht⟩

theorem noncyclic_peak (hn : 3 ≤ n) : PeakSupport n (fun L ↦ ¬ Thin L) (n-1) :=
  ⟨realize_noncyclic (by omega) (by omega),fun _ _ hx ht ↦ short_of_noncyclic hx ht⟩

theorem noncyclic_constructible (n : ℕ) : Moduli.Constructible (noncyclic n) :=
  (noncyclic_eq n).symm ▸ realize_constructible n noncyclic_stable

theorem noncyclic_dimension (hn : 3 ≤ n) :
    affineDim (code '' noncyclic n) = natDim (n-4) := by
  rw [noncyclic_eq,family_dimension noncyclic_stable (noncyclic_peak hn)]
  rfl

theorem noncyclic_finite_iff (n : ℕ) : (noncyclic n).Finite ↔ n ≤ 4 := by
  rw [noncyclic_eq,finite_family_iff n noncyclic_stable]
  constructor
  · intro h
    by_contra! he
    obtain ⟨_,⟨_,hx⟩,ht,hc⟩ := realize_noncyclic (by decide : 2 ≤ 4) he
    have hh := h _ _ hx ht
    omega
  intro hn L x hx ht
  have hh := short_of_noncyclic hx ht
  omega

theorem empty_two : noncyclic 2 = ∅ := by
  rw [noncyclic_eq]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨L,hx,ht⟩
  refine ht ((Compression.thin_iff hx.properties.1.1).mpr fun t ↦ ?_)
  have hh := hx.properties.1.2 t
  rw [hx.properties.2] at hh
  omega

theorem noncyclic_spectrum (hn : 3 ≤ n) (k : Subfield ℂ) (r : ℕ) :
    (∃ x ∈ noncyclic n, count k x = r) ↔ r ≤ n-4 ∧ Available k r := by
  rw [noncyclic_eq]
  exact family_spectrum noncyclic_stable (noncyclic_peak hn) k r

end FiniteHilbert.Segre.Determinants
