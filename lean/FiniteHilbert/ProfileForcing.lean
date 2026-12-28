import FiniteHilbert.IncomparableTests
import FiniteHilbert.DepthCounts

/-! A depth-two sample contains every finite level separated by incomparable witnesses. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {ι : Type*} [Finite ι] {H : HF} {S : Set (Classes H)} {n : ℕ}

def probes (d : ι → ℕ) (S : Set (Classes H)) (x : Classes H) (i : ι) :=
  ∃ y ∈ S, orbitDimension y = d i ∧ ¬ x ≤ y ∧ ¬ y ≤ x

theorem Tests.probes (ht : Tests S n) (hn : 2 ≤ n) (d : ι → ℕ) (x : Classes H) :
    ∃ y ∈ S, orbitDimension y = orbitDimension x ∧
      Diagrams.probes d S y = Diagrams.probes d Set.univ x := by
  have h := ht (profileTest (orbitDimension x) d (Diagrams.probes d Set.univ x))
    ((depth_profileTest _ _ _).trans hn)
  rw [realize_profileTest,realize_profileTest] at h
  have he (i) : incompAt x (d i) ↔ Diagrams.probes d Set.univ x i := by
    simp only [Diagrams.probes,Set.mem_univ,true_and]
    rfl
  obtain ⟨y,hy,hb⟩ := h.mp ⟨x,rfl,he⟩
  refine ⟨_,y.property,hy,funext fun i ↦ propext (Iff.trans ?_ (hb i))⟩
  exact ⟨fun ⟨z,hz,hd,h₁,h₂⟩ ↦ ⟨⟨z,hz⟩,hd,h₁,h₂⟩,
    fun ⟨z,hd,h₁,h₂⟩ ↦ ⟨_,z.property,hd,h₁,h₂⟩⟩

theorem Tests.force_level (ht : Tests S n) (hn : 2 ≤ n) (d : ι → ℕ)
    {j : ℕ} (hf : {x : Classes H | orbitDimension x = j}.Finite)
    (hi : Set.InjOn (Diagrams.probes d Set.univ) {x : Classes H | orbitDimension x = j}) :
    {x : Classes H | orbitDimension x = j} ⊆ S := by
  let L := {x : Classes H // orbitDimension x = j}
  haveI : Finite L := hf
  choose f hm hl he using fun a : L ↦ ht.probes hn d a.val
  let g : L → L := fun a ↦ ⟨f a,(hl a).trans a.property⟩
  have hg : Function.Injective g := by
    intro a b h
    have h' : f a = f b := congrArg Subtype.val h
    apply Subtype.ext
    exact hi a.property b.property (by rw [← he a,← he b,h'])
  intro x hx
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hg (⟨x,hx⟩ : L)
  have h' : f a = x := congrArg Subtype.val ha
  exact h' ▸ hm a

end FiniteHilbert.Diagrams
