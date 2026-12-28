import FiniteHilbert.SingularMembers
import FiniteHilbert.ActiveGenerators

/-! Reducing arbitrary degeneration tests to quadratic representatives in the orbit. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre

variable {n q : ℕ} {A B : Projection n q} {x y : Classes [1,n,q]}
variable {P : Law (n+q) → ℂ}

theorem vanishes (h : Restricts A B) (hp : PolyOn lawCoordinates P)
    (hz : ∀ (f : End ℂ (Vec n)) (g : End ℂ (Vec q)), Function.Bijective f →
      Function.Bijective g → P (law (pull A f g)) = 0) : P (law B) = 0 := by
  refine zero_of_restriction h hp fun f g ↦ ?_
  let S : Set (Law (n+q)) := {z | P z = 0}
  have ht := closure_of_curve (S := S) (pull_curve A f g)
    (((perturb_good f).and (perturb_good g)).mono fun t hh ↦
      hz _ _ hh.1 hh.2) 0
  obtain ⟨u,hu⟩ := hp
  have he : u ∈ equations S := mem_equations.mpr fun z h ↦ (hu z).symm.trans h
  have hr := (hu _).trans (mem_lawClosure.mp ht u he)
  simpa only [perturb,zero_smul,sub_zero] using hr

theorem class_test (h : y ≤ x) (hb : law B ∈ orbit y) (hp : PolyOn lawCoordinates P)
    (hz : ∀ C : Projection n q, law C ∈ orbit x → P (law C) = 0) :
    P (law B) = 0 := by
  obtain ⟨A,ha⟩ := projection_in_orbit x
  exact vanishes ((le_restricts ha hb).mp h) hp fun _ _ hf hg ↦
    hz _ (lawOrbit_trans ha (pull_invertible A hf hg))

end FiniteHilbert.Segre
