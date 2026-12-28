import FiniteHilbert.FixedRestriction
import FiniteHilbert.FixedInputOrbit
import FiniteHilbert.QuadraticPerturbation
import FiniteHilbert.QuadraticArcs

/-! In equal dimensions the rectangular test gives the actual ordered orbit closure. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}

theorem cut_arc {F : ℂ → Projection m k} (hf : Arc F)
    (h : ∀ᶠ t in cofinite, Cut A (F t)) (s : ℂ) : Cut A (F s) := by
  have ht := closure_of_curve (S := lawClosure (cuts A m)) hf.poly h s
  exact mem_lawClosure.mpr fun f he ↦ mem_lawClosure.mp ht f (by rwa [equations_closure])

theorem singular_input (A : Projection n k) (f : End ℂ (Vec n)) :
    SymSq.Fixed.Limit A (pull A f LinearMap.id) := by
  have ha : Arc (fun t ↦ pull A (perturb f t) LinearMap.id) := by
    intro x y i
    let T (v w) := Polynomial.C (tensor A v w i)
    refine ⟨T (f x) (f y) - Polynomial.X*T x (f y) -
      Polynomial.X*(T (f x) y-Polynomial.X*T x y),fun t ↦ ?_⟩
    simp only [tensor_pull,LinearMap.id_apply,perturb,LinearMap.sub_apply,LinearMap.smul_apply,
      End.one_apply,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,T,Polynomial.eval_sub,
      Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  have ht := closure_of_curve (S := SymSq.Fixed.inputOrbit A) ha.poly
    ((perturb_good f).mono fun t h ↦ ⟨LinearEquiv.ofBijective (perturb f t) h,rfl⟩) 0
  simpa only [perturb,zero_smul,sub_zero] using ht

theorem cut_iff {Y : Projection n k} : Cut A Y ↔ SymSq.Fixed.Limit A Y := by
  constructor
  · intro h
    have ht : cuts A n ⊆ lawClosure (SymSq.Fixed.inputOrbit A) := by
      rintro _ ⟨f,rfl⟩
      exact singular_input A f
    exact mem_lawClosure.mpr fun f hf ↦ mem_lawClosure.mp h f (subset_lawClosure_iff.mp ht hf)
  apply lawClosure_mono
  rintro _ ⟨f,rfl⟩
  exact ⟨f.toLinearMap,rfl⟩

end FiniteHilbert.Segre.Compression
