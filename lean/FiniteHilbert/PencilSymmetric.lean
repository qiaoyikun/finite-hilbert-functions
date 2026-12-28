import FiniteHilbert.PencilEvaluation
import FiniteHilbert.SegreRoots
import FiniteHilbert.ProductFamilies
import FiniteHilbert.BinaryVieta
import FiniteHilbert.BinaryProfiles

/-! Recovering normalized elementary symmetric functions from the determinant. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Terminal
open FiniteHilbert.BinaryForms FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre

variable {n : ℕ} {A B : Projection n 2} {L M : Blocks ℂ} {x y : Classes [1,n,2]}
variable {u v : Vec n}

theorem samples (h : Regular (tensor A) first) (hr : Records (op h) L)
    (hu : Roots L u) (p : Vec 2) :
    detAt n (law A) (p 0) (p 1) = leading n (law A) * ∏ i, SymSq.dual 2 (tip (u i)) p := by
  rw [evaluation h hr,hu]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [dot_two]
  change p 0 + p 1*u i = 1*p 0+u i*p 1
  ring

theorem polynomial_read {H : HF} (l : Dual ℂ (Form H)) :
    ∃ f : Law (deg H+2) → ℂ, PolyOn lawCoordinates f ∧
      ∀ {A : Projection (deg H) 2} {L : Blocks ℂ} {u : Vec (deg H)}
        (h : Regular (tensor A) first), Records (op h) L → Roots L u →
        f (law A) = leading _ (law A) * l (affine H u) := by
  have hm : l ∈ Submodule.span ℂ (Set.range (sample (H := two H))) := by
    rw [sample_span]
    trivial
  induction hm using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨p,rfl⟩ := hl
    change Vec 2 at p
    refine ⟨_,det_poly (deg H) (p 0) (p 1),fun h hr hu ↦ ?_⟩
    rw [affine,sample_product]
    exact samples h hr hu p
  | zero =>
    exact ⟨_,PolyOn.const _ 0,fun _ _ _ ↦ by rw [LinearMap.zero_apply,mul_zero]⟩
  | add l m _ _ hl hm =>
    obtain ⟨f,hf,he⟩ := hl
    obtain ⟨g,hg,he'⟩ := hm
    refine ⟨_,hf.add hg,fun h hr hu ↦ ?_⟩
    rw [he h hr hu,he' h hr hu,LinearMap.add_apply,mul_add]
  | smul c l _ hl =>
    obtain ⟨f,hf,he⟩ := hl
    refine ⟨_,(PolyOn.const _ c).mul hf,fun h hr hu ↦ ?_⟩
    rw [he h hr hu,LinearMap.smul_apply,smul_eq_mul,mul_left_comm]

theorem elementary_read (hn : 2 ≤ n) :
    ∃ f : Law (n+2) → Vec n, (∀ i, PolyOn lawCoordinates (fun z ↦ f z i)) ∧
      ∀ {A : Projection n 2} {L : Blocks ℂ} {u : Vec n}
        (h : Regular (tensor A) first), Records (op h) L → Roots L u →
        (fun i ↦ f (law A) i / leading n (law A)) = elementary u := by
  obtain ⟨H,rfl⟩ : ∃ H, n = deg H := ⟨suffix n,(deg_suffix hn).symm⟩
  choose F hp he using fun i ↦ polynomial_read (readRoots H i)
  refine ⟨fun z i ↦ F i z,hp,fun h hr hu ↦ funext fun i ↦ ?_⟩
  dsimp only
  rw [he i h hr hu,read_affine,mul_div_cancel_left₀ _ (leading_iff.mpr h)]

end FiniteHilbert.Segre
