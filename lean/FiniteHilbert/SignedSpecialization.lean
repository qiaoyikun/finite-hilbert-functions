import FiniteHilbert.SignedLeading
import FiniteHilbert.SignedObservation
import FiniteHilbert.SignedChart

/-!
# All class comparisons satisfy the signed polynomial tests
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {m : ℕ} {β : Law m} {F : Vec m →ₗ[ℂ] A.carrier}

theorem extract_model (h : Has A p) (ha : HasHilbert A H) (hm : ModelsLaw A β) :
    (∃ x y f g, extract β x y f g = p) ∧
    ∀ x y f g, ∃ a b c d l, extract β x y f g = p.change a b c d l := by
  obtain ⟨F,hi,hr,hF⟩ := hm
  have hh (u : A.carrier) : u ∈ LinearMap.range F ↔ u ∈ maximal A := by
    rw [hr,powerSpace,pow_one]
    rfl
  constructor
  · obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
    obtain ⟨u,rfl⟩ := (hh _).mpr hg.left
    obtain ⟨v,rfl⟩ := (hh _).mpr hg.right
    exact ⟨u,v,f.comp F,g.comp F,by rw [extract,observe_model hF,observe_model hF]⟩
  intro x y f g
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨a,b,c,d,l,he⟩ := h.evaluate ha ((hh _).mp ⟨x,rfl⟩) ((hh _).mp ⟨y,rfl⟩)
    (f.comp G) (g.comp G)
  rw [← observe_model hF,← observe_model hF,LinearMap.comp_assoc,LinearMap.comp_assoc,
    hG,LinearMap.comp_id,LinearMap.comp_id] at he
  exact ⟨a,b,c,d,l,he⟩

theorem specialize {X Y : Classes H} (h : Y ≤ X)
    (hx : Has X.out.val p) (hy : Has Y.out.val q) : Specializes p q := by
  intro P hp hs
  obtain ⟨x,y,f,g,he⟩ := (extract_model hy Y.out.property (rep_models Y)).1
  rw [← he]
  apply ((le_iff Y X).mp h).zero (hp (extract_poly x y f g))
  intro β hβ
  have hm := Parameters.change_model (rep_models X) hβ
  obtain ⟨a,b,c,d,l,hr⟩ := (extract_model hx X.out.property hm).2 x y f g
  exact (congrArg P hr).trans (hs a b c d l)

theorem reflect_order {v w : Vertex} (h : w.algebra ≤ v.algebra) : w ≤ v :=
  (specialize h v.has w.has).below

theorem injective : Function.Injective Vertex.algebra :=
  fun _ _ he ↦ le_antisymm (reflect_order he.le) (reflect_order he.ge)

end FiniteHilbert.BinaryPencil
