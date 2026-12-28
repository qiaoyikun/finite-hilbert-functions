import FiniteHilbert.AuxiliaryMultiplicity
import FiniteHilbert.FixedPole

/-! Extend a correction that permutes the auxiliary points. Conversely
a correction of the enlarged list induces one on the original divisor. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {E : IntermediateField L ℂ} {n : ℕ}
variable {ι : Type} {r : ℕ} {p : ι → ℂ}
variable (e : Enlargement d ι r)

theorem Enlargement.le (e : Enlargement d ι r) : d ≤ r := by
  have hi : Function.Injective (fun i : Fin d ↦ e (.inl i)) :=
    fun _ _ he ↦ Sum.inl.inj (e.injective he)
  simpa using Fintype.card_le_of_injective _ hi

def extendChange (M : Change u σ) (π : Equiv.Perm ι)
    (hp : ∀ t, M.bot (p t) ≠ 0 ∧ M.move (p t) = p (π t)) :
    Change (enlarge e u p) σ where
  A := M.A
  B := M.B
  C := M.C
  D := M.D
  nonzero := M.nonzero
  perm := (e.symm.trans (M.perm.sumCongr (π.prodCongr (Equiv.refl _)))).trans e
  action := by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rcases j with j|⟨t,l⟩
    · simpa using M.action j
    simpa [Change.top,Change.bot] using (div_eq_iff (hp t).1).mp (hp t).2

theorem restrict_change (h : ∀ t i, p t ≠ u i)
    (M : Change (enlarge e u p) σ) :
    ∃ N : Change u σ, N.bot = M.bot ∧ N.move = M.move := by
  obtain ⟨π,hπ⟩ := restrict_perm e h M
  refine ⟨⟨M.A,M.B,M.C,M.D,M.nonzero,π,?_⟩,rfl,rfl⟩
  intro i
  simpa only [hπ,enlarge_left] using M.action (e (.inl i))

theorem restrict_model (h : ∀ t i, p t ≠ u i) (hd : 2 ≤ d)
    (hf : HasForm L ((relationDiagram (hd.trans e.le)).map (enlarge e u p))) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  obtain ⟨x,_,hx⟩ := fixed_of_model hf
  apply Marked.models_at hd u x L
  rintro _ ⟨i,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hs
  obtain ⟨M,hb,hm⟩ := hx.change hs
  obtain ⟨N,h₁,h₂⟩ := restrict_change e h M
  have he := N.external_eq (x := x) (by rwa [h₁])
  rw [h₂,hm] at he
  exact congrFun he.symm i

end FiniteHilbert.BinaryForms.Ordered
