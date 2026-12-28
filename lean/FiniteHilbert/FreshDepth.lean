import FiniteHilbert.DiagramDepth

/-!
# The depth-m test for m fresh vertices

This formula uses equality alone. Its parameters are all the vertices
that the quantified variables have to avoid.
-/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {H : HF} {α : Type*} {n q : ℕ} {S : Set (Classes H)}

theorem depth_not (p : language.BoundedFormula α n) :
    depth p.not = depth p := by
  change max (depth p) 0 = _
  exact max_eq_left (Nat.zero_le _)

theorem depth_and (p r : language.BoundedFormula α n) :
    depth (p ⊓ r) = max (depth p) (depth r) := by
  change depth (p.imp r.not).not = _
  rw [depth_not,depth,depth_not]

theorem depth_iInf_zero {ι : Type*} [Finite ι]
    (p : ι → language.BoundedFormula α n) (h : ∀ i, depth (p i) = 0) :
    depth (BoundedFormula.iInf p) = 0 := by
  letI := Fintype.ofFinite ι
  have hh (l : List ι) : depth ((l.map p).foldr (· ⊓ ·) ⊤) = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.foldr_cons,depth_and,h,ih,max_self]
  exact hh Finset.univ.toList

theorem depth_exs (p : language.BoundedFormula α n) :
    depth p.exs = n + depth p := by
  induction n with
  | zero => rw [BoundedFormula.exs,zero_add]
  | succ n ih =>
    rw [BoundedFormula.exs,ih,BoundedFormula.ex,depth_not,depth,depth_not]
    omega

def freshFormula (α : Type*) [Finite α] (n : ℕ) : language.Formula α :=
  BoundedFormula.exs (n := n) (
    BoundedFormula.iInf (fun i : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
      (BoundedFormula.equal (.var (.inr i.val.1)) (.var (.inr i.val.2))).not) ⊓
    BoundedFormula.iInf (fun i : Fin n × α ↦
      (BoundedFormula.equal (.var (.inr i.1)) (.var (.inl i.2))).not))

theorem depth_fresh [Finite α] : depth (freshFormula α n) = n := by
  rw [freshFormula,depth_exs,depth_and,depth_iInf_zero _ (fun _ ↦ rfl),
    depth_iInf_zero _ (fun _ ↦ rfl),max_self,add_zero]

theorem realize_fresh {M : Type*} [language.Structure M] [Finite α] (t : α → M) :
    (freshFormula α n).Realize t ↔
      ∃ f : Fin n → M, Function.Injective f ∧ ∀ i, f i ∉ Set.range t := by
  rw [freshFormula,BoundedFormula.realize_exs]
  refine exists_congr (fun f ↦ ?_)
  rw [BoundedFormula.realize_inf,BoundedFormula.realize_iInf,BoundedFormula.realize_iInf]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨fun i j h ↦ by_contra fun hn ↦ ha ⟨(i,j),hn⟩ h,?_⟩
    rintro i ⟨a,ha⟩
    exact hb (i,a) ha.symm
  rintro ⟨hi,hn⟩
  exact ⟨fun i h ↦ i.property (hi h),fun i h ↦ hn i.1 ⟨i.2,Eq.symm h⟩⟩

end FiniteHilbert.Diagrams
