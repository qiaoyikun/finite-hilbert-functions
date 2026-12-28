import FiniteHilbert.QuarticLevels

/-!
# All maximal chains of terminal binary quartics
-/

noncomputable section
namespace FiniteHilbert.TerminalQuartic

open Vertex Flags

/-- The middle term is T, or D at the exceptional parameter. -/
def Middle (t : Option ℂ) (m : Vertex) :=
  m = triple ∨ (m = double ∧ t = some special)

theorem middle_iff (t : Option ℂ) (m : Vertex) :
    Middle t m ↔ edge (regular t) m := by
  cases m <;> simp [Middle,edge]

def chain (t : Option ℂ) (m : Vertex) : Fin 3 → Classes H :=
  ![diagram Vertex.pure,diagram m,diagram (regular t)]

theorem full_chain {t : Option ℂ} {m : Vertex} (h : Middle t m) :
    FullPath (d := 2) (chain t m) := by
  refine ⟨(closedOrbit_iff _).mp ((closed_iff _).mpr rfl),
    (maximal_iff (regular t)).mpr ⟨t,rfl⟩,fun i ↦ ?_⟩
  fin_cases i
  · apply (arrow_iff m Vertex.pure).mpr
    rcases h with rfl|⟨rfl,_⟩ <;> trivial
  exact (arrow_iff _ _).mpr ((middle_iff _ _).mp h)

theorem range_chain (t : Option ℂ) (m : Vertex) :
    Set.range (chain t m) = {diagram Vertex.pure,diagram m,diagram (regular t)} := by
  ext a
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem flags_iff (S : Set (Classes H)) :
    IsMaxChain (· ≤ ·) S ↔ ∃ t m, Middle t m ∧
      S = {diagram Vertex.pure,diagram m,diagram (regular t)} := by
  constructor
  · intro hs
    let s := Flag.ofIsMaxChain S hs
    let g : Sized (Classes H) (2+1) := ⟨s,flag_size s⟩
    let p := (pathEquiv _ 2).symm g
    let f := p.val
    have hf : FullPath (d := 2) f := p.property
    have h₀ : f 0 = diagram Vertex.pure :=
      (closed_iff _).mp ((closedOrbit_iff _).mpr hf.1)
    obtain ⟨m,hm⟩ := diagram.surjective (f 1)
    obtain ⟨v,hv⟩ := diagram.surjective (f 2)
    obtain ⟨t,rfl⟩ := (maximal_iff v).mp (hv.symm ▸ hf.2.1)
    have hc : f 1 ⋖ f 2 := hf.2.2 1
    rw [← hm,← hv] at hc
    refine ⟨t,m,(middle_iff _ _).mpr ((arrow_iff _ _).mp hc),?_⟩
    have he : f = chain t m := by
      funext i
      fin_cases i
      · exact h₀
      · exact hm.symm
      exact hv.symm
    have hr : Set.range f = S := range_pathEquiv g
    rw [← hr,he,range_chain]
  rintro ⟨t,m,h,rfl⟩
  rw [← range_chain]
  exact (full_chain h).maxChain

end FiniteHilbert.TerminalQuartic
