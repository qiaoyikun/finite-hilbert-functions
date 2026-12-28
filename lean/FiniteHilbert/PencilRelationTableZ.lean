import FiniteHilbert.QuadraticTableZ
import FiniteHilbert.PencilMonomials

/-! # F11a by eliminating two monomials in each pencil of relations -/

open HilbertModality HilbertModality.Conics
namespace FiniteHilbert.Pencils
open SymSq IntegralTable

abbrev QuadKey := Sym2 (Fin 3)

/-- The first monomial vanishes. The second is expressed in the four retained ones. -/
structure Elimination where
  first : QuadKey
  second : QuadKey
  keep : Fin 4 → QuadKey
  rhs : Entry (Fin 4)

def pivots (i : Fin 8) : Elimination :=
  let xx : QuadKey := s(0,0)
  let xy : QuadKey := s(0,1)
  let xz : QuadKey := s(0,2)
  let yy : QuadKey := s(1,1)
  let yz : QuadKey := s(1,2)
  let zz : QuadKey := s(2,2)
  match i.val with
  | 0 => ⟨xy,xx,![xz,yy,yz,zz],[(-1,1),(-1,3)]⟩
  | 1 => ⟨xy,xx,![xz,yy,yz,zz],[(-1,3)]⟩
  | 2 => ⟨xy,zz,![xx,xz,yy,yz],[]⟩
  | 3 => ⟨xy,yy,![xx,xz,yz,zz],[(-1,1)]⟩
  | 4 => ⟨xx,yy,![xy,xz,yz,zz],[(-1,1)]⟩
  | 5 => ⟨xy,xz,![xx,yy,yz,zz],[]⟩
  | 6 => ⟨xx,yy,![xy,xz,yz,zz],[]⟩
  | _ => ⟨xx,xy,![xz,yy,yz,zz],[]⟩

namespace Elimination

def find (D : Elimination) (x : QuadKey) : Fin 4 :=
  if x = D.keep 0 then 0 else if x = D.keep 1 then 1 else
  if x = D.keep 2 then 2 else 3

def reduce (D : Elimination) (a b : Fin 3) : Entry (Fin 4) :=
  let x := s(a,b)
  if x = D.first then [] else if x = D.second then D.rhs else atom (D.find x)

set_option maxHeartbeats 800000 in
theorem find_spec : ∀ (i : Fin 8) (a b : Fin 3),
    let D := pivots i
    s(a,b) ≠ D.first → s(a,b) ≠ D.second → D.keep (D.find s(a,b)) = s(a,b) := by
  decide

noncomputable def words (D : Elimination) : Fin 4 → T := basis 3 ∘ D.keep

theorem forms (i : Fin 8) :
    let D := pivots i
    Forms (basis 3 D.first) (basis 3 D.second - eval D.words D.rhs) (shape i) := by
  dsimp only
  fin_cases i <;> rintro ⟨x,y,z⟩
  all_goals
    have h := xyz x y z
    simp only [Prod.mk.injEq] at h
    simp [pivots, eval, words, shape, quad_basis, h.1, h.2.1, h.2.2, pow_two, sub_eq_add_neg]
  ac_rfl

theorem reduce_correct (i : Fin 8) {A : Projection 3 4} (ha : Relations A (shape i))
    (a b : Fin 3) : A (basis 3 s(a,b)) = eval (A ∘ (pivots i).words) ((pivots i).reduce a b) := by
  let D := pivots i
  obtain ⟨u,v,hk,hf⟩ := ha
  obtain ⟨rfl,rfl⟩ := hf.unique (forms i)
  have h₀ : A (basis 3 D.first) = 0 := by
    rw [← LinearMap.mem_ker, hk]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have h₁ : A (basis 3 D.second - eval D.words D.rhs) = 0 := by
    rw [← LinearMap.mem_ker, hk]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [map_sub, sub_eq_zero, map_eval] at h₁
  change A (basis 3 s(a,b)) = eval (A ∘ D.words) (D.reduce a b)
  simp only [reduce]
  split
  · rename_i he
    rw [he, h₀, eval_nil]
  · split
    · rename_i he
      rw [he, h₁]
    · rename_i hf hs
      simp only [eval_atom, Function.comp_apply, words, D, find_spec i a b hf hs]

end Elimination

def relationTableZ (v : Fixed.pencils.Vertex) := SymSq.tableZ (pivots v.idx).reduce

theorem relationTableZ_correct (v : Fixed.pencils.Vertex) :
    (relationTableZ v).Represents (relationDiagram v) := by
  obtain ⟨A,ha,h,ho⟩ := relation_witness v.idx
  exact SymSq.tableZ_correct (pivots v.idx).reduce A ha ho _ (Fintype.card_fin 4)
    (Elimination.reduce_correct _ h)

end FiniteHilbert.Pencils
