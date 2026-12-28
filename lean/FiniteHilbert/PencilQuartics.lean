import FiniteHilbert.SegreParameter
import FiniteHilbert.PencilDetLimit

/-! The determinant quartics of the twelve exceptional regular pencils. -/
noncomputable section
open HilbertModality FiniteHilbert.TerminalQuartic FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four

open scoped Classical

def kind : Fin 12 → Fin 4 := ![3,1,2,3,0,1,2,0,2,1,0,0]

def values : Fin 4 → Vec 4 := ![![0,0,0,0],![0,0,0,1],![0,0,1,1],![0,0,1,2]]

def quarticType : Fin 4 → Vertex :=
  ![Vertex.pure,.triple,.double,.regular (some special)]

theorem table_roots (i : Fin 12) : Roots (table i) (values (kind i)) := by
  intro r s
  fin_cases i <;> simp [product,table,values,kind,Fin.prod_univ_four] <;> ring_nf <;> simp

theorem singles_roots (u : Vec 4) : Roots (singles u) u := by
  intro r s
  change product [(u 0,1),(u 1,1),(u 2,1),(u 3,1)] r s = _
  simp [product,Fin.prod_univ_four,mul_assoc]

theorem values_counts :
    distinct (values 1) = 2 ∧ 1 ∈ sizes (values 1) ∧
    distinct (values 2) = 2 ∧ 2 ∈ sizes (values 2) ∧
    distinct (values 3) = 3 := by
  have h : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have e : values 2 = ![0,0,1,1] := rfl
  have k : values 3 = ![0,0,1,2] := rfl
  have j : values 1 = ![0,0,0,1] := rfl
  rw [j,e,k]
  refine ⟨?_,Finset.mem_image.mpr ⟨3,Finset.mem_univ _,?_⟩,?_,
    Finset.mem_image.mpr ⟨0,Finset.mem_univ _,?_⟩,?_⟩
  all_goals
    simp only [distinct,BinaryForms.support,minor,mult,BinaryForms.block,h,
      Finset.filter_insert,Finset.filter_singleton,Finset.image_insert,Finset.image_singleton]
    simp only [show (![0,0,0,1] : Vec 4) 2 = 0 from rfl,
      show (![0,0,0,1] : Vec 4) 3 = 1 from rfl,
      show (![0,0,1,1] : Vec 4) 2 = 1 from rfl,
      show (![0,0,1,1] : Vec 4) 3 = 1 from rfl,
      show (![0,0,1,2] : Vec 4) 2 = 1 from rfl,
      show (![0,0,1,2] : Vec 4) 3 = 2 from rfl]
    norm_num [Finset.card_insert_of_notMem]

theorem quartic_values (k : Fin 4) : quartic.map (values k) = diagram (quarticType k) := by
  obtain ⟨v,hv⟩ := diagram.surjective (quartic.map (values k))
  obtain ⟨h1,m1,h2,m2,h3⟩ := values_counts
  have hp : Valid 4 1 := ⟨by decide,by decide⟩
  have hq : Valid 4 2 := ⟨by decide,by decide⟩
  fin_cases k
  · change diagram v = quartic.one at hv
    have he := quartic.valencies_one (by decide)
    rw [← hv] at he
    change quartic.one = diagram Vertex.pure
    rw [← hv]
    cases v
    · rfl
    · norm_num [valencies_triple,valencies_double] at he
    · norm_num [valencies_triple,valencies_double] at he
    · simp [valencies_regular] at he
  · have he := quartic.valencies_two hp
    have hf := (quartic.two_iff hp _).mpr ⟨h1,m1⟩
    erw [← hf,← hv] at he
    rw [← hv]
    cases v <;> first | rfl | norm_num [valencies_pure,valencies_double,valencies_regular] at he
  · have he := quartic.valencies_two hq
    have hf := (quartic.two_iff hq _).mpr ⟨h2,m2⟩
    erw [← hf,← hv] at he
    rw [← hv]
    cases v <;> first | rfl | norm_num [valencies_pure,valencies_triple,valencies_regular] at he
  · have hm : IsMax (diagram v) := hv.symm ▸ (quartic.maximal _).mpr (by erw [h3]; decide)
    obtain ⟨t,rfl⟩ := (TerminalQuartic.maximal_iff _).mp hm
    have ht := (quartic_regular hv.symm).not.mp (by erw [← distinct_iff,h3]; decide)
    rw [← hv,not_not.mp ht]
    rfl

end FiniteHilbert.Segre.Four
