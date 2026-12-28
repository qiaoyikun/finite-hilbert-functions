import FiniteHilbert.QuarticClassifier
import FiniteHilbert.ScalarTableZ
import FiniteHilbert.Descent

/-!
# Integral quartic tables at all rational parameters

For t = n/m the replacement y ↦ ny and z ↦ tz gives the monic
coefficients 1, n, 0, m n², 0. The exceptional regular orbit has
a simpler integral equation with just two monomials.
-/

open HilbertModality
namespace FiniteHilbert.TerminalQuartic

def fourZ (b c d e : ℤ) (i : ℕ) : ℤ :=
  if i = 1 then b else if i = 2 then c else if i = 3 then d else e

def Label.entries : Label → ℕ → ℤ
  | .pure => fourZ 0 0 0 0
  | .triple => fourZ 1 0 0 0
  | .double => fourZ 0 1 0 9
  | .regular none => fourZ 0 0 0 1
  | .regular (some t) =>
    if t = 0 then fourZ 0 0 1 0
    else if t = -27/64 then fourZ 0 1 0 0
    else fourZ t.num 0 (t.den*t.num^2) 0

noncomputable def Label.monic (l : Label) : Q :=
  ⟨1,l.entries 1,l.entries 2,l.entries 3,l.entries 4⟩

theorem monic_center (l : Label) (c d e : ℚ) (hc : centeredLabel c d e = l)
    (he : l.monic = center c d e) : Has (diagram l.vertex).out.val l.monic := by
  have hn : center c d e ≠ 0 := fun h ↦ one_ne_zero (congrArg Q.a h)
  obtain ⟨a,ha,_⟩ := exists_unique hn
  have h := centeredLabel_correct ha
  rw [hc] at h
  rwa [he,← h]

theorem monic_parameter {t : ℚ} (hn : t ≠ 0) (hs : t ≠ -27/64) :
    let l := Label.regular (some t)
    Has (diagram l.vertex).out.val l.monic := by
  let l := Label.regular (some t)
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast hn
  have h : Has (diagram l.vertex).out.val (normal t t) := by
    simpa [l,Label.vertex,Vertex.form,Q.regular,ht] using diagram_has l.vertex
  have hm : (t.num : ℂ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr hn
  refine h.scale (t := (t : ℂ)) one_ne_zero hm ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Label.monic,Label.entries,if_neg hn,if_neg hs]
  all_goals norm_num [fourZ,normal]
  all_goals rw [Rat.cast_def]; field_simp <;> ring

theorem Label.monic_has (l : Label) : Has (diagram l.vertex).out.val l.monic := by
  cases l with
  | pure =>
    exact monic_center _ 0 0 0 (by norm_num [centeredLabel])
      (by norm_num [monic,entries,center,fourZ])
  | triple =>
    have h := (diagram_has Vertex.triple).swap.shear (1/4)
    convert h using 1
    norm_num [monic,entries,fourZ,Vertex.form,normal,Q.swap,Q.shear]
  | double =>
    exact monic_center _ 1 0 9 (by norm_num [centeredLabel])
      (by norm_num [monic,entries,center,fourZ])
  | regular t =>
    cases t with
    | none =>
      exact monic_center _ 0 0 1 (by norm_num [centeredLabel,ordinaryLabel])
        (by norm_num [monic,entries,center,fourZ])
    | some t =>
      by_cases ht : t = 0
      · subst t
        exact monic_center _ 0 1 0 (by norm_num [centeredLabel,ordinaryLabel])
          (by norm_num [monic,entries,center,fourZ])
      by_cases hs : t = -27/64
      · subst t
        exact monic_center _ 1 0 0 (by norm_num [centeredLabel,ordinaryLabel])
          (by norm_num [monic,entries,center,fourZ])
      exact monic_parameter ht hs

theorem Label.monic_coeff (l : Label) (i : ℕ) : (l.entries i : ℂ) = l.monic.coeff i := by
  cases l with
  | regular t => cases t <;> simp only [monic,entries,Q.coeff] <;> split_ifs <;> simp [fourZ, *]
  | _ => simp [monic,entries,Q.coeff,fourZ]

def Label.table (l : Label) : IntegralTable :=
  ScalarTail.tableZ 4 4 l.entries

theorem table_from_point {l : Label} {q : Q}
    (h : Has (diagram l.vertex).out.val q) (hn : q.a ≠ 0)
    (hc : ∀ i, (l.entries i : ℂ) = q.coeff i) :
    l.table.Represents (diagram l.vertex) := by
  rw [(chart_iff _ hn).mp h]
  exact ScalarTail.tableZ_correct frame l.entries q.coeff hc (mem _)

theorem Label.normalized (l : Label) :
    ∃ q : Q, Has (diagram l.vertex).out.val q ∧ q.a ≠ 0 ∧
      ∀ i, (l.entries i : ℂ) = q.coeff i :=
  ⟨_,l.monic_has,one_ne_zero,l.monic_coeff⟩

theorem Label.correct (l : Label) : l.table.Represents (diagram l.vertex) := by
  obtain ⟨q,hq,hn,he⟩ := l.normalized
  exact table_from_point hq hn he

theorem regular_table {t : ℚ} (_ht : t ≠ 0) :
    (Label.regular (some t)).table.Represents
      (diagram (Label.regular (some t)).vertex) :=
  Label.correct _

theorem Label.injective : Function.Injective Label.vertex := by
  intro a b
  cases a <;> cases b <;> simp [vertex]
  rename_i t s
  cases t <;> cases s <;> simp

theorem label_exists (v : Vertex) (hv : v.value ∈ (⊥ : Subfield ℂ)) :
    ∃ l : Label, l.vertex = v := by
  cases v with
  | pure => exact ⟨.pure,rfl⟩
  | triple => exact ⟨.triple,rfl⟩
  | double => exact ⟨.double,rfl⟩
  | regular t =>
    cases t with
    | none => exact ⟨.regular none,rfl⟩
    | some t =>
      have h : t ∈ (Rat.castHom ℂ).fieldRange := (bot_le : (⊥ : Subfield ℂ) ≤ _) hv
      obtain ⟨r,hr⟩ := RingHom.mem_fieldRange.mp h
      exact ⟨.regular (some r),congrArg (fun z ↦ Vertex.regular (some z)) hr⟩

theorem integral_iff (v : Vertex) :
    Descent.HasForm ℤ (diagram v) ↔ v.value ∈ (⊥ : Subfield ℂ) := by
  refine ⟨fun h ↦ (hasForm_iff _ v).mp (h.extend (⊥ : Subfield ℂ)),fun hv ↦ ?_⟩
  obtain ⟨l,rfl⟩ := label_exists _ hv
  exact Descent.hasForm_of_sparse l.correct.sparse

theorem integral_labels (a : Classes H) :
    Descent.HasForm ℤ a ↔ ∃! l : Label, l.table.Represents a := by
  constructor
  · obtain ⟨v,rfl⟩ := diagram.surjective a
    intro h
    obtain ⟨l,rfl⟩ := label_exists v ((integral_iff _).mp h)
    exact ⟨l,l.correct,fun m hm ↦ Label.injective
      (diagram.injective (m.correct.unique hm))⟩
  rintro ⟨l,h,_⟩
  exact Descent.hasForm_of_sparse h.sparse

end FiniteHilbert.TerminalQuartic
