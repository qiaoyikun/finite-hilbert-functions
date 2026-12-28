import FiniteHilbert.QuaternaryDescent

/-! Canonical integral tables recover one and only one rational label per class. -/
open HilbertModality FiniteHilbert.Descent
namespace FiniteHilbert.Segre.Four

variable {l m : Label} {a : Classes [1,4,2]} {b : Classes [1,4,8]}

theorem Label.output_iff : l.outputTable.Represents a ↔ diagram l.vertex = a :=
  ⟨l.output_correct.unique,fun h ↦ h ▸ l.output_correct⟩

theorem Label.relation_iff : l.relationTable.Represents b ↔ dualDiagram l.vertex = b :=
  ⟨l.relation_correct.unique,fun h ↦ h ▸ l.relation_correct⟩

theorem Label.output_injective : Function.Injective outputTable := by
  intro l m he
  exact injective (diagram.injective (output_iff.mp (he.symm ▸ m.output_correct)))

theorem Label.relation_injective : Function.Injective relationTable := by
  intro l m he
  exact injective (dualDiagram.injective (relation_iff.mp (he.symm ▸ m.relation_correct)))

theorem output_labels :
    HasForm ℤ a ↔ ∃! l : Label, l.outputTable.Represents a := by
  obtain ⟨v,rfl⟩ := diagram.surjective a
  simp only [output_integral_iff,← label_iff,Label.output_iff,diagram.injective.eq_iff]
  exact ⟨fun ⟨l,h⟩ ↦ ⟨l,h,fun _ e ↦ Label.injective (e.trans h.symm)⟩,ExistsUnique.exists⟩

theorem relation_labels :
    HasForm ℤ b ↔ ∃! l : Label, l.relationTable.Represents b := by
  obtain ⟨v,rfl⟩ := dualDiagram.surjective b
  simp only [relation_integral_iff,← label_iff,Label.relation_iff,dualDiagram.injective.eq_iff]
  exact ⟨fun ⟨l,h⟩ ↦ ⟨l,h,fun _ e ↦ Label.injective (e.trans h.symm)⟩,ExistsUnique.exists⟩

theorem table_pair :
    SymSq.DualPair a b ∧ HasForm ℤ a ↔
      ∃! l : Label, l.outputTable.Represents a ∧ l.relationTable.Represents b := by
  constructor
  · rintro ⟨h,ha⟩
    obtain ⟨l,hl,hu⟩ := output_labels.mp ha
    obtain rfl := Label.output_iff.mp hl
    exact ⟨l,⟨hl,Label.relation_iff.mpr (h.unique (dual_pair _)).symm⟩,fun m hm ↦ hu m hm.1⟩
  rintro ⟨l,⟨ha,hb⟩,_⟩
  rw [← Label.output_iff.mp ha,← Label.relation_iff.mp hb]
  exact ⟨dual_pair _,l.integral.1⟩

end FiniteHilbert.Segre.Four
