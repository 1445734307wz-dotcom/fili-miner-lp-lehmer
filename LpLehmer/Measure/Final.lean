import LpLehmer.Measure.Theorem
import LpLehmer.Measure.Unique
import LpLehmer.Places.Ostrowski

/-!
The defining cylinder masses determine the measure on the Borel space.
The last theorem quantifies over the measure, as well as producing its existence;
there is no measure-theoretic premise to discharge.
-/
open NumberField MeasureTheory Set
open scoped Classical ENNReal NumberField
noncomputable section
namespace AV

theorem representation (w : AbsoluteValue A ℝ) (hw : w.IsNontrivial) :
    ∃! y : Y, w.IsEquiv (normalizedPlaces y).val := by
  obtain ⟨b,⟨hb,he⟩,hu⟩ := unique_representative w hw
  let t : {v : AbsoluteValue A ℝ // Normalized v} := ⟨b,(normalized_iff b).mpr hb⟩
  refine ⟨normalizedPlaces.symm t,by dsimp only; rw [normalizedPlaces.apply_symm_apply];exact he,?_⟩
  intro y hy
  apply normalizedPlaces.injective
  rw [normalizedPlaces.apply_symm_apply]
  exact Subtype.ext (hu _ ⟨(normalized_iff _).mp (normalizedPlaces y).property,hy⟩)

def CylinderLaw (ν : Measure Y) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (i : K →+* A)
    (w : AbsoluteValue K ℝ), (cyl i w).Nonempty →
    ν (cyl i w) = (w.degree ℚ : ℝ≥0∞) / Module.finrank ℚ K

theorem law : CylinderLaw μ := fun _ _ _ _ i w h => cylinder_mass i w h

theorem canonical (ν : Measure Y) (h : CylinderLaw ν) : ν = μ := by
  apply unique_measure
  intro K _ _ _ i y
  obtain ⟨w,_,he⟩ := point_abs y
  let b := w.comp i.injective
  have heq : cell i y = cyl i b := by rw [cell,he]; rfl
  have hn : (cyl i b).Nonempty := ⟨y,heq ▸ self_cell i y⟩
  rw [heq,h K i b hn,cylinder_mass i b hn]

theorem exists_unique_AV : ∃! ν : Measure Y, CylinderLaw ν :=
  ⟨μ,law,canonical⟩

theorem complex_bridge (z : ℂ) (ha : IsAlgebraic ℚ z) (hz : z ≠ 0)
    (i : LehmerL2.Qalpha z →+* A) :
    LehmerL2.M₂ z ha = (minpoly ℚ z).natDegree *
      (eLpNorm (f (i (LehmerL2.generator z))) 2 μ).toReal := by
  let _ := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let _ := NumberField.of_module_finite ℚ (LehmerL2.Qalpha z)
  have hn : LehmerL2.generator z ≠ 0 := fun he =>
    hz (congrArg (fun a : LehmerL2.Qalpha z => (a : ℂ)) he)
  have h := height i hn
  unfold LehmerL2.M₂
  rw [show Module.finrank ℚ (LehmerL2.Qalpha z) = (minpoly ℚ z).natDegree from
    IntermediateField.adjoin.finrank ha.isIntegral] at h
  exact h.symm

theorem full_statement :
    ∃! ν : Measure Y, CylinderLaw ν ∧ ν.Regular ∧ ν.IsOpenPosMeasure ∧
      (∀ s : G, MeasurePreserving (translate s) ν ν) ∧
      (∀ α : AlgebraicClosure ℚ, α ≠ 0 → ¬ IsOfFinOrder α →
        MemLp (fun y => Real.log (val y α)) 2 ν ∧
        Real.sqrt (2/19) < (minpoly ℚ α).natDegree *
          (eLpNorm (fun y => Real.log (val y α)) 2 ν).toReal ∧
        Real.sqrt (2/19) < (minpoly ℚ α).natDegree *
          Real.sqrt (∫ y, |Real.log (val y α)|^2 ∂ν)) := by
  exact ⟨μ,⟨law,regular,inferInstance,invariant,sharp_L2⟩,fun ν h => canonical ν h.1⟩

#print CylinderLaw
#check representation
#check exists_unique_AV
#check complex_bridge
#check full_statement
#print axioms representation
#print axioms exists_unique_AV
#print axioms complex_bridge
#print axioms full_statement
#print axioms all_places
#print axioms normalizedPlaces
#print axioms block_basis
#print axioms finite_completion_degree
#print axioms arch_completion_degree
#print axioms integral_places
#print axioms fili_miner_two
end AV
