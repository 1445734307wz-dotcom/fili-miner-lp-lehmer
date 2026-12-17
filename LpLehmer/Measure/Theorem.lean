import LpLehmer.Measure.Regular
import LpLehmer.Euclidean.Statement
open NumberField MeasureTheory Set
open scoped Classical ENNReal NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]

/-- Allcock–Vaaler cylinder formula, with the literal degree of the completions. -/
theorem cylinder_mass (i : K →+* A) (w : AbsoluteValue K ℝ)
    (hw : (cyl i w).Nonempty) :
    μ (cyl i w) = (w.degree ℚ : ℝ≥0∞) / Module.finrank ℚ K := by
  obtain ⟨y,hy⟩ := hw
  rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
  · let v := InfinitePlace.mk (res c0 i g)
    have he : w = v.val := AbsoluteValue.ext fun x => (hy x).symm
    rw [he,arch_completion_degree]
    exact mass_inf i v
  · let v := placeP (res (cp p) i g)
    have he : w = finiteAbs v := AbsoluteValue.ext fun x =>
      (hy x).symm.trans ((restrict_p (res (cp p) i g) x).trans (finiteAbs_apply v x).symm)
    rw [he,finite_completion_degree,show ⇑(finiteAbs v) = av v from funext (finiteAbs_apply v)]
    exact mass_fin i v

/-- Integral over all places = sum over completions of any field of definition. -/
theorem integral_places (i : K →+* A) (x : K) (hx : x ≠ 0) :
    (∫ y, |Real.log (val y (i x))|^2 ∂μ) =
      (∑ v : InfinitePlace K, (v.val.degree ℚ : ℝ) / Module.finrank ℚ K *
        |Real.log (v x)|^2) +
      (∑ᶠ v : FinitePlace K, ((finiteAbs v).degree ℚ : ℝ) / Module.finrank ℚ K *
        |Real.log (finiteAbs v x)|^2) := by
  simp only [sq_abs,arch_completion_degree,finite_completion_degree,finiteAbs_apply]
  exact (integral_formula i hx).2

theorem arbitrary_field (i : K →+* A) {x : K} (hx : x ≠ 0) :
    (Module.finrank ℚ K : ℝ) * Real.sqrt (∫ y, |Real.log (val y (i x))|^2 ∂μ) =
    LehmerL2.measure x := by
  simp only [sq_abs]
  rw [← height i hx,norm_formula i hx,← (integral_formula i hx).2]
  rfl

/-- The actual algebraic closure and its logarithmic place function, without a choice of representative. -/
theorem sharp_L2 (α : A) (h0 : α ≠ 0) (ht : ¬ IsOfFinOrder α) :
    MemLp (f α) 2 μ ∧
    Real.sqrt (2/19) < (minpoly ℚ α).natDegree * (eLpNorm (f α) 2 μ).toReal ∧
    Real.sqrt (2/19) < (minpoly ℚ α).natDegree *
      Real.sqrt (∫ y, |Real.log (val y α)|^2 ∂μ) := by
  let L := IntermediateField.adjoin ℚ ({α} : Set A)
  have hi : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral _
  let _ := IntermediateField.adjoin.finiteDimensional hi
  let _ := NumberField.of_module_finite ℚ L
  let x : L := IntermediateField.AdjoinSimple.gen ℚ α
  have hg : LehmerL2.Generated x := by
    unfold LehmerL2.Generated
    apply (IntermediateField.lift_inj _ _).mp
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
    rfl
  have hn : LehmerL2.Nontorsion x := by
    refine ⟨fun e => h0 (congrArg L.val e),fun h => ht ?_⟩
    obtain ⟨n,hp,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hp,?_⟩
    have e := congrArg L.val he
    rw [map_pow,map_one] at e
    exact e
  have hs := LehmerL2.sharp_proved hg hn
  have he : Module.finrank ℚ L = (minpoly ℚ α).natDegree := IntermediateField.adjoin.finrank hi
  rw [← he]
  exact ⟨memL2 L.val.toRingHom hn.1,hs.trans_eq (height L.val.toRingHom hn.1).symm,
    hs.trans_eq (arbitrary_field L.val.toRingHom hn.1).symm⟩

theorem fili_miner_two :
    ∃ c : ℝ, 0 < c ∧ ∀ α : AlgebraicClosure ℚ, α ≠ 0 → ¬ IsOfFinOrder α →
      c ≤ (minpoly ℚ α).natDegree *
        (eLpNorm (fun y : Y => Real.log (val y α)) 2 μ).toReal :=
  ⟨Real.sqrt (2/19),by positivity,fun α h0 ht => (sharp_L2 α h0 ht).2.1.le⟩

#print AbsoluteValue.degree
#check cylinder_mass
#check integral_places
#check sharp_L2
#check fili_miner_two
#print axioms cylinder_mass
#print axioms integral_places
#print axioms sharp_L2
#print axioms fili_miner_two
end AV
