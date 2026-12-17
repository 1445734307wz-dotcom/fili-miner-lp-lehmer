import LpLehmer.Measure.Final
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
open NumberField MeasureTheory Set
open scoped Classical ENNReal NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]

/-- The archimedean component alone has mass one. -/
lemma infinity_mass : μ (range arch) = 1 := by
  have h := arch_open.measurableSet
  have h0 (p : Nat.Primes) : pad p ⁻¹' range arch = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun g hg => ?_
    obtain ⟨k,hk⟩ := hg
    have hh := (pad_small p p g).mpr rfl
    rw [← hk,arch_nat] at hh
    exact hh.not_ge (by exact_mod_cast p.property.one_le)
  rw [μ,add_apply,Measure.map_apply arch_cont.measurable h,Measure.sum_apply _ h]
  simp [Measure.map_apply (pad_cont _).measurable h,h0]

lemma unit_compare (i : K →+* A) {x : K} (hu : LehmerL2.AtUnits x)
    {p : ℝ≥0∞} (hp : 2 ≤ p) :
    eLpNorm (f (i x)) 2 μ ≤ eLpNorm (f (i x)) p μ := by
  have hs : Function.support (f (i x)) ⊆ range arch := by
    intro y hy
    rcases cov y with ⟨g,rfl⟩|⟨q,g,rfl⟩
    · exact ⟨g,rfl⟩
    have hc := (pad_cyl i q g _).mpr rfl
    exact False.elim (hy (by rw [f,hc x,av,hu _,Real.one_rpow,Real.log_one]))
  have h : IsProbabilityMeasure (μ.restrict (range arch)) :=
    ⟨by rw [Measure.restrict_apply_univ,infinity_mass]⟩
  rw [← eLpNorm_restrict_eq_of_support_subset
    (log_locally_constant _).continuous.aestronglyMeasurable hs]
  exact (eLpNorm_le_eLpNorm_of_exponent_le hp).trans
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

lemma mem_all (p : ℝ≥0∞) {α : A} (ha : α ≠ 0) : MemLp (f α) p μ :=
  (log_locally_constant α).continuous.memLp_of_hasCompactSupport (log_compact α ha)

lemma finite_lower (i : K →+* A) {x : K} (hx : x ≠ 0)
    (v : FinitePlace K) (hv : v x ≠ 1) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * (eLpNorm (f (i x)) p μ).toReal := by
  let s := cyl i (av v)
  let c := Real.log (av v x)
  have hs : MeasurableSet s := (closed i _).measurableSet
  have he : μ s = (LehmerL2.localDegree v:ℝ≥0∞) / Module.finrank ℚ K := mass_fin i v
  have h0 : (Module.finrank ℚ K:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hμ : μ s ≠ 0 := by
    rw [he]
    exact (ENNReal.div_pos (by exact_mod_cast (LehmerL2.local_pos v).ne') (by simp)).ne'
  have hμ1 : μ s ≤ 1 := by
    rw [he, ENNReal.div_le_iff h0 (by simp),one_mul]
    have hl := LehmerL2.local_le v
    unfold LehmerL2.deg at hl
    exact_mod_cast (show LehmerL2.localDegree v ≤ Module.finrank ℚ K by exact_mod_cast hl)
  have hp' : 1 / p.toReal ≤ 1 := by
    by_cases ht : p = ∞
    · simp [ht]
    have h1 := ENNReal.toReal_mono ht hp
    norm_num at h1
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hle : ‖c‖ₑ * μ s ≤ eLpNorm (f (i x)) p μ := by
    have hmass : μ s ≤ μ s ^ (1 / p.toReal) := by
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge hμ1 hp'
    refine (mul_le_mul_right hmass ‖c‖ₑ).trans ?_
    rw [← eLpNorm_indicator_const' hs.nullMeasurableSet hμ
      (show p ≠ 0 from (lt_of_lt_of_le (by norm_num) hp).ne')]
    apply eLpNorm_mono (measurable_const.indicator hs).aestronglyMeasurable
    intro y
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy,f,hy x]
    rw [indicator_of_notMem hy,norm_zero]
    exact norm_nonneg _
  have ht := ENNReal.toReal_mono (mem_all p ((_root_.map_ne_zero i).mpr hx)).eLpNorm_lt_top.ne hle
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_eq_abs] at ht
  have hl : 0 < (LehmerL2.localDegree v:ℝ) := by exact_mod_cast LehmerL2.local_pos v
  have hd : 0 < (Module.finrank ℚ K:ℝ) := LehmerL2.deg_pos K
  refine (LehmerL2.log_abv hx v hv).trans ?_
  rw [show c = _ from logs v hx,abs_div,abs_of_pos hl] at ht
  field_simp at ht
  nlinarith

/-- Fili–Miner, Conjecture 1, for all extended real exponents from 2 to infinity. -/
theorem sharp_Lp (p : ℝ≥0∞) (hp : 2 ≤ p) (α : AlgebraicClosure ℚ)
    (h0 : α ≠ 0) (ht : ¬ IsOfFinOrder α) :
    MemLp (fun y => Real.log (val y α)) p μ ∧
    Real.sqrt (2/19) < (minpoly ℚ α).natDegree *
      (eLpNorm (fun y => Real.log (val y α)) p μ).toReal := by
  let L := IntermediateField.adjoin ℚ ({α} : Set A)
  have hi : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral _
  let _ := IntermediateField.adjoin.finiteDimensional hi
  let _ := NumberField.of_module_finite ℚ L
  let x : L := IntermediateField.AdjoinSimple.gen ℚ α
  have hn : x ≠ 0 := fun e => h0 (congrArg L.val e)
  refine ⟨mem_all p h0,?_⟩
  by_cases hu : LehmerL2.AtUnits x
  · exact (sharp_L2 α h0 ht).2.1.trans_le (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (mem_all p h0).eLpNorm_lt_top.ne (unit_compare L.val.toRingHom hu hp)) (by positivity))
  unfold LehmerL2.AtUnits at hu
  push Not at hu
  obtain ⟨v,hv⟩ := hu
  have he : Module.finrank ℚ L = (minpoly ℚ α).natDegree := IntermediateField.adjoin.finrank hi
  rw [← he]
  refine lt_of_lt_of_le ?_ (finite_lower L.val.toRingHom hn v hv hp)
  exact (Real.sqrt_lt' (by linarith [Real.log_two_gt_d9])).mpr (by nlinarith [Real.log_two_gt_d9])

theorem fili_miner_Lp :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ≥0∞, 2 ≤ p → ∀ α : AlgebraicClosure ℚ, α ≠ 0 →
    ¬ IsOfFinOrder α → c ≤ (minpoly ℚ α).natDegree *
      (eLpNorm (fun y => Real.log (val y α)) p μ).toReal :=
  ⟨Real.sqrt (2/19),by positivity,fun p hp α h0 ht => (sharp_Lp p hp α h0 ht).2.le⟩

#check sharp_Lp
#check fili_miner_Lp
#print axioms sharp_Lp
#print axioms fili_miner_Lp
end AV
