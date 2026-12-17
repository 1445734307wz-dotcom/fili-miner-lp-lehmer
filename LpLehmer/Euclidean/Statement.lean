import LpLehmer.Euclidean.Sharp

/-! A standalone statement audit. No local definitions in either theorem type. -/
open NumberField
open scoped NumberField
namespace StatementAudit

theorem all_algebraic (z : ℂ) (hz : IsAlgebraic ℚ z) (hne : z ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) :
    let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    let _ := IntermediateField.adjoin.finiteDimensional hz.isIntegral
    let _ := NumberField.of_module_finite ℚ K
    let d : ℝ := (minpoly ℚ z).natDegree
    let x : K := ⟨z,IntermediateField.mem_adjoin_simple_self ℚ z⟩
    Real.sqrt (2/19) < d * Real.sqrt (
      (∑ v : InfinitePlace K, (v.mult : ℝ) / d * |Real.log (v x)|^2) +
      ∑ᶠ v : FinitePlace K, let m : ℝ :=
        (v.maximalIdeal.asIdeal.ramificationIdx ℤ : ℝ) * v.maximalIdeal.asIdeal.inertiaDeg ℤ
        m / d * |Real.log (v x) / m|^2) :=
  LehmerL2.exact_places z hz hne hnt

theorem units (K : Type) [Field K] [NumberField K] (x : K)
    (hg : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤)
    (hi : IsIntegral ℤ x) (hj : IsIntegral ℤ x⁻¹) (hne : x ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    Real.sqrt (2/19) <
      Real.sqrt ((Module.finrank ℚ K : ℝ) * ∑ σ : K →+* ℂ, (Real.log ‖σ x‖)^2) := by
  have hu : LehmerL2.AtUnits x := by
    intro v
    have hi' (a : K) (h : IsIntegral ℤ a) : v a ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal (⟨a,h⟩ : 𝓞 K)
    have hi'' := hi' x⁻¹ hj
    rw [show v x⁻¹ = (v x)⁻¹ from map_inv₀ v.val x] at hi''
    exact le_antisymm (hi' x hi) ((inv_le_one₀ (FinitePlace.pos_iff.mpr hne)).mp hi'')
  have hn : LehmerL2.Nontorsion x := by
    refine ⟨hne,fun h => ?_⟩
    obtain ⟨n,hp,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact hnt n hp he
  change Real.sqrt (2/19) < Real.sqrt (LehmerL2.deg K * LehmerL2.arch x)
  rw [← LehmerL2.unit_sq hu,Real.sqrt_sq (LehmerL2.measure_nonneg _)]
  exact LehmerL2.sharp_proved hg hn

example : LehmerL2.FiliMiner₂ := LehmerL2.original_proved
example : LehmerL2.Manuscript₂ := LehmerL2.manuscript_proved
#print LehmerL2.FiliMiner₂
#print LehmerL2.Manuscript₂
#check all_algebraic
#check units
#print axioms all_algebraic
#print axioms units
#print axioms LehmerL2.original_proved
#print axioms LehmerL2.manuscript_proved
#print axioms LehmerL2.normalized_finite_log
end StatementAudit
