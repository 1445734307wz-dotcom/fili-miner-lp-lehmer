import LpLehmer.Arithmetic.Bridge
open NumberField
open scoped Classical
namespace LehmerL2
theorem orbit_bound_proved
    {L : Type} [Field L] [NumberField L] (x : L)
    (hi : IsIntegral ℤ x) (hn : Nontorsion x)
    (b : Bool) (hr : b = true → InvClosed (orbit x))
    (t : ℝ) (ht : 0 < t) : t ≤ ∑ z ∈ orbit x, cost b t z := by
  by_cases no : ∀ z ∈ orbit x, -z ∉ orbit x
  · have hb := orbit_step x hi hn no ((orbit x).filter (keep b))
      (fun z hz => orbit_nonzero hn.1 (Finset.mem_filter.mp hz).1) (keep_star hn.1 b hr) t
    rw [Finset.sum_filter] at hb
    exact hb
  push Not at no
  obtain ⟨z,hz,hnz⟩ := no
  have hc := closed_neg hz hnz
  have hi' := orbit_bound_proved (x^2) (hi.pow 2) hn.sq b
    (fun h => inv_sq (hr h)) (2*t) (by positivity)
  have hu := Finset.sum_le_sum (s := orbit x) (fun z _ => cost_double b t z)
  rw [sum_square_fibers hn.1 hc (cost b (2*t)), ← Finset.mul_sum] at hu
  linarith
termination_by (orbit x).card
decreasing_by
  have := double_card hn.1 hc
  have hp := Finset.card_pos.mpr (orbit_nonempty x)
  omega

theorem bound_embeddings_proved
    {L : Type} [Field L] [NumberField L] (x : L)
    (hg : Generated x) (hn : Nontorsion x) (hu : AtUnits x)
    (b : Bool) (hr : b = true → InvClosed (orbit x))
    (t : ℝ) (ht : 0 < t) :
    t ≤ ∑ σ : L →+* ℂ, cost b t (σ x) := by
  have he := orbit_bound_proved x (units_integral hu) hn b hr t ht
  rw [orbit, Finset.sum_image (inj_eval hg).injOn] at he
  exact he


section GeneratedField
variable {L : Type} [Field L] [NumberField L] {x : L}

theorem general_sq_proved
    (hg : Generated x) (hn : Nontorsion x) : 1/10 ≤ measure x ^ 2 := by
  by_cases hu : AtUnits x
  · have hc : (Fintype.card (L →+* ℂ) : ℝ) = deg L := by rw [Embeddings.card]; rfl
    have hh := bound_embeddings_proved x hg hn hu false (by simp)
      (1/deg L) (one_div_pos.mpr (deg_pos L))
    simp only [cost, keep, true_or, ite_true] at hh
    rw [unit_sq hu]
    exact base_from_slits (fun σ : L →+* ℂ => Real.log ‖σ x‖) _ (deg_pos L) hc
      (arch_sum_zero hn.1 hu) hh
  · exact le_trans (by nlinarith [Real.log_two_gt_d9]) (finite_case hn.1 hu)

theorem reciprocal_sq_proved
    (hg : Generated x) (hn : Nontorsion x) (hu : AtUnits x) (hr : InvClosed (orbit x)) :
    2/19 < measure x ^ 2 := by
  have hc : (Fintype.card (L →+* ℂ) : ℝ) = deg L := by rw [Embeddings.card]; rfl
  obtain ⟨e,he⟩ := inv_permutation hg hr
  have hh := bound_embeddings_proved x hg hn hu true (fun _ => hr)
    (1/deg L) (one_div_pos.mpr (deg_pos L))
  simp only [cost, keep, Bool.true_eq_false, false_or] at hh
  rw [unit_sq hu]
  exact sharp_from_slits (fun σ : L →+* ℂ => Real.log ‖σ x‖) _ (deg_pos L) hc e he hh

end GeneratedField
theorem original_proved : FiliMiner₂ := by
  refine ⟨Real.sqrt (1/10), by positivity, ?_⟩
  intro x hx hne hnt
  let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let _ := NumberField.of_module_finite ℚ (Qalpha x)
  exact (Real.sqrt_le_sqrt (general_sq_proved
    (generator_generated x hx) (generator_nt hne hnt))).trans_eq (Real.sqrt_sq (measure_nonneg _))


theorem explicit_places (x : ℂ) (hx : IsAlgebraic ℚ x) (hne : x ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → x^n ≠ 1) : Real.sqrt (1/10) ≤ placeFormula x hx := by
  rw [← exact_statement_check]
  let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let _ := NumberField.of_module_finite ℚ (Qalpha x)
  exact (Real.sqrt_le_sqrt (general_sq_proved (generator_generated x hx)
    (generator_nt hne hnt))).trans_eq (Real.sqrt_sq (measure_nonneg _))
#check explicit_places
#print axioms explicit_places
#check original_proved
#print axioms original_proved
#print axioms reciprocal_sq_proved
end LehmerL2
