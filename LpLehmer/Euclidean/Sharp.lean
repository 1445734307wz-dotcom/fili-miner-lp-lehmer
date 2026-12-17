import LpLehmer.Euclidean.Result
import LpLehmer.Arithmetic.Outer
open Polynomial NumberField
open scoped Classical
namespace LehmerL2
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [NumberField K] {x : K}

lemma poly_embeddings (hg : Generated x) (hi : IsIntegral ℤ x) :
    (minpoly ℤ x).map (Int.castRingHom ℂ) =
    ∏ σ : K →+* ℂ, (X - C (σ x)) := by
  obtain ⟨d,a,_,_,_,hmp,_⟩ := LeanEval.AlphaPolys.exists_alpha_data hi
  choose b hb using LeanEval.P2Irreducible.exists_embedding_eq hi hmp
  have hin : Function.Injective b := by
    intro i j h
    apply LeanEval.DescentBranch.injective_roots hi hmp
    rw [← hb,← hb,h]
  have hsu : Function.Surjective b := by
    intro σ
    have hσ : Small.val (minpoly ℤ x) (σ x) = 0 := by
      have hh : (Int.castRingHom ℂ) = σ.comp (algebraMap ℤ K) := Subsingleton.elim _ _
      rw [Small.val,eval_map,hh,← Polynomial.hom_eval₂,← Polynomial.aeval_def,minpoly.aeval,map_zero]
    rw [Small.val,hmp,eval_prod,Finset.prod_eq_zero_iff] at hσ
    obtain ⟨i,_,he⟩ := hσ
    simp only [eval_sub,eval_X,eval_C,sub_eq_zero] at he
    exact ⟨i,inj_eval hg ((hb i).trans he.symm)⟩
  rw [hmp]
  exact Fintype.prod_equiv (Equiv.ofBijective b ⟨hin,hsu⟩) _ _ fun i => by
    change X - C (a i) = X - C (b i x)
    rw [hb]

lemma reverse_val (hg : Generated x) (hi : IsIntegral ℤ x) (z : ℂ) :
    Small.val (minpoly ℤ x).reverse z = ∏ σ : K →+* ℂ, (1 - σ x * z) := by
  rw [Small.val,LeanEval.ArithContradiction.map_reverse_of_monic (minpoly.monic hi)]
  by_cases h : z = 0
  · rw [h,LeanEval.ReversedPoly.eval_reverse_zero ((minpoly.monic hi).map _)]
    simp
  rw [LeanEval.ReversedPoly.eval_reverse_mul h,poly_embeddings hg hi,
    natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero _),eval_prod]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,
    eval_sub,eval_X,eval_C,← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_sub,mul_inv_cancel₀ h,mul_comm z]

lemma small_reciprocal (hg : Generated x) (hn : Nontorsion x) (hu : AtUnits x)
    (h : measure x ^ 2 ≤ 2/19) : InvClosed (orbit x) := by
  let a : (K →+* ℂ) → ℂ := fun σ => σ x
  have ha (i) : 0 < ‖a i‖ := norm_pos_iff.mpr ((_root_.map_ne_zero i).mpr hn.1)
  have hs : (∑ i, Real.log ‖a i‖) = 0 := arch_sum_zero hn.1 hu
  have hp (z) : Small.val (minpoly ℤ x) z = ∏ i, (z - a i) := by
    simp only [Small.val,poly_embeddings hg (units_integral hu),eval_prod,eval_sub,eval_X,eval_C,a]
  have h0 : ‖Small.val (minpoly ℤ x) 0‖ = 1 := by
    simpa only [hp,norm_prod,zero_sub,norm_neg,Real.exp_sum, Real.exp_zero,
      Real.exp_log (ha _)] using congrArg Real.exp hs
  have hm : ‖Small.D a 0‖^2 ≤ Small.c := by
    have hl : ‖Small.D a 0‖^2 = Real.exp (∑ i, |Real.log ‖a i‖|) := by
      have he (i) : |Real.log ‖a i‖| = 2*Real.log (max 1 ‖a i‖) - Real.log ‖a i‖ := by
        rcases le_total ‖a i‖ 1 with ht | ht
        · rw [max_eq_left ht,Real.log_one,abs_of_nonpos (Real.log_nonpos (ha i).le ht)]
          ring
        · rw [max_eq_right ht,abs_of_nonneg (Real.log_nonneg ht)]
          ring
      simp only [he,Finset.sum_sub_distrib,hs,sub_zero,Finset.prod_mul_distrib,two_mul,
        Real.exp_add,Real.exp_sum,Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖a _‖)),
        Small.Dzero,sq]
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (K →+* ℂ))
      (fun _ => (1:ℝ)) (fun i => |Real.log ‖a i‖|)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      Embeddings.card,sq_abs] at hh
    rw [unit_sq hu,arch,deg] at h
    have hh' : (∑ i, |Real.log ‖a i‖|)^2 ≤ 2/19 := hh.trans h
    have hlog : 2 * (∑ i, |Real.log ‖a i‖|) ≤ Real.log 2 := by
      nlinarith [Real.log_two_gt_d9]
    have h2 := Real.exp_le_exp.mpr hlog
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at h2
    rw [hl,Small.c]
    nlinarith
  have hinv := Small.force (a := a) hp (reverse_val hg (units_integral hu)) h0 hm
  intro z hz
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨τ,ht⟩ := hinv σ
  exact Finset.mem_image.mpr ⟨τ,Finset.mem_univ _,eq_inv_of_mul_eq_one_left ht⟩

theorem sharp_proved (hg : Generated x) (hn : Nontorsion x) :
    Real.sqrt (2/19) < measure x := by
  have h : 2/19 < measure x ^ 2 := by
    by_cases hu : AtUnits x
    · by_contra! h
      exact h.not_gt (reciprocal_sq_proved hg hn hu (small_reciprocal hg hn hu h))
    exact lt_of_lt_of_le (by nlinarith [Real.log_two_gt_d9]) (finite_case hn.1 hu)
  exact (Real.sqrt_lt_sqrt (by norm_num) h).trans_eq (Real.sqrt_sq (measure_nonneg _))

theorem manuscript_proved : Manuscript₂ := by
  intro z hz hne hnt
  let _ := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  let _ := NumberField.of_module_finite ℚ (Qalpha z)
  exact sharp_proved (generator_generated z hz) (generator_nt hne hnt)

theorem exact_places (z : ℂ) (hz : IsAlgebraic ℚ z) (hne : z ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) : Real.sqrt (2/19) < placeFormula z hz := by
  rw [← exact_statement_check]
  exact manuscript_proved z hz hne hnt

#print axioms small_reciprocal
#print axioms manuscript_proved
#check manuscript_proved
#print axioms exact_places
#check exact_places
end LehmerL2
