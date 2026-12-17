import LpLehmer.Arithmetic.Mobius
open Complex Set Metric Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Small
def outer (a z : ℂ) := if ‖a‖ ≤ 1 then 1-conj a*z else z-a
lemma outer_diff (a : ℂ) : Differentiable ℂ (outer a) := by
  unfold outer
  split_ifs <;> fun_prop
lemma outer_bound (a z : ℂ) (hz : ‖z‖ < 1) :
    outer a z ≠ 0 ∧ ‖z-a‖ ≤ ‖outer a z‖ ∧ ‖1-conj a*z‖ ≤ ‖outer a z‖ := by
  have he : ‖1-conj a*z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,mul_re,mul_im,
      conj_re,conj_im,one_re,one_im]
    ring
  have h0 : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  unfold outer
  split_ifs with h
  · have h1 : 0 ≤ 1-‖a‖^2 := by nlinarith [norm_nonneg a]
    refine ⟨sub_ne_zero.mpr ?_,?_,le_rfl⟩
    · intro hh
      have h' := congrArg norm hh
      rw [norm_one,norm_mul,norm_conj] at h'
      nlinarith [norm_nonneg z]
    · nlinarith [mul_nonneg h1 h0,norm_nonneg (1-conj a*z)]
  · have h1 : 1-‖a‖^2 ≤ 0 := by nlinarith
    refine ⟨sub_ne_zero.mpr (by rintro rfl; exact h hz.le),le_rfl,?_⟩
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 h0,norm_nonneg (z-a)]
lemma outer_zero (a : ℂ) : ‖outer a 0‖ = max 1 ‖a‖ := by
  unfold outer
  split_ifs with h
  · simp [max_eq_left h]
  simp [max_eq_right (le_of_not_ge h)]
variable {ι : Type} [Fintype ι]
def D (a : ι → ℂ) (z : ℂ) := ∏ i, outer (a i) z
lemma Dne (a : ι → ℂ) {z : ℂ} (hz : ‖z‖ < 1) : D a z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (outer_bound (a i) z hz).1
lemma Dzero (a : ι → ℂ) : ‖D a 0‖ = ∏ i, max 1 ‖a i‖ := by
  simp only [D,norm_prod,outer_zero]
lemma Ddiff (a : ι → ℂ) : Differentiable ℂ (D a) := fun _ =>
  DifferentiableAt.fun_finsetProd fun i _ => outer_diff (a i) _
lemma conjval (P : ℤ[X]) (z : ℂ) : conj (val P z) = val P (conj z) := by
  have he := Polynomial.eval_map_apply (p := P.map (Int.castRingHom ℂ)) (starRingEnd ℂ) z
  rw [Polynomial.map_map,show (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ
    from Subsingleton.elim _ _] at he
  exact he.symm
lemma force {a : ι → ℂ} {P Q : ℤ[X]}
    (hp : ∀ z, val P z = ∏ i, (z - a i))
    (hq : ∀ z, val Q z = ∏ i, (1 - a i * z))
    (h0 : ‖val P 0‖ = 1) (hm : ‖D a 0‖^2 ≤ c) :
    ∀ i, ∃ j, a j * a i = 1 := by
  let b := P.coeff 0
  have hb : (b:ℂ) = val P 0 := by
    rw [val,← coeff_zero_eq_eval_zero,coeff_map];rfl
  have hn : ‖(b:ℂ)‖ = 1 := by rw [hb,h0]
  have hb1 : (b:ℂ)^2 = 1 := by
    rw [Complex.norm_intCast] at hn
    have hh : (b:ℝ)^2 = 1 := by rw [← sq_abs,hn,one_pow]
    exact_mod_cast (show b^2 = 1 by exact_mod_cast hh)
  let P' := C b * P
  have hp' (z : ℂ) : val P' z = (b:ℂ) * val P z := by simp [P',val]
  have h0' : val P' 0 = 1 := by rw [hp',← hb,← sq,hb1]
  have hq0 : val Q 0 = 1 := by simp [hq]
  have hn0 := Dne a (z := 0) (by simp)
  have he : P' = Q := by
    apply unique ((Ddiff a).div_const (D a 0)) (div_self hn0) h0' hq0
    intro z hz
    have h1 : ‖val P' z‖ ≤ ‖D a z‖ := by
      rw [hp',norm_mul,hn,one_mul,hp,D,norm_prod,norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (outer_bound _ _ hz).2.1
    have h2 : ‖val Q z‖ ≤ ‖D a z‖ := by
      rw [← norm_conj,conjval,hq,← norm_conj (∏ i, (1-a i * conj z))]
      simp only [map_prod,map_sub,map_one,map_mul,starRingEnd_self_apply,D,norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (outer_bound _ _ hz).2.2
    have h3 : ‖D a z‖^2 ≤ c * ‖D a z / D a 0‖^2 := by
      rw [norm_div,div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos (norm_pos_iff.mpr hn0) 2),mul_comm]
      exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    exact ⟨div_ne_zero (Dne a hz) hn0,(pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3,
      (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3⟩
  intro i
  have hq' : val Q (a i) = 0 := by
    rw [← he,hp',hp,Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (a i)),mul_zero]
  rw [hq,Finset.prod_eq_zero_iff] at hq'
  obtain ⟨j,_,hj⟩ := hq'
  exact ⟨j,(sub_eq_zero.mp hj).symm⟩
end Small
