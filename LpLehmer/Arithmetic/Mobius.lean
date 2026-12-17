import LpLehmer.Euclidean.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Reverse
open Complex Set Metric Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Small
open Filter
open scoped Topology
def c : ℝ := 29/20
def den (p d : ℂ) := ↑c * d - p
lemma mobius {p d : ℂ} (hd : d ≠ 0) (hp : ‖p‖^2 ≤ c * ‖d‖^2) :
    den p d ≠ 0 ∧ ‖(p-d)/den p d‖ ≤ 1 := by
  have he : ‖den p d‖^2 - c*‖p-d‖^2 = (c-1)*(c*‖d‖^2-‖p‖^2) := by
    simp only [den,Complex.sq_norm,normSq_apply,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
    ring
  have h : ‖p-d‖^2 ≤ ‖den p d‖^2 := by
    have h1 : 1 ≤ c := by unfold c; norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hp),sq_nonneg ‖p-d‖]
  have hn : den p d ≠ 0 := by
    intro heq
    rw [heq,norm_zero] at h
    have e : p-d = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (p-d)])
    have e' : (↑c-1 : ℂ)*d = 0 := by unfold den at heq; linear_combination heq + e
    exact (mul_ne_zero (by unfold c; norm_num) hd) e'
  exact ⟨hn,by rw [norm_div,div_le_one (norm_pos_iff.mpr hn)]; nlinarith [norm_nonneg (den p d)]⟩

lemma maximum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (n : ℕ) (hb : ∀ z : ℂ, ‖z‖ < 1 → ‖z^n * f z‖ ≤ 2) : ‖f 0‖ ≤ 2 := by
  have hl : ∀ᶠ r : ℝ in 𝓝[<] 1, r^n * ‖f 0‖ ≤ 2 := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with r hr hr'
    have h0 : 0 < r := hr'
    have hc : closure (ball (0:ℂ) r) ⊆ ball 0 1 := by
      rw [closure_ball _ h0.ne']
      exact closedBall_subset_ball hr
    have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0:ℂ)) (r := r)) (hf.mono hc).diffContOnCl
      (C := 2/r^n) (fun z hz => ?_) (subset_closure (mem_ball_self h0))
    · exact (le_div_iff₀' (pow_pos h0 n)).mp hm
    · rw [frontier_ball _ h0.ne',mem_sphere_zero_iff_norm] at hz
      have h := hb z (hz.trans_lt hr)
      rw [norm_mul,norm_pow,hz] at h
      exact (le_div_iff₀' (pow_pos h0 n)).mpr h
  have ht : Continuous (fun r : ℝ => r^n * ‖f 0‖) := by fun_prop
  simpa using le_of_tendsto (ht.continuousWithinAt (s := Set.Iio 1) (x := 1)) hl

def val (P : ℤ[X]) (z : ℂ) := (P.map (Int.castRingHom ℂ)).eval z
lemma gap {P Q : ℤ[X]} (h : P ≠ Q) :
    ∃ (n : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ 1 ≤ ‖g 0‖ ∧
      ∀ z : ℂ, val P z - val Q z = z^n * g z := by
  let n := (P-Q).natTrailingDegree
  have hd : X^n ∣ P-Q := X_pow_dvd_iff.mpr fun i hi =>
    by by_contra he; exact hi.not_ge (natTrailingDegree_le_of_ne_zero he)
  obtain ⟨R,he⟩ := hd
  have hn : (P-Q).coeff n ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr (sub_ne_zero.mpr h)
  rw [he,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at hn
  refine ⟨n,val R,(R.map _).differentiable,?_,?_⟩
  · rw [val,← coeff_zero_eq_eval_zero,coeff_map]
    simp only [Int.coe_castRingHom,Complex.norm_intCast]
    exact_mod_cast (show 1 ≤ |R.coeff 0| from Int.one_le_abs hn)
  · intro z
    simp only [val,← eval_sub,← Polynomial.map_sub,he,Polynomial.map_mul,
      Polynomial.map_pow,map_X,eval_mul,eval_pow,eval_X]

set_option maxHeartbeats 800000 in
lemma unique {P Q : ℤ[X]} {D : ℂ → ℂ} (hd : Differentiable ℂ D) (hd0 : D 0 = 1)
    (hp : val P 0 = 1) (hq : val Q 0 = 1)
    (hb : ∀ z : ℂ, ‖z‖ < 1 → D z ≠ 0 ∧ ‖val P z‖^2 ≤ c * ‖D z‖^2 ∧
      ‖val Q z‖^2 ≤ c * ‖D z‖^2) : P = Q := by
  by_contra h
  obtain ⟨n,g,hg,hg0,hpQ⟩ := gap h
  let f := fun z => (↑c-1 : ℂ) * D z * g z / (den (val P z) (D z) * den (val Q z) (D z))
  have hp' : Differentiable ℂ (val P) := (P.map _).differentiable
  have hq' : Differentiable ℂ (val Q) := (Q.map _).differentiable
  have hf : DifferentiableOn ℂ f (ball 0 1) := by
    intro z hz
    obtain ⟨hn,h1,h2⟩ := hb z (mem_ball_zero_iff.mp hz)
    apply DifferentiableAt.differentiableWithinAt
    have hden := mul_ne_zero (mobius hn h1).1 (mobius hn h2).1
    unfold den at hden
    unfold f den
    fun_prop (disch := exact hden)
  have hf' : ∀ z : ℂ, ‖z^n * f z‖ ≤ 2 ∨ 1 ≤ ‖z‖ := by
    intro z
    by_cases hz : ‖z‖ < 1
    · left
      obtain ⟨hn,h1,h2⟩ := hb z hz
      obtain ⟨hn1,hp1⟩ := mobius hn h1
      obtain ⟨hn2,hp2⟩ := mobius hn h2
      have he : z^n * f z = (val P z - D z)/den (val P z) (D z) -
          (val Q z - D z)/den (val Q z) (D z) := by
        unfold f
        field_simp
        unfold den
        linear_combination -(↑c-1 : ℂ) * D z * hpQ z
      rw [he]
      exact (norm_sub_le ..).trans (by linarith)
    exact Or.inr (le_of_not_gt hz)
  have hm := maximum hf n fun z hz => (hf' z).resolve_right hz.not_ge
  have hc : (↑c-1:ℂ) ≠ 0 := by unfold c; norm_num
  have he : f 0 = g 0/(↑c-1) := by
    simp only [f,den,hp,hq,hd0,mul_one]
    field_simp
  rw [he,norm_div,← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg
    (by unfold c; norm_num),div_le_iff₀ (by unfold c; norm_num)] at hm
  unfold c at hm
  linarith
end Small
