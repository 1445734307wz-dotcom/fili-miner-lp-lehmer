import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Complex Set
namespace Slits
def s (z : ℂ) := (1-z)/(1+z)
def B (A : ℝ) (z : ℂ) : ℂ := A * s z ^ 2 - ↑(A-1)
def q (A : ℝ) (z : ℂ) := (B A z).sqrt
def H (A : ℝ) (z : ℂ) := A * (1+s z)^2 / (1+q A z)^2

variable {A : ℝ} {z : ℂ}
lemma nz (hz : ‖z‖ < 1) : 1+z ≠ 0 := by
  intro h
  have : z = -1 := by linear_combination h
  simp [this] at hz

lemma sr (hz : ‖z‖ < 1) : 0 < (s z).re := by
  rw [s, div_re, ← add_div]
  apply div_pos _ (normSq_pos.mpr (nz hz))
  have h := pow_lt_one₀ (norm_nonneg z) hz (by decide : 2 ≠ 0)
  simp only [Complex.sq_norm, normSq_apply] at h
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im]
  nlinarith

lemma qs (A : ℝ) (z : ℂ) : q A z ^ 2 = B A z := by
  exact cpow_ofNat_inv_pow _ 2
lemma qr (A : ℝ) (z : ℂ) : (q A z).re = Real.sqrt ((‖B A z‖+(B A z).re)/2) :=
  cpow_inv_two_re _
lemma qnz (A : ℝ) (z : ℂ) : 1 + q A z ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [add_re, one_re, qr, zero_re] at h'
  linarith [Real.sqrt_nonneg ((‖B A z‖+(B A z).re)/2)]
lemma norm1 (y : ℂ) : ‖1+y‖^2 = 1+‖y‖^2+2*y.re := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, one_re, one_im]
  ring
lemma nq (A : ℝ) (z : ℂ) : ‖q A z‖^2 = ‖B A z‖ := by rw [← norm_pow,qs]
lemma Hlarge (ha : 1 ≤ A) (hz : ‖z‖ < 1) : 1 ≤ ‖H A z‖ := by
  have ha0 : 0 ≤ A := by linarith
  have hn : ‖B A z‖ ≤ A * ‖s z‖^2 + (A-1) := by
    unfold B
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, norm_pow, norm_real, norm_real, Real.norm_of_nonneg ha0,
      Real.norm_of_nonneg (sub_nonneg.mpr ha)]
  have hr : (q A z).re ^ 2 ≤ A * (s z).re^2 := by
    have h1 := congrArg Complex.re (qs A z)
    simp only [B, sq, sub_re, mul_re, mul_im, ofReal_re, ofReal_im,zero_mul,sub_zero] at h1
    have h2 := nq A z
    rw [Complex.sq_norm, normSq_apply] at h2
    rw [Complex.sq_norm, normSq_apply] at hn
    linarith
  have hl : (q A z).re ≤ A * (s z).re := by
    have hp := sr hz
    have hle : (q A z).re^2 ≤ (A * (s z).re)^2 := by
      rw [mul_pow]
      exact hr.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
    nlinarith [mul_nonneg ha0 hp.le]
  rw [H, norm_div, norm_mul, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg ha0,
    one_le_div (pow_pos (norm_pos_iff.mpr (qnz A z)) 2), norm1, norm1, nq]
  linarith

lemma zH (A : ℝ) (hz : ‖z‖ < 1) : z * H A z = (1-q A z)/(1+q A z) := by
  have h : z * (1+s z)^2 = 1 - s z ^ 2 := by
    unfold s
    have := nz hz
    field_simp
    ring
  have hq := qs A z
  rw [B, ofReal_sub, ofReal_one] at hq
  unfold H
  have := qnz A z
  field_simp
  linear_combination ↑A * h + hq

lemma slit (A : ℝ) (hz : ‖z‖ < 1) (h : ‖z * H A z‖ < 1) : B A z ∈ slitPlane := by
  by_contra hn
  rw [mem_slitPlane_iff] at hn
  push Not at hn
  have he : B A z = ((B A z).re : ℂ) := by apply Complex.ext <;> simp [hn.2]
  have hq : (q A z).re = 0 := by
    unfold q
    rw [he, Complex.re_sqrt_ofReal, Real.sqrt_eq_zero_of_nonpos hn.1]
  rw [zH A hz, norm_div, div_lt_one (norm_pos_iff.mpr (qnz A z))] at h
  have h' := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [sub_eq_add_neg, norm1, norm1, neg_re, hq, norm_neg] at h'
  linarith

lemma Hdiff (A : ℝ) (hz : ‖z‖ < 1) (h : ‖z * H A z‖ < 1) :
    DifferentiableAt ℂ (H A) z := by
  have hs : DifferentiableAt ℂ s z := by
    have hn := nz hz
    unfold s
    fun_prop (disch := assumption)
  have hb : DifferentiableAt ℂ (B A) z := by unfold B; fun_prop
  have hq : DifferentiableAt ℂ (q A) z := hb.cpow_const (slit A hz h)
  have hn := qnz A z
  unfold H
  fun_prop (disch := positivity)

lemma Hcont (A : ℝ) (hz : ‖z‖ < 1) : ContinuousAt (fun y => ‖H A y‖) z := by
  have hs : ContinuousAt s z := by
    have hn := nz hz
    unfold s
    fun_prop (disch := assumption)
  have hb : ContinuousAt (B A) z := by unfold B; fun_prop
  simp only [H, norm_div, norm_mul, norm_pow]
  apply ContinuousAt.div (continuousAt_const.mul ((continuousAt_const.add hs).norm.pow 2))
  · simp only [norm1,nq,qr]
    exact (continuousAt_const.add hb.norm).add (continuousAt_const.mul
      ((hb.norm.add (continuous_re.continuousAt.comp hb)).div_const 2).sqrt)
  · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (qnz A z))

lemma Hzero (A : ℝ) : H A 0 = A := by
  simp [H,q,B,s]
end Slits
