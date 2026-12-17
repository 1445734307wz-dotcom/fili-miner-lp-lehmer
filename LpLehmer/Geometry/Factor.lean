import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import LpLehmer.Geometry.Slits
import LpLehmer.Geometry.Proper
import LpLehmer.Euclidean.Basic
open Complex Set Metric Filter LehmerL2
open scoped Topology
noncomputable section
namespace Slits
def amp (a : ℝ) := Real.exp (inc (Real.log a))
lemma amp_ge (a : ℝ) : 1 ≤ amp a := by
  rw [amp,Real.one_le_exp_iff,inc]
  exact mul_nonneg (by norm_num) (Real.log_nonneg (Real.one_le_cosh _))
lemma amp_eq {a : ℝ} (ha : 1 ≤ a) : amp a = (a+1)^2/(4*a) := by
  rw [amp,inc,max_eq_left (Real.log_nonneg ha), two_mul, Real.exp_add,
    Real.exp_log (Real.cosh_pos _), Real.cosh_eq, Real.exp_neg]
  have h : Real.exp (Real.log a/2)^2 = a := by
    rw [sq, ← Real.exp_add,add_halves,Real.exp_log (by linarith)]
  set c := Real.exp (Real.log a/2)
  have hp : c ≠ 0 := (Real.exp_pos _).ne'
  rw [← h]
  field_simp
  ring

lemma cut {a u : ℝ} (hu : 0 < u) (hu' : u < 1) (ha : 1 ≤ a*u) :
    B (amp a) (u:ℂ) ∉ slitPlane := by
  have ha' : 1 ≤ a := by nlinarith
  have h0 : 0 < a := by linarith
  let b := ((1-a*u)*(a-u))/(a*(1+u)^2)
  have hb : b ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by positivity)
  have he : B (amp a) (u:ℂ) = (b:ℂ) := by
    unfold B s b
    rw [amp_eq ha']
    push_cast
    have h1 : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
    have h2 : 1+(u:ℂ) ≠ 0 := by exact_mod_cast (show 1+u ≠ 0 by linarith)
    field_simp
    ring
  rw [he,ofReal_mem_slitPlane]
  exact not_lt.mpr hb

def rot (R : ℝ) (w z : ℂ) := (w / ↑‖w‖) * (z * R)
lemma rot_norm {R : ℝ} (hr : 0 < R) {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    ‖rot R w z‖ = ‖z‖*R := by
  simp only [rot,norm_mul,norm_div,norm_real,Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hw),one_mul]

lemma avoid {R : ℝ} (hr : 0 < R) {w : ℂ} (hw : w ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (h : B (amp (‖w‖/R)) (rot R w z) ∈ slitPlane) (h1 : ‖z‖*R < 1) :
    z⁻¹ ∉ ray w := by
  rintro ⟨v,hv,hv',he⟩
  have hv0 : 0 < v := hv.lt_of_ne (by
    rintro rfl
    simp [hz] at he)
  have hw' := norm_pos_iff.mpr hw
  let u := R/(v*‖w‖)
  have hu : 0 < u := by unfold u; positivity
  have he' : rot R w z = (u:ℂ) := by
    have hz' : z = ((v:ℂ)*w)⁻¹ := by rw [← he, inv_inv]
    rw [hz']
    unfold rot u
    push_cast
    have h2 := ofReal_ne_zero.mpr hw'.ne'
    have h3 := ofReal_ne_zero.mpr hv0.ne'
    field_simp
  have hu' : u < 1 := by
    rw [← rot_norm hr hw, he',norm_real,Real.norm_of_nonneg hu.le] at h1
    exact h1
  have hvu : 1 ≤ ‖w‖/R*u := by
    unfold u
    field_simp
    exact hv'
  rw [he'] at h
  exact cut hu hu' hvu h
end Slits
