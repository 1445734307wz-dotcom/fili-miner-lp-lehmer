import LpLehmer.Geometry.Factor
open Complex Set Metric Filter LehmerL2 ProperDisk
open scoped Topology
noncomputable section
namespace Slits
variable {ι : Type} [Fintype ι] {w : ι → ℂ} {R : ℝ}
def G (R : ℝ) (w : ι → ℂ) (z : ℂ) :=
  ∏ i, H (amp (‖w i‖/R)) (rot R (w i) z)
def F (R : ℝ) (w : ι → ℂ) (z : ℂ) := z * R * G R w z
def U (R : ℝ) (w : ι → ℂ) := {z : ℂ | ‖z‖*R < 1 ∧ ‖F R w z‖ < 1}

variable (hr : 0 < R) (hw : ∀ i, w i ≠ 0)
include hr hw
lemma low {z : ℂ} (hz : ‖z‖*R < 1) : ‖z‖*R ≤ ‖F R w z‖ := by
  rw [F,norm_mul,norm_mul,norm_real,Real.norm_of_nonneg hr.le,G,norm_prod]
  exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun i _ =>
    Hlarge (amp_ge _) (by rw [rot_norm hr (hw i)];exact hz))
lemma each {z : ℂ} (hz : z ∈ U R w) (i : ι) :
    ‖rot R (w i) z * H (amp (‖w i‖/R)) (rot R (w i) z)‖ < 1 := by
  classical
  refine lt_of_le_of_lt ?_ hz.2
  rw [norm_mul,rot_norm hr (hw i),F,norm_mul,norm_mul,norm_real,Real.norm_of_nonneg hr.le,
    G,norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun j _ =>
    Hlarge (amp_ge _) (by rw [rot_norm hr (hw j)];exact hz.1))
lemma Gdiff {z : ℂ} (hz : z ∈ U R w) : DifferentiableAt ℂ (G R w) z := by
  unfold G
  apply DifferentiableAt.fun_finsetProd
  intro i _
  exact (Hdiff _ (by rw [rot_norm hr (hw i)]; exact hz.1) (each hr hw hz i)).comp z
    (show DifferentiableAt ℂ (rot R (w i)) z by unfold rot; fun_prop)
lemma nFcont {z : ℂ} (hz : ‖z‖*R < 1) : ContinuousAt (fun x => ‖F R w x‖) z := by
  simp only [F,norm_mul,G,norm_prod]
  apply ContinuousAt.mul (continuousAt_id.norm.mul continuousAt_const)
  let V := {x : ℂ | ‖x‖*R < 1}
  have ho : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  refine ContinuousOn.continuousAt (continuousOn_finsetProd _ ?_) (ho.mem_nhds hz)
  intro i _ y hy
  exact ((Hcont _ (by rw [rot_norm hr (hw i)]; exact hy)).comp
    (show ContinuousAt (rot R (w i)) y by unfold rot; fun_prop)).continuousWithinAt
lemma uOpen : IsOpen (U R w) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h : ContinuousAt (fun x : ℂ => ‖x‖*R) z := by fun_prop
  exact inter_mem (h.eventually_lt continuousAt_const hz.1)
    ((nFcont hr hw hz.1).eventually_lt continuousAt_const hz.2)
lemma properF : ProperOn (F R w) (U R w) := by
  intro r _ h
  have he : {z ∈ U R w | ‖F R w z‖ ≤ r} =
      {z ∈ closedBall 0 (r/R) | ‖F R w z‖ ≤ r} := by
    ext z
    simp only [Set.mem_ofPred_eq, U, mem_closedBall_zero_iff, le_div_iff₀ hr]
    exact ⟨fun h' => ⟨(low hr hw h'.1.1).trans h'.2,h'.2⟩,fun h' =>
      ⟨⟨h'.1.trans_lt h,h'.2.trans_lt h⟩,h'.2⟩⟩
  rw [he]
  refine (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_closedBall.isClosed_le ?_ continuousOn_const) (fun _ hz => hz.1)
  intro z hz
  exact (nFcont hr hw (((le_div_iff₀ hr).mp (mem_closedBall_zero_iff.mp hz)).trans_lt h)).continuousWithinAt
lemma disk :
    ∃ V : Set ℂ, IsOpen V ∧ IsPreconnected V ∧ (0:ℂ) ∈ V ∧
      (∀ z ∈ V, z ≠ 0 → ∀ i, z⁻¹ ∉ ray (w i)) ∧
      DifferentiableOn ℂ (F R w) V ∧ BijOn (F R w) V (ball 0 1) ∧
      F R w 0 = 0 ∧ deriv (F R w) 0 ≠ 0 ∧
      ‖deriv (F R w) 0‖ = R * Real.exp (∑ i, inc (Real.log (‖w i‖/R))) := by
  let V := connectedComponentIn (U R w) 0
  have h0 : (0:ℂ) ∈ U R w := by simp [U,F]
  have hv : V ⊆ U R w := connectedComponentIn_subset _ _
  have ho : IsOpen V := (uOpen hr hw).connectedComponentIn
  have hc : IsPreconnected V := isPreconnected_connectedComponentIn
  have h0' := mem_connectedComponentIn h0
  have hd : DifferentiableOn ℂ (F R w) V := by
    intro z hz
    have hg := Gdiff hr hw (hv hz)
    apply DifferentiableAt.differentiableWithinAt
    unfold F
    fun_prop
  have hf : F R w 0 = 0 := by simp [F]
  have hd0 : deriv (F R w) 0 = R * G R w 0 := by
    have h := (((hasDerivAt_id' (0:ℂ)).mul_const (R:ℂ)).mul (Gdiff hr hw h0).hasDerivAt).deriv
    unfold F
    simpa [Pi.mul_def] using h
  have hdn : ‖deriv (F R w) 0‖ = R * Real.exp (∑ i, inc (Real.log (‖w i‖/R))) := by
    rw [hd0,norm_mul,norm_real,Real.norm_of_nonneg hr.le,G,norm_prod,Real.exp_sum]
    simp only [rot,zero_mul,mul_zero,Hzero,norm_real,amp,Real.norm_of_nonneg (Real.exp_pos _).le]
  have hn : deriv (F R w) 0 ≠ 0 := norm_pos_iff.mp (by rw [hdn]; positivity)
  refine ⟨V,ho,hc,h0',?_,hd,bij ho hc h0' hd hf hn ?_ (fun _ hz =>
    mem_ball_zero_iff.mpr (hv hz).2) (proper_comp (uOpen hr hw) h0 (properF hr hw)),hf,hn,hdn⟩
  · intro z hz hn' i
    exact avoid hr (hw i) hn' (slit _ (by rw [rot_norm hr (hw i)];exact (hv hz).1)
      (each hr hw (hv hz) i)) (hv hz).1
  · intro z hz h
    have hl := low hr hw (hv hz).1
    rw [h,norm_zero] at hl
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hl hr)
end Slits
