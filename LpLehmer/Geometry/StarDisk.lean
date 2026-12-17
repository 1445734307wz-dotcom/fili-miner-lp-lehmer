import LpLehmer.Geometry.ProductDisk
open Set Metric LehmerL2
noncomputable section
namespace Slits
theorem star_disk {S : Finset ℂ} (hs : ∀ z ∈ S, z ≠ 0)
    {t : ℝ} (hl : (∑ z ∈ S, two t (Real.log ‖z‖)) < t) :
    ∃ (V : Set ℂ) (f : ℂ → ℂ), IsOpen V ∧ IsPreconnected V ∧ (0:ℂ) ∈ V ∧
      (∀ z ∈ V, z ≠ 0 → z⁻¹ ∉ starSet S) ∧
      DifferentiableOn ℂ f V ∧ BijOn f V (ball 0 1) ∧
      f 0 = 0 ∧ deriv f 0 ≠ 0 ∧ ‖deriv f 0‖ < 1 := by
  let R := Real.exp (-t)
  let w : (↥S ⊕ ↥S) → ℂ := Sum.elim (fun z => z.val^2) (fun z => z.val^4)
  have hw : ∀ i, w i ≠ 0 := by
    rintro (i|i)
    · exact pow_ne_zero 2 (hs i.val i.property)
    · exact pow_ne_zero 4 (hs i.val i.property)
  have hr : 0 < R := Real.exp_pos _
  obtain ⟨V,ho,hc,h0,ha,hd,hb,hf,hn,he⟩ := disk hr hw
  refine ⟨V,F R w,ho,hc,h0,?_,hd,hb,hf,hn,?_⟩
  · rintro z hz hne ⟨u,hu,hu'|hu'⟩
    · exact ha z hz hne (.inl ⟨u,hu⟩) hu'
    · exact ha z hz hne (.inr ⟨u,hu⟩) hu'
  · have hh : (∑ i, inc (Real.log (‖w i‖/R))) = ∑ z ∈ S, two t (Real.log ‖z‖) := by
      rw [Fintype.sum_sum_type,← Finset.sum_add_distrib,← Finset.sum_attach S]
      apply Finset.sum_congr rfl
      intro z _
      rw [Real.log_div (norm_ne_zero_iff.mpr (hw _)) hr.ne',
        Real.log_div (norm_ne_zero_iff.mpr (hw _)) hr.ne']
      simp [w,R,norm_pow,Real.log_pow,two,add_comm,sub_eq_add_neg]
    rw [he,hh,show R = Real.exp (-t) from rfl,← Real.exp_add,Real.exp_lt_one_iff]
    linarith
end Slits
