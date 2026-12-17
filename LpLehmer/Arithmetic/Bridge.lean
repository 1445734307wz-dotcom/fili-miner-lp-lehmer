import LpLehmer.Arithmetic.Foundation
import LpLehmer.Geometry.StarDisk
-- Polynomial degree bookkeeping adapted from mlgraham's DescentInduction.lean
-- (Apache 2.0, docs/LICENSE-Dimitrov.txt). The disk estimate here is specific to L².
open Polynomial NumberField Set Metric
open LeanEval.InvertedComplement LeanEval.MainChain LeanEval.Hedgehog
open scoped Classical
namespace LehmerL2
set_option maxHeartbeats 1000000
theorem orbit_step {K : Type} [Field K] [NumberField K] (α : K)
    (hint : IsIntegral ℤ α) (hn : Nontorsion α)
    (no : ∀ z ∈ orbit α, -z ∉ orbit α)
    (S : Finset ℂ) (hs : ∀ z ∈ S, z ≠ 0) (hc : starSet (orbit α) ⊆ starSet S)
    (t : ℝ) : t ≤ ∑ z ∈ S, two t (Real.log ‖z‖) := by
    by_contra! h
    obtain ⟨V,f,ho,hcon,h0,ha,hdiff,hbij,hf,hder,hlt⟩ := Slits.star_disk hs h
    obtain ⟨d, x, P₂, P₄, gs, hmp, hP₂, hP₄, hg0, hg2⟩ :=
      LeanEval.AlphaPolys.exists_alpha_data hint
    have hinjZC : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by simpa using hab
    have hdd : d = (minpoly ℤ α).natDegree := by
      have h := congrArg Polynomial.natDegree hmp
      rw [Polynomial.natDegree_map_eq_of_injective hinjZC,
        Polynomial.natDegree_prod _ _ fun i _ => Polynomial.X_sub_C_ne_zero _] at h
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at h
      exact h.symm
    have hd : 0 < d := by
      rw [hdd]
      exact minpoly.natDegree_pos hint
    have hmon2 : P₂.Monic := by
      refine (Function.Injective.monic_map_iff hinjZC).mpr ?_
      rw [hP₂]
      exact monic_prod_X_sub_C (fun i => x i ^ 2) Finset.univ
    have hmon4 : P₄.Monic := by
      refine (Function.Injective.monic_map_iff hinjZC).mpr ?_
      rw [hP₄]
      exact monic_prod_X_sub_C (fun i => x i ^ 4) Finset.univ
    have hdegeq : P₄.natDegree = P₂.natDegree := by
      have h2 : P₂.natDegree = d := by
        rw [← Polynomial.natDegree_map_eq_of_injective hinjZC, hP₂,
          Polynomial.natDegree_prod _ _ fun i _ => Polynomial.X_sub_C_ne_zero _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      have h4 : P₄.natDegree = d := by
        rw [← Polynomial.natDegree_map_eq_of_injective hinjZC, hP₄,
          Polynomial.natDegree_prod _ _ fun i _ => Polynomial.X_sub_C_ne_zero _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [h2, h4]
    have hinj : Function.Injective fun i => x i ^ 2 := by
      by_contra hni
      obtain ⟨z,hz⟩ := orbit_nonempty α
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨τ,he⟩ := LeanEval.DescentBranch.exists_neg_embedding hint hmp hni σ
      exact no _ (Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩)
        (Finset.mem_image.mpr ⟨τ,Finset.mem_univ _,he⟩)
    have hirr := LeanEval.P2Irreducible.irreducible_of_injective hint hd hmp hP₂ hinj
    have hx : ∀ i, x i ∈ orbit α := by
      intro i
      obtain ⟨σ,hσ⟩ := LeanEval.P2Irreducible.exists_embedding_eq hint hmp i
      exact Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,hσ⟩
    have hsub : V ⊆ invCompl (spikes x) := by
      intro z hz
      by_cases hne : z = 0
      · exact Or.inl hne
      right
      intro h'
      apply ha z hz hne
      apply hc
      obtain ⟨j,s,u,hs',hu,hsu,he⟩ := mem_hedgehog.mp h'
      rw [smul_zero,zero_add,Complex.real_smul] at he
      rcases j with i|i
      · exact ⟨_,hx i,Or.inl ⟨u,hu,by linarith,he.symm⟩⟩
      · exact ⟨_,hx i,Or.inr ⟨u,hu,by linarith,he.symm⟩⟩
    let M := 1 + ∑ j, ‖spikes x j‖
    have hm : 0 < M := by unfold M; positivity
    have hbb : ∀ j, ‖spikes x j‖ ≤ M := by
      intro j
      exact (Finset.single_le_sum (f := fun k => ‖spikes x k‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
    exact hn.2 (isOfFinOrder_of_conformal hint hn.1 hd hmp hP₂ hP₄ hmon2 hmon4 hdegeq hg0 hg2
      hirr hm hbb hsub ho hcon h0 hdiff hbij hf hder hlt)
#print axioms orbit_step
end LehmerL2
