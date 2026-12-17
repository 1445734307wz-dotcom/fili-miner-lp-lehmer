import LpLehmer.LocalFields.Finite
open NumberField
open scoped NumberField Classical
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
def fibre (p : ℕ) [Fact p.Prime] (v : FinitePlace K) :=
  Finset.univ.filter (fun σ : PE p K => placeP σ = v)

lemma power_gen (v : FinitePlace K) :
    ∃ (x : 𝓞 K) (n : ℕ), x ≠ 0 ∧ n ≠ 0 ∧
    Ideal.span {x} = v.maximalIdeal.asIdeal ^ n := by
  let n := Nat.card (ClassGroup (𝓞 K))
  have hn : 0 < n := Nat.card_pos
  have : Submodule.IsPrincipal (v.maximalIdeal.asIdeal ^ n) :=
    ClassGroup.isPrincipal_pow_card _
  obtain ⟨x,hx⟩ := Submodule.IsPrincipal.principal (v.maximalIdeal.asIdeal ^ n)
  refine ⟨x,n,?_,hn.ne',hx.symm⟩
  intro he
  have h : v.maximalIdeal.asIdeal ^ n = ⊥ := hx.trans (Ideal.span_singleton_eq_bot.mpr he)
  exact pow_ne_zero n v.maximalIdeal.ne_bot h

lemma prod_n (x : 𝓞 K) (p : ℕ) [Fact p.Prime] :
    ∏ σ : PE p K, ‖σ (x:K)‖ = ‖((Algebra.norm ℤ x : ℤ) : PadicAlgCl p)‖ := by
  rw [← norm_prod]
  congr 1
  have he := Algebra.norm_eq_prod_embeddings ℚ (PadicAlgCl p) (x:K)
  rw [← Algebra.coe_norm_int x,map_intCast] at he
  exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K (PadicAlgCl p))
    (fun σ => σ (x:K)) (fun σ => σ (x:K)) (fun _ => rfl)).trans he.symm

lemma fibre_card (v : FinitePlace K) (hv : Over v p) :
    (fibre p v).card = LehmerL2.localDegree v := by
  have hp : Nat.Prime p := Fact.out
  have hi := v.maximalIdeal.isPrime
  have : v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := hv
  obtain ⟨x,n,hx,hn,hxI⟩ := power_gen v
  have hne : (x:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx
  have hxlt : v x < 1 := by
    rw [← FinitePlace.norm_embedding_eq,FinitePlace.norm_lt_one_iff_mem K,
        ← Ideal.span_singleton_le_iff_mem,hxI]
    exact Ideal.pow_le_self hn
  have hnrm : (Algebra.norm ℤ x).natAbs = (p ^ v.maximalIdeal.asIdeal.inertiaDeg ℤ)^n := by
    rw [← Ideal.absNorm_span_singleton,hxI,map_pow,← Ideal.natAbs_pow_inertiaDeg (p:ℤ)]
    simp
  have hval : v x = ((p:ℝ)⁻¹ ^ v.maximalIdeal.asIdeal.inertiaDeg ℤ)^n := by
    have he := v.apply_mul_absNorm_pow_eq_one hx
    rw [hxI,multiplicity_pow_self_of_prime v.maximalIdeal.prime,
      ← Ideal.natAbs_pow_inertiaDeg (p:ℤ)] at he
    simp only [Int.natAbs_natCast,Nat.cast_pow] at he
    rw [inv_pow,inv_pow]
    exact eq_inv_of_mul_eq_one_left he
  have hprod : ∏ σ : PE p K, ‖σ (x:K)‖ = v x := by
    rw [prod_n,hval]
    have hc : ‖(p:PadicAlgCl p)‖ = (p:ℝ)⁻¹ := by
      rw [← PadicAlgCl.valuation_coe,PadicAlgCl.valuation_p];simp
    rcases Int.natAbs_eq_iff.mp hnrm with h|h <;> simp [h,norm_pow,hc]
  have hf : ∀ σ : PE p K, σ ∈ Finset.univ → ‖σ (x:K)‖ ≠ 1 → placeP σ = v := by
    intro σ _ hs
    have hw := (placeP σ).maximalIdeal.isPrime
    have hs' : placeP σ x ≠ 1 := by
      intro h
      exact hs (by rw [restrict_p,av,h,Real.one_rpow])
    rw [ne_eq,← FinitePlace.norm_embedding_eq,FinitePlace.norm_eq_one_iff_notMem K _ x,
      not_not,← Ideal.span_singleton_le_iff_mem,hxI,Ideal.IsPrime.pow_le_iff hn] at hs'
    apply FinitePlace.maximalIdeal_injective
    exact IsDedekindDomain.HeightOneSpectrum.ext
      (v.maximalIdeal.isMaximal.eq_of_le hw.ne_top hs').symm
  rw [← Finset.prod_filter_of_ne hf] at hprod
  have hg : av v x ^ (fibre p v).card = v x := by
    rw [← hprod] -- only rewrite the right side before replacing the factors
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun σ hs => by rw [restrict_p,(Finset.mem_filter.mp hs).2]
  have hlog := congrArg Real.log hg
  rw [Real.log_pow,logs v hne] at hlog
  have h0 : (LehmerL2.localDegree v:ℝ) ≠ 0 := by exact_mod_cast (LehmerL2.local_pos v).ne'
  have h1 : Real.log (v x) ≠ 0 := (Real.log_neg (FinitePlace.pos_iff.mpr hne) hxlt).ne
  field_simp at hlog
  exact_mod_cast hlog

lemma realizes (v : FinitePlace K) (hv : Over v p) :
    ∃ σ : PE p K, ∀ x, ‖σ x‖ = av v x := by
  have hp := LehmerL2.local_pos v
  rw [← fibre_card v hv] at hp
  obtain ⟨σ,hs⟩ := Finset.card_pos.mp hp
  exact ⟨σ,fun x => by rw [restrict_p,(Finset.mem_filter.mp hs).2]⟩
end AV
