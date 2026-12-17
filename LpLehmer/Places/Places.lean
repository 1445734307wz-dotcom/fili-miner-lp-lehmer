import LpLehmer.Measure.Integral
import LpLehmer.LocalFields.Completion
import Mathlib.Analysis.Normed.Algebra.GelfandMazur
open NumberField MeasureTheory Set
open scoped Classical ENNReal Topology NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]

section
variable {F L : Type} [NormedField F] [NormedAlgebra ℝ F] [NormedField L]
  [NormedAlgebra ℝ L]
lemma contract [FiniteDimensional ℝ F] (j : F →ₐ[ℝ] L) (x : F) : ‖j x‖ ≤ ‖x‖ := by
  by_cases h : x = 0
  · simp [h]
  by_contra! he
  let T := LinearMap.toContinuousLinearMap j.toLinearMap
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖T‖ ((one_lt_div (norm_pos_iff.mpr h)).mpr he)
  rw [div_pow,lt_div_iff₀ (pow_pos (norm_pos_iff.mpr h) _)] at hn
  have hT : ‖j (x^n)‖ ≤ ‖T‖ * ‖x^n‖ := T.le_opNorm _
  rw [map_pow,norm_pow,norm_pow] at hT
  exact hn.not_ge hT
lemma isom_norm [FiniteDimensional ℝ L] (j : F ≃ₐ[ℝ] L) (x : F) : ‖j x‖ = ‖x‖ := by
  have := j.symm.toLinearEquiv.finiteDimensional
  refine le_antisymm (contract j.toAlgHom x) ?_
  simpa using contract j.symm.toAlgHom (j x)
end

def Normalized (w : AbsoluteValue A ℝ) : Prop :=
  (∀ q : ℚ, w (q:A) = ‖q‖) ∨
  (IsNonarchimedean w ∧ ∃ p : Nat.Primes, w (p.val:A) = (p.val:ℝ)⁻¹)

lemma arch_embed (w : AbsoluteValue A ℝ) (h : ∀ q : ℚ, w (q:A) = ‖q‖) :
    ∃ e : A →+* ℂ, ∀ x, ‖e x‖ = w x := by
  let F := w.Completion
  let j := algebraMap A w.Completion
  have hj (x : A) : ‖j x‖ = w x := by
    rw [show j = algebraMap A w.Completion from rfl,
      AbsoluteValue.Completion.algebraMap_def,AbsoluteValue.Completion.norm_coe]
    rfl
  let : NormedAlgebra ℚ F := ⟨by
    intro q x
    rw [Algebra.smul_def,norm_mul]
    have hq : algebraMap ℚ F q = j (q:A) :=
      DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ F) (j.comp (Rat.castHom A))) q
    rw [hq,hj,h]⟩
  let : NormedAlgebra ℝ F := normedAlgebraReal F
  rcases NormedAlgebra.Real.nonempty_algEquiv_or F with h₁|h₂
  · let e := Classical.choice h₁
    exact ⟨Complex.ofRealHom.comp (e.toRingEquiv.toRingHom.comp j),
      fun x => (Complex.norm_real (e (j x))).trans ((isom_norm e _).trans (hj x))⟩
  let e := Classical.choice h₂
  exact ⟨e.toRingEquiv.toRingHom.comp j,fun x => (isom_norm e _).trans (hj x)⟩

lemma pad_restrict (w : AbsoluteValue A ℝ) (h : IsNonarchimedean w)
    (p : Nat.Primes) (hp : w (p.val:A) = (p.val:ℝ)⁻¹) (i : K →+* A) :
    ∃ σ : PE p.val K, ∀ x, ‖σ x‖ = w (i x) := by
  let b := w.comp i.injective
  have hb : IsNonarchimedean b := fun x y => by
    change w (i (x+y)) ≤ _
    rw [map_add]
    exact h _ _
  have he : b (p.val:K) = (p.val:ℝ)⁻¹ := by
    change w (i _) = _
    rw [map_natCast,hp]
  have hlt := he.trans_lt (prime_lt p.val)
  have hne : (p.val:K) ≠ 0 := by exact_mod_cast p.property.ne_zero
  obtain ⟨v,hv,_⟩ := exists_finitePlace_equiv hb ⟨_,hne,hlt.ne⟩
  have hl : v (p.val:K) < 1 := hv.lt_one_iff.mp hlt
  have ho : Over v p.val := by
    rw [Over,Ideal.liesOver_span_iff v.maximalIdeal.isPrime.ne_top
      (Nat.prime_iff_prime_int.mp p.property),← FinitePlace.norm_lt_one_iff_mem K,
      FinitePlace.norm_embedding_eq]
    simpa using hl
  obtain ⟨σ,hσ⟩ := realizes v ho
  obtain ⟨r,_,hr⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hv.symm
  have hpow (x : K) : v x ^ r = b x := congrFun hr x
  have hh : r = (m v)⁻¹ := (Real.rpow_right_inj (FinitePlace.pos_iff.mpr hne) hl.ne).mp
    ((hpow p.val).trans (he.trans ((prime_norm σ).symm.trans (hσ _))))
  exact ⟨σ,fun x => (hσ x).trans (by rw [av,← hh];exact hpow x)⟩

lemma globalize {E : Type} [NormedField E] [CharZero E] [IsAlgClosed E]
    (e : A →+* E) (y : A → ℝ)
    (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* A),
      ∃ σ : L →+* E, ∀ x, ‖σ x‖ = y (i x)) :
    ∃ g : G, ∀ x, y x = ‖e (g x)‖ := by
  let t (x : A) := {g : G | y x = ‖e (g x)‖}
  have ht (x : A) : IsClosed (t x) :=
    isClosed_eq continuous_const ((lc x).comp (fun z => ‖e z‖)).continuous
  have hf (u : Finset A) : (univ ∩ ⋂ x ∈ u, t x).Nonempty := by
    let L := IntermediateField.adjoin ℚ (u:Set A)
    have : FiniteDimensional ℚ L :=
      IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
    let _ := NumberField.of_module_finite ℚ L
    obtain ⟨σ,hσ⟩ := h L L.val.toRingHom
    obtain ⟨j,rfl⟩ := lift_emb e σ
    obtain ⟨g,rfl⟩ := trans_emb L.val.toRingHom j
    exact ⟨g,mem_univ _,mem_iInter₂.mpr fun x hx =>
      (hσ ⟨x,IntermediateField.mem_adjoin_of_mem ℚ hx⟩).symm⟩
  obtain ⟨g,_,hg⟩ := isCompact_univ.inter_iInter_nonempty t ht hf
  exact ⟨g,fun x => mem_iInter.mp hg x⟩

theorem all_places (w : AbsoluteValue A ℝ) (hw : Normalized w) :
    ∃! y : Y, val y = w := by
  have he : ∃ y : Y, val y = w := by
    rcases hw with h|⟨h,p,hp⟩
    · obtain ⟨e,he⟩ := arch_embed w h
      obtain ⟨g,hg⟩ := globalize c0 w (fun _ _ _ i => ⟨e.comp i,fun x => he (i x)⟩)
      exact ⟨arch g, (funext hg).symm⟩
    obtain ⟨g,hg⟩ := globalize (cp p) w (fun _ _ _ i => pad_restrict w h p hp i)
    exact ⟨pad p g,(funext hg).symm⟩
  obtain ⟨y,hy⟩ := he
  exact ⟨y,hy,fun _ h => Subtype.ext (h.trans hy.symm)⟩
end AV
