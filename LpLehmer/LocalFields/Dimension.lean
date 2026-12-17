import LpLehmer.LocalFields.Count
import Mathlib.Topology.Algebra.Field
import Mathlib.Analysis.Normed.Module.FiniteDimension
open NumberField IntermediateField Polynomial
open scoped Classical
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

section
variable {B E : Type} [NontriviallyNormedField B] [CharZero B] [NormedField E]
  [CharZero E] [NormedAlgebra B E]
omit [NumberField K] [CharZero B] [CharZero E] in
lemma eval_pair (hd : DenseRange ((↑) : ℚ → B)) {σ τ : K →+* E}
    (he : ∀ x, ‖σ x‖ = ‖τ x‖) (x : K) (P : B[X]) :
    ‖aeval (σ x) P‖ = ‖aeval (τ x) P‖ := by
  let S := (σ.prod τ).range
  let T := S.topologicalClosure
  have hxy : (σ x,τ x) ∈ T := S.le_topologicalClosure ⟨x,rfl⟩
  have hc (b : B) : (algebraMap B E b,algebraMap B E b) ∈ T := by
    refine hd.induction_on b ?_ ?_
    · exact S.isClosed_topologicalClosure.preimage
        (show Continuous (fun b : B => (algebraMap B E b,algebraMap B E b)) by fun_prop)
    · intro a
      apply S.le_topologicalClosure
      exact ⟨(a : K),by simp⟩
  have hp : (aeval (σ x) P,aeval (τ x) P) ∈ T := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      rw [map_add,map_add]
      exact T.add_mem hP hQ
    | monomial n a =>
      rw [aeval_monomial,aeval_monomial]
      exact T.mul_mem (hc a) (T.pow_mem hxy n)
  have ht : (T : Set (E × E)) ⊆ {z | ‖z.1‖ = ‖z.2‖} := by
    apply closure_minimal _ (isClosed_eq continuous_fst.norm continuous_snd.norm)
    rintro _ ⟨a,rfl⟩
    exact he a
  exact ht hp

variable [IsAlgClosed E] [Algebra.IsAlgebraic B E]
lemma dimension_count (hd : DenseRange ((↑) : ℚ → B))
    (hi : ∀ g : E ≃ₐ[B] E, ∀ x, ‖g x‖ = ‖x‖)
    {x : K} (hx : ℚ⟮x⟯ = ⊤) (σ : K →+* E)
    (s : Finset (K →+* E)) (hs : ∀ τ, τ ∈ s ↔ ∀ a, ‖τ a‖ = ‖σ a‖) :
    Module.finrank B B⟮σ x⟯ = s.card := by
  have ht : IsIntegral B (σ x) := Algebra.IsIntegral.isIntegral _
  let P := minpoly B (σ x)
  have hmon : P.Monic := minpoly.monic ht
  have hsep : P.Separable := (minpoly.irreducible ht).separable
  have hcard : (P.aroots E).toFinset.card = P.natDegree := by
    rw [aroots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hmon.natDegree_map]
  rw [adjoin.finrank ht,← hcard]
  symm
  refine Finset.card_bij (fun τ _ => τ x) ?_ ?_ ?_
  · intro τ hτ
    rw [Multiset.mem_toFinset,Polynomial.mem_aroots]
    refine ⟨hmon.ne_zero,norm_eq_zero.mp ?_⟩
    rw [eval_pair hd ((hs τ).mp hτ) x P,show aeval (σ x) P = 0 from minpoly.aeval _ _,norm_zero]
  · intro τ _ ρ _ h
    have e : τ.toRatAlgHom = ρ.toRatAlgHom := AlgHom.ext_of_fieldAdjoin_eq_top hx (by
      intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact h)
    exact congrArg AlgHom.toRingHom e
  · intro b hb
    rw [Multiset.mem_toFinset,Polynomial.mem_aroots] at hb
    have : Normal B E := ⟨fun _ => IsAlgClosed.splits _⟩
    obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root' ht.isAlgebraic hb.2
    exact ⟨g.toRingEquiv.toRingHom.comp σ,(hs _).mpr fun a => hi g (σ a),hg⟩

omit [CharZero B] [IsAlgClosed E] [Algebra.IsAlgebraic B E] in
lemma in_adjoin {x : K} (hx : ℚ⟮x⟯ = ⊤) (σ : K →+* E) (a : K) :
    σ a ∈ B⟮σ x⟯ := by
  have ha : a ∈ ℚ⟮x⟯ := by rw [hx]; trivial
  induction ha using IntermediateField.adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact mem_adjoin_simple_self _ _
  | algebraMap b => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | inv _ _ h => rw [map_inv₀]; exact inv_mem h
  | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k

lemma local_dense (hd : DenseRange ((↑) : ℚ → B))
    {x : K} (hx : ℚ⟮x⟯ = ⊤) (σ : K →+* E) :
    DenseRange (σ.codRestrict B⟮σ x⟯ (in_adjoin hx σ)) := by
  let S := σ.fieldRange
  let T := S.topologicalClosure
  have hx' : σ x ∈ T := S.le_topologicalClosure ⟨x,rfl⟩
  have hb (b : B) : algebraMap B E b ∈ T := by
    refine hd.induction_on b ?_ ?_
    · exact S.isClosed_topologicalClosure.preimage
        (show Continuous (algebraMap B E) by fun_prop)
    intro q
    exact S.le_topologicalClosure ⟨(q:K),by simp⟩
  intro a
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,← Set.range_comp]
  change (a:E) ∈ T
  obtain ⟨y,hy⟩ := a
  change y ∈ T
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact hx'
  | algebraMap b => exact hb b
  | add _ _ _ _ h k => exact T.add_mem h k
  | inv _ _ h => exact T.inv_mem h
  | mul _ _ _ _ h k => exact T.mul_mem h k
/-- A completion with its isometric dense field embedding, over the specified base. -/
def HasLocalDegree (B : Type) [NontriviallyNormedField B] (u : K → ℝ) (n : ℕ) : Prop :=
  ∃ (L : Type) (_ : NormedField L) (_ : NormedAlgebra B L) (ι : K →+* L),
    CompleteSpace L ∧ DenseRange ι ∧ (∀ x, ‖ι x‖ = u x) ∧ Module.finrank B L = n

lemma local_count [CompleteSpace B] (hd : DenseRange ((↑) : ℚ → B))
    (hi : ∀ g : E ≃ₐ[B] E, ∀ x, ‖g x‖ = ‖x‖) (σ : K →+* E)
    (s : Finset (K →+* E)) (hs : ∀ τ, τ ∈ s ↔ ∀ a, ‖τ a‖ = ‖σ a‖) :
    HasLocalDegree B (fun x => ‖σ x‖) s.card := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  let L := B⟮σ x⟯
  have : FiniteDimensional B L := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  exact ⟨L,inferInstance,inferInstance,σ.codRestrict L (in_adjoin hx σ),
    FiniteDimensional.completeSpace B L,local_dense hd hx σ,fun _ => rfl,dimension_count hd hi hx σ s hs⟩
end

theorem finite_degree (v : FinitePlace K) (hv : Over v p) :
    HasLocalDegree ℚ_[p] (av v)
      (v.maximalIdeal.asIdeal.ramificationIdx ℤ * v.maximalIdeal.asIdeal.inertiaDeg ℤ) := by
  obtain ⟨σ,hσ⟩ := realizes v hv
  have h : placeP σ = v := by
    apply (ex_place σ).unique (placeP_eqv σ)
    apply AbsoluteValue.isEquiv_iff_exists_rpow_eq.mpr
    refine ⟨m v,mp v,funext fun x => ?_⟩
    rw [place_apply,hσ,av,← Real.rpow_mul (show 0 ≤ v x from v.val.nonneg x),inv_mul_cancel₀ (mp v).ne',Real.rpow_one]
    rfl
  have hcount := local_count (Padic.denseRange_ratCast p)
    (fun g a => (spectralNorm_eq_of_equiv g a).symm) σ (fibre p v)
      (fun τ => by rw [← eq_placeP,h]; simp [fibre])
  rw [fibre_card v hv,show (fun x => ‖σ x‖) = av v from funext hσ] at hcount
  exact hcount

theorem infinity_degree (v : InfinitePlace K) : HasLocalDegree ℝ (fun x => v x) v.mult := by
  obtain ⟨σ,hσ⟩ := v.property
  have h : InfinitePlace.mk σ = v := Subtype.ext hσ
  have hi (g : ℂ ≃ₐ[ℝ] ℂ) (x : ℂ) : ‖g x‖ = ‖x‖ := by
    change ‖g.toAlgHom x‖ = _
    rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h'|h' <;> rw [h']
    · rfl
    exact Complex.norm_conj _
  rw [← InfinitePlace.card_filter_mk_eq,← h]
  refine local_count (Rat.denseRange_cast (𝕜 := ℝ)) hi σ _ ?_
  intro τ
  simp only [Finset.mem_filter, Finset.mem_univ,true_and]
  exact ⟨fun e x => congrArg (fun w : InfinitePlace K => w x) e,
    fun e => Subtype.ext (AbsoluteValue.ext e)⟩
#print axioms finite_degree
#print axioms infinity_degree
end AV
