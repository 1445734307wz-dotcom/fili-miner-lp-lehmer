import LpLehmer.Measure.Space
import Mathlib.Analysis.Normed.Field.WithAbs
open NumberField AbsoluteValue
open scoped NumberField Classical
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]

section
variable {F : Type} [Field F] {L : Type} [NormedField L] [CompleteSpace L]
lemma completeEquiv (v : AbsoluteValue F ℝ) (i : F →+* L) (hd : DenseRange i)
    (h : ∀ x, ‖i x‖ = v x) :
    ∃ e : v.Completion ≃+* L, Isometry e ∧ ∀ x : WithAbs v, e x = i x.ofAbs := by
  let j := i.comp (WithAbs.equiv v).toRingHom
  have hj : Isometry j := AddMonoidHomClass.isometry_of_norm _ fun a => h a.ofAbs
  let φ := (UniformSpace.Completion.extensionHom j hj.continuous).comp
    (AbsoluteValue.Completion.equiv v).toRingHom
  have hm : Isometry φ :=
    hj.completion_extension.comp (AbsoluteValue.Completion.isometry_toCompletion v)
  have he (x : WithAbs v) : φ x = i x.ofAbs := by
    change UniformSpace.Completion.extensionHom j hj.continuous
      (AbsoluteValue.Completion.toCompletion (x : v.Completion)) = _
    rw [AbsoluteValue.Completion.toCompletion_coe, UniformSpace.Completion.extensionHom_coe]
    rfl
  have hs : Function.Surjective φ := by
    intro y
    apply closure_minimal _ hm.isClosedEmbedding.isClosed_range (hd y)
    rintro _ ⟨x,rfl⟩
    exact ⟨↑(WithAbs.toAbs v x),he _⟩
  exact ⟨RingEquiv.ofBijective φ ⟨hm.injective,hs⟩,hm,he⟩
end
lemma degree_eq {B : Type} [NontriviallyNormedField B] [CharZero B] [CompleteSpace B]
    (hd : DenseRange ((↑) : ℚ → B)) {v : AbsoluteValue K ℝ} {n : ℕ}
    (h : HasLocalDegree B (fun x => v x) n) :
    v.degree ℚ = n := by
  obtain ⟨L,hL,hB,i,hc,hi,he,hf⟩ := h
  change ∀ x, ‖i x‖ = v x at he
  let u := v.under ℚ
  have h0 (x : ℚ) : ‖(Rat.castHom B) x‖ = u x := by
    rw [show u x = v (algebraMap ℚ K x) from rfl,← he]
    have hr : i.comp (algebraMap ℚ K) = (algebraMap B L).comp (Rat.castHom B) :=
      RingHom.ext_rat _ _
    rw [show i (algebraMap ℚ K x) = algebraMap B L ((Rat.castHom B) x) from
      DFunLike.congr_fun hr x,norm_algebraMap']
  obtain ⟨e,he',he0⟩ := completeEquiv u (Rat.castHom B) hd h0
  obtain ⟨j,hj,hj0⟩ := completeEquiv v i hi he
  let := AbsoluteValue.Completion.algebraOfLiesOver u v
  rw [← hf]
  apply Algebra.finrank_eq_of_equiv_equiv e j
  ext a
  change algebraMap B L (e a) = j (AbsoluteValue.Completion.map u v a)
  induction a using AbsoluteValue.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((continuous_algebraMap B L).comp he'.continuous)
      (hj.continuous.comp (AbsoluteValue.Completion.continuous_map u v))
  | ih a =>
    rw [he0,AbsoluteValue.Completion.map_coe,hj0]
    exact DFunLike.congr_fun (RingHom.ext_rat ((algebraMap B L).comp (Rat.castHom B))
      (i.comp (algebraMap ℚ K))) a.ofAbs

def finiteAbs (v : FinitePlace K) : AbsoluteValue K ℝ :=
  place (realizes v (over_base v)).choose
lemma finiteAbs_apply (v : FinitePlace K) (x : K) : finiteAbs v x = av v x :=
  (realizes v (over_base v)).choose_spec x

theorem finite_completion_degree (v : FinitePlace K) :
    (finiteAbs v).degree ℚ =
      v.maximalIdeal.asIdeal.ramificationIdx ℤ * v.maximalIdeal.asIdeal.inertiaDeg ℤ := by
  apply degree_eq (Padic.denseRange_ratCast (base v).val)
  simp only [finiteAbs_apply]
  exact finite_degree v (over_base v)

theorem arch_completion_degree (v : InfinitePlace K) : v.val.degree ℚ = v.mult :=
  degree_eq (Rat.denseRange_cast (𝕜 := ℝ)) (infinity_degree v)

#print axioms finite_completion_degree
#print axioms arch_completion_degree
end AV
