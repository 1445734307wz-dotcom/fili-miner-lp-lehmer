import LpLehmer.Euclidean.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.NumberField.Ostrowski
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
open NumberField
open scoped NumberField
noncomputable section
namespace AV
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
def m (v : FinitePlace K) : ℝ :=
  (v.maximalIdeal.asIdeal.ramificationIdx ℤ : ℝ) * v.maximalIdeal.asIdeal.inertiaDeg ℤ
def av (v : FinitePlace K) (x : K) : ℝ := (v x) ^ (m v)⁻¹
theorem logs (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    Real.log (av v x) = Real.log (v x) / (LehmerL2.localDegree v : ℝ) := by
  rw [av, Real.log_rpow (FinitePlace.pos_iff.mpr hx),m,LehmerL2.localDegree,Nat.cast_mul,div_eq_mul_inv,mul_comm]
theorem on_prime (v : FinitePlace K) (p : ℕ) (hp : Nat.Prime p)
    [v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] : av v (p:K) = (p:ℝ)⁻¹ := by
  have hi := v.maximalIdeal.isPrime
  have h0 : (p:𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p:K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : 0 < (v.maximalIdeal.asIdeal.ramificationIdx ℤ : ℝ) := by
    exact_mod_cast Ideal.ramificationIdx_pos ℤ v.maximalIdeal.asIdeal
  have hm : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p:ℤ)}) =
      Ideal.span {(p:𝓞 K)} := by rw [Ideal.map_span]; simp
  have hmul := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
    (Ideal.span {(p:ℤ)}) v.maximalIdeal.asIdeal (by rw [hm]; simpa using h0)
  rw [hm] at hmul
  have h := LehmerL2.normalized_finite_log v h0 p hp
  rw [← hmul] at h
  have hc : ((p:𝓞 K) : K) = (p:K) := by rw [RingOfIntegers.coe_eq_algebraMap,map_natCast]
  rw [hc] at h
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos (FinitePlace.pos_iff.mpr h1) _)
    (inv_pos.mpr h2)
  change Real.log (av v (p:K)) = Real.log ((p:ℝ)⁻¹)
  rw [logs v h1, h, Real.log_inv]
  field_simp

theorem all_fraction (v : FinitePlace K) (p : ℕ) (hp : Nat.Prime p)
    [v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (x : K) (hx : x ≠ 0) :
    ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ x = (a : K) / (b : K) ∧
      Real.log (av v x) =
      -((multiplicity v.maximalIdeal.asIdeal (Ideal.span {a}) : ℝ) -
         (multiplicity v.maximalIdeal.asIdeal (Ideal.span {b}) : ℝ)) * Real.log p /
        (v.maximalIdeal.asIdeal.ramificationIdx ℤ : ℝ) := by
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective (𝓞 K) x
  change (a:K)/(b:K) = x at h
  have ha : (a:K) ≠ 0 := by intro e; apply hx; rw [← h,e,zero_div]
  have hb : (b:K) ≠ 0 := by intro e; apply hx; rw [← h,e,div_zero]
  have ha' := RingOfIntegers.coe_ne_zero_iff.mp ha
  have hb' := RingOfIntegers.coe_ne_zero_iff.mp hb
  refine ⟨a,b,ha',hb',h.symm,?_⟩
  rw [logs v hx,← h,show v ((a:K)/(b:K)) = v a / v b from map_div₀ v.val _ _,
      Real.log_div (FinitePlace.pos_iff.mpr ha).ne' (FinitePlace.pos_iff.mpr hb).ne',
      sub_div,LehmerL2.normalized_finite_log v ha' p hp,LehmerL2.normalized_finite_log v hb' p hp]
  ring
theorem support (x : K) (hx : x ≠ 0) (d : ℝ) :
    (Function.support fun v : FinitePlace K => m v / d * |Real.log (av v x)|^2).Finite := by
  apply (FinitePlace.hasFiniteMulSupport hx).subset
  intro v hv
  change v x ≠ 1
  intro he
  exact hv (by simp [av,he])
#print axioms on_prime
#print axioms all_fraction
#print axioms support

abbrev PE (p : ℕ) [Fact p.Prime] (K : Type) [Field K] := K →+* PadicAlgCl p
def Over (v : FinitePlace K) (p : ℕ) := v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)})

lemma prime_norm (σ : PE p K) : ‖σ (p:K)‖ = (p:ℝ)⁻¹ := by
  rw [map_natCast,← PadicAlgCl.valuation_coe,PadicAlgCl.valuation_p]
  simp

lemma prime_lt (p : ℕ) [Fact p.Prime] : (p:ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)

lemma nontriv (σ : PE p K) : (place σ).IsNontrivial :=
  ⟨p,by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero,
    (show place σ (p:K) < 1 by rw [place_apply,prime_norm];exact prime_lt p).ne⟩
lemma ex_place (σ : PE p K) : ∃! v : FinitePlace K, (place σ).IsEquiv v.val :=
  exists_finitePlace_equiv (fun x y => by
    rw [place_apply,place_apply,place_apply,map_add]
    exact PadicAlgCl.isNonarchimedean p _ _) (nontriv σ)
def placeP (σ : PE p K) : FinitePlace K := (ex_place σ).exists.choose
lemma placeP_eqv (σ : PE p K) : (place σ).IsEquiv (placeP σ).val :=
  (ex_place σ).exists.choose_spec

lemma «over» (σ : PE p K) : Over (placeP σ) p := by
  have hp : Nat.Prime p := Fact.out
  rw [Over,Ideal.liesOver_span_iff (placeP σ).maximalIdeal.isPrime.ne_top
    (Nat.prime_iff_prime_int.mp hp),← FinitePlace.norm_lt_one_iff_mem K,
    FinitePlace.norm_embedding_eq]
  simp only [algebraMap_int_eq,Int.cast_natCast,map_natCast]
  exact (placeP_eqv σ).lt_one_iff.mp (by rw [place_apply,prime_norm];exact prime_lt p)

lemma mp (v : FinitePlace K) : 0 < m v := by
  have h := LehmerL2.local_pos v
  unfold m
  unfold LehmerL2.localDegree at h
  exact_mod_cast h
lemma restrict_p (σ : PE p K) (x : K) : ‖σ x‖ = av (placeP σ) x := by
  obtain ⟨b,hb,he⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp (placeP_eqv σ).symm
  have hσ (y : K) : (placeP σ y)^b = ‖σ y‖ := congrFun he y
  have hi : (placeP σ).maximalIdeal.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := «over» σ
  have hp : Nat.Prime p := Fact.out
  have hlt : placeP σ (p:K) < 1 := (placeP_eqv σ).lt_one_iff.mp
    (by rw [place_apply,prime_norm];exact prime_lt p)
  have hn : (p:K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : b = (m (placeP σ))⁻¹ :=
    (Real.rpow_right_inj (FinitePlace.pos_iff.mpr hn) hlt.ne).mp
      ((hσ p).trans ((prime_norm σ).trans (on_prime (placeP σ) p hp).symm))
  rw [av,← heq,hσ]
lemma eq_placeP (σ τ : PE p K) :
    placeP σ = placeP τ ↔ ∀ x, ‖σ x‖ = ‖τ x‖ := by
  refine ⟨fun he x => by rw [restrict_p,he,restrict_p],fun h => ?_⟩
  have e : place σ = place τ := AbsoluteValue.ext h
  exact (ex_place σ).unique (placeP_eqv σ) (e.symm ▸ placeP_eqv τ)
end AV
