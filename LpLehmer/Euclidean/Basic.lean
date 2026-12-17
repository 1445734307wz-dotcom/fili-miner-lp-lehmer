import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Definitions and elementary estimates for the Euclidean Lehmer theorem

Target: Fili & Miner, arXiv:0911.1975, Conjecture 1 at p = 2, and the stronger
strict numerical version in paper/L2_Lehmer.tex.
The unconditional conclusions are in Result.lean, Sharp.lean and Statement.lean.
-/

noncomputable section
open scoped NumberField
open NumberField
namespace LehmerL2
variable {K : Type*} [Field K] [NumberField K]

/-- Mathlib uses the norm of the residue field in its finite absolute values. -/
def localDegree (v : FinitePlace K) : ℕ :=
  v.maximalIdeal.asIdeal.ramificationIdx ℤ * v.maximalIdeal.asIdeal.inertiaDeg ℤ

def fterm (x : K) (v : FinitePlace K) : ℝ :=
  (Real.log (v x))^2 / (localDegree v : ℝ)

def arch (x : K) : ℝ := ∑ σ : K →+* ℂ, (Real.log ‖σ x‖)^2
def energy (x : K) : ℝ := arch x + ∑ᶠ v : FinitePlace K, fterm x v
def deg (K : Type*) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K
def measure (x : K) : ℝ := deg K * Real.sqrt (energy x / deg K)

def Generated (x : K) : Prop := IntermediateField.adjoin ℚ ({x} : Set K) = ⊤
def Nontorsion (x : K) : Prop := x ≠ 0 ∧ ¬ IsOfFinOrder x
def AtUnits (x : K) : Prop := ∀ v : FinitePlace K, v x = 1

theorem deg_pos (K : Type*) [Field K] [NumberField K] : 0 < deg K := by
  unfold deg
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)

theorem local_pos (v : FinitePlace K) : 0 < localDegree v := by
  have := v.maximalIdeal.isPrime
  exact Nat.mul_pos (Ideal.ramificationIdx_pos ℤ _) (Ideal.inertiaDeg_pos _ ℤ)

theorem local_le (v : FinitePlace K) : (localDegree v : ℝ) ≤ deg K := by
  classical
  let P := v.maximalIdeal.asIdeal
  have : P.IsPrime := v.maximalIdeal.isPrime
  let p := Ideal.under ℤ P
  have : p.IsPrime := inferInstanceAs (Ideal.under ℤ P).IsPrime
  let _ : Fintype (p.primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) p).fintype
  let q : p.primesOver (𝓞 K) := ⟨P, inferInstance, Ideal.over_under P⟩
  have h : localDegree v ≤ Module.finrank ℚ K := by
    rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)]
    exact Finset.single_le_sum (f := fun Q : p.primesOver (𝓞 K) =>
      Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  unfold deg
  exact_mod_cast h

lemma log_abv {x : K} (hx : x ≠ 0) (v : FinitePlace K) (hv : v x ≠ 1) :
    Real.log 2 ≤ |Real.log (v x)| := by
  have big (a : K) (h : 1 < v a) : Real.log 2 ≤ Real.log (v a) := by
    apply Real.log_le_log (by norm_num)
    rw [← FinitePlace.norm_embedding_eq] at h ⊢
    exact FinitePlace.two_le_norm_of_one_lt_norm K _ h
  rcases lt_or_gt_of_ne hv with h | h
  · have e : v x⁻¹ = (v x)⁻¹ := map_inv₀ v.val x
    have h' := big x⁻¹ (by rw [e]; exact one_lt_inv₀ (FinitePlace.pos_iff.mpr hx) |>.mpr h)
    rw [e, Real.log_inv] at h'
    exact h'.trans (neg_le_abs _)
  · exact (big x h).trans (le_abs_self _)

lemma energy_nonneg (x : K) : 0 ≤ energy x := by
  unfold energy arch fterm
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (finsum_nonneg fun _ => by positivity)

lemma measure_sq (x : K) : measure x ^ 2 = deg K * energy x := by
  have hd := deg_pos K
  rw [measure, mul_pow, Real.sq_sqrt (div_nonneg (energy_nonneg x) hd.le)]
  field_simp

lemma finite_contribution {x : K} (hx : x ≠ 0) (v : FinitePlace K) (hv : v x ≠ 1) :
    fterm x v ≤ energy x := by
  classical
  have hf : (Function.mulSupport fun w : FinitePlace K => w x).Finite :=
    FinitePlace.hasFiniteMulSupport hx
  let S := hf.toFinset
  have hs : Function.support (fterm x) ⊆ (S : Set (FinitePlace K)) := by
    intro w hw
    apply hf.mem_toFinset.mpr
    change w x ≠ 1
    intro h
    exact hw (by simp [fterm, h])
  rw [energy, finsum_eq_sum_of_support_subset _ hs]
  exact le_add_of_nonneg_of_le (by unfold arch; positivity)
    (Finset.single_le_sum (f := fterm x) (fun w _ => by unfold fterm; positivity)
      (hf.mem_toFinset.mpr (show v x ≠ 1 from hv)))

theorem finite_case {x : K} (hx : x ≠ 0) (hu : ¬ AtUnits x) :
    (Real.log 2)^2 ≤ measure x ^ 2 := by
  unfold AtUnits at hu
  push Not at hu
  obtain ⟨v,hv⟩ := hu
  have hl : (0 : ℝ) < localDegree v := by exact_mod_cast local_pos v
  have hf := finite_contribution hx v hv
  have he := energy_nonneg x
  have ha := log_abv hx v hv
  have h₂ : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hb := pow_le_pow_left₀ h₂.le ha 2
  rw [sq_abs] at hb
  unfold fterm at hf
  rw [measure_sq, mul_comm]
  exact hb.trans (((div_le_iff₀ hl).mp hf).trans (mul_le_mul_of_nonneg_left (local_le v) he))

lemma arch_sum_zero {x : K} (hx : x ≠ 0) (hu : AtUnits x) :
    ∑ σ : K →+* ℂ, Real.log ‖σ x‖ = 0 := by
  classical
  have h := prod_abs_eq_one hx
  rw [finprod_eq_one_of_forall_eq_one hu, mul_one] at h
  have hl := congrArg Real.log h
  rw [Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_one] at hl
  simp only [Real.log_pow] at hl
  rw [← Finset.univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) hl
  calc
    _ = ∑ _σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w),
          Real.log (w x) := by
      apply Finset.sum_congr rfl
      intro σ hs
      rw [← (Finset.mem_filter.mp hs).2]
      rfl
    _ = _ := by rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

lemma unit_sq {x : K} (hu : AtUnits x) : measure x ^ 2 = deg K * arch x := by
  rw [measure_sq, energy, finsum_eq_zero_of_forall_eq_zero
    (show ∀ v, fterm x v = 0 from fun v => by simp [fterm, hu v]), add_zero]


lemma units_integral {x : K} (hu : AtUnits x) : IsIntegral ℤ x := by
  have hi : x ∈ (algebraMap (𝓞 K) K).range := by
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K
    intro v
    have hb := hu (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def] at hb
    exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp
      (by exact_mod_cast hb.le)
  obtain ⟨y,rfl⟩ := hi
  exact y.property

lemma measure_nonneg (x : K) : 0 ≤ measure x :=
  mul_nonneg (deg_pos K).le (Real.sqrt_nonneg _)

lemma log_cosh_strict {z : ℝ} (hz : z ≠ 0) : Real.log (Real.cosh z) < z^2/2 := by
  apply (Real.log_lt_iff_lt_exp (Real.cosh_pos z)).mpr
  have ha : 1 < Real.exp (z^2/4) := Real.one_lt_exp_iff.mpr (by positivity)
  have hsq := pow_le_pow_left₀ (Real.cosh_pos (z/2)).le (Real.cosh_le_exp_half_sq (z/2)) 2
  rw [sq (Real.exp _), ← Real.exp_add, show (z/2)^2/2+(z/2)^2/2 = z^2/4 by ring] at hsq
  have hE : Real.exp (z^2/2) = (Real.exp (z^2/4))^2 := by
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  have hC : Real.cosh z = 2 * Real.cosh (z/2)^2 - 1 := by
    have h := Real.cosh_two_mul (z/2)
    rw [show 2*(z/2) = z by ring] at h
    linarith [Real.cosh_sq_sub_sinh_sq (z/2)]
  rw [hE,hC]
  nlinarith [sq_pos_of_pos (sub_pos.mpr ha)]


/-- The same quantity written directly as a sum over places with local weights. -/
def byPlaces (x : K) : ℝ :=
  deg K * Real.sqrt (
    (∑ v : InfinitePlace K, (v.mult : ℝ) / deg K * (Real.log (v x))^2) +
    ∑ᶠ v : FinitePlace K, (localDegree v : ℝ) / deg K *
      (Real.log (v x) / (localDegree v : ℝ))^2)

theorem comparison_places (x : K) : measure x = byPlaces x := by
  classical
  have he : arch x = ∑ v : InfinitePlace K, (v.mult : ℝ) * (Real.log (v x))^2 := by
    rw [arch, ← Finset.univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc
      _ = ∑ _σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = v),
            (Real.log (v x))^2 := by
        refine Finset.sum_congr rfl fun σ hs => ?_
        rw [← (Finset.mem_filter.mp hs).2]
        rfl
      _ = _ := by rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  unfold measure energy byPlaces
  rw [he, add_div, Finset.sum_div, div_eq_mul_inv (∑ᶠ v, fterm x v), finsum_mul]
  congr 2
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · apply congrArg (fun f : FinitePlace K → ℝ => ∑ᶠ v, f v)
    funext v
    have hv : 0 < (localDegree v : ℝ) := by exact_mod_cast local_pos v
    have hd := deg_pos K
    unfold fterm
    field_simp

/-- log at the normalized finite place on nonzero integers, with multiplicity. -/
theorem normalized_finite_log (v : FinitePlace K) {y : 𝓞 K} (hy : y ≠ 0) (p : ℕ)
    (hp : Nat.Prime p) [v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Real.log (v (y : K)) / (localDegree v : ℝ) =
    -(multiplicity v.maximalIdeal.asIdeal (Ideal.span {y}) : ℝ) * Real.log p /
      (v.maximalIdeal.asIdeal.ramificationIdx ℤ : ℝ) := by
  have hi := v.maximalIdeal.isPrime
  have hq : Ideal.absNorm v.maximalIdeal.asIdeal = p ^ v.maximalIdeal.asIdeal.inertiaDeg ℤ := by
    simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) v.maximalIdeal.asIdeal).symm
  have hpp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h := congrArg Real.log (v.apply_mul_absNorm_pow_eq_one hy)
  have h1 : 0 < v (y : K) := FinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hy)
  rw [hq, Nat.cast_pow, Real.log_mul h1.ne' (by positivity), Real.log_pow,
      Real.log_pow, Real.log_one] at h
  have hf : 0 < (v.maximalIdeal.asIdeal.inertiaDeg ℤ : ℝ) := by
    exact_mod_cast Ideal.inertiaDeg_pos v.maximalIdeal.asIdeal ℤ
  have he : 0 < (v.maximalIdeal.asIdeal.ramificationIdx ℤ : ℝ) := by
    exact_mod_cast Ideal.ramificationIdx_pos ℤ v.maximalIdeal.asIdeal
  rw [localDegree, Nat.cast_mul]
  field_simp
  linarith


/-- Contribution of a slit of logarithmic overhang a. -/
def inc (a : ℝ) : ℝ := 2 * Real.log (Real.cosh (max a 0 / 2))
def two (t x : ℝ) := inc (t+2*x) + inc (t+4*x)

lemma inc_zero {a : ℝ} (ha : a ≤ 0) : inc a = 0 := by
  simp [inc, max_eq_right ha]

lemma inc_le (a : ℝ) : 4 * inc a ≤ a^2 := by
  rcases le_or_gt a 0 with ha | ha
  · rw [inc_zero ha, mul_zero]
    exact sq_nonneg _
  · unfold inc
    rw [max_eq_left ha.le]
    linarith [log_cosh_strict (z := a/2) (by positivity)]

lemma inc_strict {a : ℝ} (ha : 0 < a) : 4 * inc a < a^2 := by
  unfold inc
  rw [max_eq_left ha.le]
  linarith [log_cosh_strict (z := a/2) (by positivity)]

lemma two_le (t x : ℝ) : 4 * two t x ≤ 2*t^2+12*t*x+20*x^2 := by
  unfold two
  linarith [inc_le (t+2*x), inc_le (t+4*x)]

lemma two_lt {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    4 * two t x < 2*t^2+12*t*x+20*x^2 := by
  unfold two
  linarith [inc_strict (a := t+2*x) (by linarith), inc_le (t+4*x)]

lemma sharp_pair {t : ℝ} (ht : 0 < t) (x : ℝ) :
    4 * ((if 0 ≤ x then two t x else 0) + (if 0 ≤ -x then two t (-x) else 0)) <
      4*t^2 + 38*x^2 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [ite_eq_right (not_le.mpr hx), ite_eq_left (by linarith : 0 ≤ -x)]
    linarith [two_lt ht (show 0 ≤ -x by linarith), sq_nonneg (t+3*x)]
  · subst x
    simp only [neg_zero, le_refl, ite_true]
    linarith [two_lt ht (le_refl (0 : ℝ))]
  · rw [ite_eq_left hx.le, ite_eq_right (by linarith : ¬0 ≤ -x)]
    linarith [two_lt ht hx.le, sq_nonneg (t-3*x)]

section Numerical
variable {ι : Type*} [Fintype ι]

theorem base_from_slits (x : ι → ℝ) (d : ℝ) (hd : 0 < d)
    (hc : (Fintype.card ι : ℝ) = d) (hz : ∑ i, x i = 0)
    (hl : 1/d ≤ ∑ i, two (1/d) (x i)) :
    1/10 ≤ d * ∑ i, x i ^ 2 := by
  let t := 1/d
  have hp : 0 < t := by unfold t; positivity
  have he : t*d = 1 := by unfold t; field_simp
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => two_le t (x i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hc, ← Finset.mul_sum, hz, ← Finset.mul_sum] at hh
  change t ≤ _ at hl
  have hj : d * (2*t^2) = 2*t := by linear_combination 2*t*he
  have hu : 2*t ≤ 20 * ∑ i, x i ^ 2 := by linarith
  have hh' := mul_le_mul_of_nonneg_left hu hd.le
  nlinarith only [he, hh']

theorem sharp_from_slits (x : ι → ℝ) (d : ℝ) (hd : 0 < d)
    (hc : (Fintype.card ι : ℝ) = d)
    (e : ι ≃ ι) (he : ∀ i, x (e i) = -x i)
    (hl : 1/d ≤ ∑ i, if 0 ≤ x i then two (1/d) (x i) else 0) :
    2/19 < d * ∑ i, x i ^ 2 := by
  let t := 1/d
  have hp : 0 < t := by unfold t; positivity
  have htd : t*d = 1 := by unfold t; field_simp
  let F := fun i => if 0 ≤ x i then two t (x i) else 0
  have hm : 0 < Fintype.card ι := by exact_mod_cast (hc.symm ▸ hd : (0 : ℝ) < Fintype.card ι)
  have : Nonempty ι := Fintype.card_pos_iff.mp hm
  have hsum : ∑ i, 4 * (F i + F (e i)) < ∑ i, (4*t^2+38*(x i)^2) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
    intro i _
    dsimp [F]
    rw [he]
    exact sharp_pair hp _
  rw [← Finset.mul_sum, Finset.sum_add_distrib, e.sum_comp F, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, ← Finset.mul_sum] at hsum
  change t ≤ ∑ i, F i at hl
  have hj : d * (4*t^2) = 4*t := by linear_combination 4*t*htd
  have hu : 4*t < 38 * ∑ i, x i ^ 2 := by linarith
  have hh' := mul_lt_mul_of_pos_left hu hd
  nlinarith only [htd, hh']

end Numerical


open scoped Classical
def orbit (x : K) : Finset ℂ :=
  Finset.univ.image (fun σ : K →+* ℂ => σ x)

lemma mem_orbit {x : K} {z : ℂ} :
    z ∈ orbit x ↔ minpoly ℚ z = minpoly ℚ x := by
  constructor
  · intro h
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp h
    exact minpoly.algHom_eq σ.toRatAlgHom σ.toRatAlgHom.injective _
  · intro h
    let L := IntermediateField.adjoin ℚ ({x} : Set K)
    have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    let z' : { y // y ∈ (minpoly ℚ x).aroots ℂ } :=
      ⟨z, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hx, by rw [← h]; exact minpoly.aeval _ _⟩⟩
    let f : L →ₐ[ℚ] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hx).symm z'
    have hfx : f (IntermediateField.AdjoinSimple.gen ℚ x) = z :=
      IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx z'
    let _ : Algebra L ℂ := f.toAlgebra
    let σ : K →ₐ[L] ℂ := IsAlgClosed.lift
    exact Finset.mem_image.mpr ⟨σ.toRingHom, Finset.mem_univ _,
      (σ.commutes (IntermediateField.AdjoinSimple.gen ℚ x : L)).trans hfx⟩

lemma inj_eval {x : K} (hg : Generated x) :
    Function.Injective (fun σ : K →+* ℂ => σ x) := by
  intro σ τ h
  have he : σ.toRatAlgHom = τ.toRatAlgHom :=
    AlgHom.ext_of_fieldAdjoin_eq_top hg (by
      intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact h)
  exact congrArg AlgHom.toRingHom he

lemma orbit_card {x : K} (hg : Generated x) :
    (orbit x).card = Module.finrank ℚ K := by
  rw [orbit, Finset.card_image_of_injective _ (inj_eval hg), Finset.card_univ, Embeddings.card]

lemma orbit_sq (x : K) : orbit (x^2) = (orbit x).image (fun z => z^2) := by
  simp [orbit, Finset.image_image, Function.comp_def]

lemma orbit_nonzero {x : K} (hx : x ≠ 0) {z : ℂ} (hz : z ∈ orbit x) : z ≠ 0 := by
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hz
  exact (map_ne_zero_iff σ σ.injective).mpr hx

lemma orbit_nonempty (x : K) : (orbit x).Nonempty :=
  Finset.univ_nonempty.image _

lemma closed_neg {x : K} {z : ℂ} (hz : z ∈ orbit x) (hn : -z ∈ orbit x) :
    ∀ w ∈ orbit x, -w ∈ orbit x := by
  intro w hw
  apply mem_orbit.mpr
  rw [minpoly.neg, mem_orbit.mp hw, ← mem_orbit.mp hz, ← minpoly.neg]
  exact (mem_orbit.mp hn).trans (mem_orbit.mp hz).symm

lemma fiber_pair {x : K}
    (h : ∀ z ∈ orbit x, -z ∈ orbit x) {z : ℂ} (hz : z ∈ orbit x) :
    (orbit x).filter (fun w => w^2 = z^2) = {z,-z} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨And.right, fun he => ⟨by rcases he with rfl|rfl; exact hz; exact h z hz, he⟩⟩

lemma sum_square_fibers {x : K} (hx : x ≠ 0) (h : ∀ z ∈ orbit x, -z ∈ orbit x)
    (f : ℂ → ℝ) :
    ∑ z ∈ orbit x, f (z^2) = 2 * ∑ y ∈ orbit (x^2), f y := by
  rw [orbit_sq, Finset.mul_sum]
  symm
  apply Finset.sum_image' (fun z : ℂ => f (z^2))
  intro z hz
  rw [fiber_pair h hz, Finset.sum_pair (by
    intro he
    exact orbit_nonzero hx hz (by linear_combination (norm := ring) he / 2))]
  rw [neg_sq, two_mul]

lemma double_card {x : K} (hx : x ≠ 0) (h : ∀ z ∈ orbit x, -z ∈ orbit x) :
    (orbit x).card = 2 * (orbit (x^2)).card := by
  have hh := sum_square_fibers hx h (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  exact_mod_cast hh

omit [NumberField K] in
lemma Nontorsion.sq {x : K} (hn : Nontorsion x) : Nontorsion (x^2) := by
  refine ⟨pow_ne_zero _ hn.1, fun h => hn.2 ?_⟩
  obtain ⟨n,hn',he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2*n, by positivity, by rw [pow_mul, he]⟩


/-- The star consists of precisely the segments to the second and fourth powers. -/
def ray (w : ℂ) : Set ℂ :=
  {z | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = (s : ℂ) * w}

def starSet (S : Finset ℂ) : Set ℂ :=
  {z | ∃ u ∈ S, z ∈ ray (u^2) ∨ z ∈ ray (u^4)}

def InvClosed (S : Finset ℂ) : Prop := ∀ z ∈ S, z⁻¹ ∈ S

def keep (b : Bool) (z : ℂ) : Prop := b = false ∨ 0 ≤ Real.log ‖z‖

lemma same_ray {z : ℂ} (hz : z ≠ 0) (hn : ‖z‖ ≤ 1) (n : ℕ) :
    ray (z^n) ⊆ ray (((starRingEnd ℂ) z)⁻¹ ^ n) := by
  rintro w ⟨s, hs, hs', rfl⟩
  have hn0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hp : ‖z‖ ^ 2 ≤ 1 := by nlinarith
  refine ⟨s * (‖z‖ ^ 2)^n, by positivity,
    (mul_le_of_le_one_left (by positivity) hs').trans (pow_le_one₀ (by positivity) hp), ?_⟩
  have hne : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
  have he : (↑(‖z‖ ^ 2) : ℂ) * ((starRingEnd ℂ) z)⁻¹ = z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_assoc, mul_inv_cancel₀ hne,
      mul_one]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc, ← mul_pow, he]

lemma keep_star {x : K} (hx : x ≠ 0) (b : Bool) (hr : b = true → InvClosed (orbit x)) :
    starSet (orbit x) ⊆ starSet ((orbit x).filter (keep b)) := by
  rintro w ⟨z,hz,hw⟩
  by_cases hk : keep b z
  · exact ⟨z, Finset.mem_filter.mpr ⟨hz,hk⟩,hw⟩
  have hb : b = true := by cases b <;> simp_all [keep]
  have hzn := orbit_nonzero hx hz
  have hc : (starRingEnd ℂ) z ∈ orbit x := by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨ComplexEmbedding.conjugate σ, Finset.mem_univ _, rfl⟩
  have hn : Real.log ‖z‖ < 0 := lt_of_not_ge (fun h => hk (Or.inr h))
  have hn1 : ‖z‖ ≤ 1 :=
    (lt_of_not_ge (fun h => hn.not_ge (Real.log_nonneg h))).le
  refine ⟨_,Finset.mem_filter.mpr ⟨hr hb _ hc,Or.inr ?_⟩,
    hw.imp (fun h => same_ray hzn hn1 2 h) (fun h => same_ray hzn hn1 4 h)⟩
  rw [norm_inv, Complex.norm_conj, Real.log_inv]
  linarith

lemma inv_sq {x : K} (hr : InvClosed (orbit x)) : InvClosed (orbit (x^2)) := by
  rw [orbit_sq]
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨w⁻¹, hr _ hw, inv_pow _ _⟩


lemma inc_double (a : ℝ) : inc (2*a) ≤ 4 * inc a := by
  rcases le_or_gt a 0 with h | h
  · rw [inc_zero h, inc_zero (by linarith : 2*a ≤ 0)]
    norm_num
  simp only [inc, max_eq_left h.le, max_eq_left (show 0 ≤ 2*a by positivity)]
  have hl : Real.cosh (2*a/2) ≤ Real.cosh (a/2)^4 := by
    rw [show 2*a/2 = 2*(a/2) by ring, Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq (a/2), sq_nonneg (Real.cosh (a/2)^2-1)]
  have he := Real.log_le_log (Real.cosh_pos _) hl
  rw [Real.log_pow] at he
  linarith

lemma two_double (z : ℂ) (t : ℝ) :
    two (2*t) (Real.log ‖z^2‖) ≤ 4 * two t (Real.log ‖z‖) := by
  simp only [two, norm_pow, Real.log_pow, Nat.cast_ofNat]
  rw [show 2*t+2*(2*Real.log ‖z‖) = 2*(t+2*Real.log ‖z‖) by ring,
      show 2*t+4*(2*Real.log ‖z‖) = 2*(t+4*Real.log ‖z‖) by ring]
  linarith [inc_double (t + 2*Real.log ‖z‖), inc_double (t + 4*Real.log ‖z‖)]

def cost (b : Bool) (t : ℝ) (z : ℂ) :=
  if keep b z then two t (Real.log ‖z‖) else 0

lemma cost_double (b : Bool) (t : ℝ) (z : ℂ) :
    cost b (2*t) (z^2) ≤ 4 * cost b t z := by
  have hk : keep b (z^2) ↔ keep b z := by
    simp only [keep, norm_pow, Real.log_pow, Nat.cast_ofNat]
    exact or_congr_right (by constructor <;> intro <;> linarith)
  by_cases h : keep b z
  · rw [cost, cost, ite_eq_left (hk.mpr h), ite_eq_left h]
    exact two_double z t
  · rw [cost, cost, ite_eq_right (mt hk.mp h), ite_eq_right h]
    simp

section GeneratedField
variable {L : Type} [Field L] [NumberField L] {x : L}

lemma inv_permutation (hg : Generated x) (hr : InvClosed (orbit x)) :
    ∃ e : (L →+* ℂ) ≃ (L →+* ℂ), ∀ σ, Real.log ‖e σ x‖ = - Real.log ‖σ x‖ := by
  have hh (σ : L →+* ℂ) : ∃ τ : L →+* ℂ, τ x = (σ x)⁻¹ := by
    have hx : σ x ∈ orbit x := Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩
    obtain ⟨τ,_,he⟩ := Finset.mem_image.mp (hr _ hx)
    exact ⟨τ,he⟩
  choose f hf using hh
  have hi : Function.Involutive f := by
    intro σ
    apply inj_eval hg
    dsimp
    rw [hf,hf,inv_inv]
  refine ⟨⟨f,f,hi,hi⟩,?_⟩
  intro σ
  change Real.log ‖f σ x‖ = _
  rw [hf,norm_inv,Real.log_inv]

end GeneratedField

/-- Exact field of definition of an algebraic complex number. -/
abbrev Qalpha (x : ℂ) := IntermediateField.adjoin ℚ ({x} : Set ℂ)

def generator (x : ℂ) : Qalpha x := IntermediateField.AdjoinSimple.gen ℚ x

lemma generator_generated (x : ℂ) (hx : IsAlgebraic ℚ x) :
    let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    let _ := NumberField.of_module_finite ℚ (Qalpha x)
    Generated (generator x) := by
  let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let _ := NumberField.of_module_finite ℚ (Qalpha x)
  unfold Generated
  apply (IntermediateField.lift_inj _ _).mp
  rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  rfl

lemma generator_nt {x : ℂ} (hx : x ≠ 0) (hn : ∀ n : ℕ, 0 < n → x^n ≠ 1) :
    Nontorsion (generator x) := by
  refine ⟨fun he => hx (congrArg (fun v : Qalpha x => (v : ℂ)) he), fun he => ?_⟩
  obtain ⟨n,hp,heq⟩ := isOfFinOrder_iff_pow_eq_one.mp he
  exact hn n hp (congrArg (fun v : Qalpha x => (v : ℂ)) heq)

def M₂ (x : ℂ) (hx : IsAlgebraic ℚ x) : ℝ :=
  let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let _ := NumberField.of_module_finite ℚ (Qalpha x)
  measure (generator x)

/-- Fili–Miner Conjecture 1, p = 2, stated over all algebraic complex numbers. -/
def FiliMiner₂ : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (x : ℂ) (hx : IsAlgebraic ℚ x), x ≠ 0 →
    (∀ n : ℕ, 0 < n → x^n ≠ 1) → c ≤ M₂ x hx

/-- Stronger numerical statement of the manuscript, restricted to p = 2. -/
def Manuscript₂ : Prop :=
  ∀ (x : ℂ) (hx : IsAlgebraic ℚ x), x ≠ 0 →
    (∀ n : ℕ, 0 < n → x^n ≠ 1) → Real.sqrt (2/19) < M₂ x hx

theorem sharp_implies_original (h : Manuscript₂) : FiliMiner₂ := by
  exact ⟨Real.sqrt (2/19), by positivity, fun x hx hne hnt => (h x hx hne hnt).le⟩


/-- A separate formula with d = degree of the minimal polynomial and explicit
    weights at both types of place. The finite norm in mathlib is |x|_v^(e*f). -/
def placeFormula (x : ℂ) (hx : IsAlgebraic ℚ x) : ℝ :=
  let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let _ := NumberField.of_module_finite ℚ (Qalpha x)
  let d : ℝ := (minpoly ℚ x).natDegree
  let a : Qalpha x := ⟨x,IntermediateField.mem_adjoin_simple_self ℚ x⟩
  d * Real.sqrt (
    (∑ v : InfinitePlace (Qalpha x), (v.mult : ℝ) / d * |Real.log (v a)|^2) +
    ∑ᶠ v : FinitePlace (Qalpha x), let m : ℝ :=
      (v.maximalIdeal.asIdeal.ramificationIdx ℤ : ℝ) * v.maximalIdeal.asIdeal.inertiaDeg ℤ
      m / d * |Real.log (v a) / m|^2)

theorem exact_statement_check (x : ℂ) (hx : IsAlgebraic ℚ x) :
    M₂ x hx = placeFormula x hx := by
  let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let _ := NumberField.of_module_finite ℚ (Qalpha x)
  unfold M₂ placeFormula
  dsimp only
  rw [comparison_places, byPlaces]
  simp only [deg, Qalpha, IntermediateField.adjoin.finrank hx.isIntegral,
    sq_abs, localDegree, Nat.cast_mul]
  rfl

theorem original_iff_places : FiliMiner₂ ↔
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℂ) (hx : IsAlgebraic ℚ x), x ≠ 0 →
      (∀ n : ℕ, 0 < n → x ^ n ≠ 1) → c ≤ placeFormula x hx := by
  simp only [FiliMiner₂, exact_statement_check]


/-- Unit-only conjecture, with only actual embeddings of the minimal field.
    This reduction needs no analytic, arithmetic-capacity or Smyth input. -/
def UnitGoal : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (x : ℂ) (hx : IsAlgebraic ℚ x),
    let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    let _ := NumberField.of_module_finite ℚ (Qalpha x)
    x ≠ 0 → (∀ n : ℕ, 0 < n → x^n ≠ 1) →
    (∀ v : FinitePlace (Qalpha x), v (generator x) = 1) →
    c ≤ Real.sqrt (((minpoly ℚ x).natDegree : ℝ) *
      ∑ σ : (Qalpha x) →+* ℂ, (Real.log ‖σ (generator x)‖)^2)

theorem original_iff_units : FiliMiner₂ ↔ UnitGoal := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    intro x hx
    let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    let _ := NumberField.of_module_finite ℚ (Qalpha x)
    intro _ _ hne ht hu
    have he := unit_sq (x := generator x) hu
    unfold deg arch at he
    rw [IntermediateField.adjoin.finrank hx.isIntegral] at he
    rw [← he, Real.sqrt_sq (measure_nonneg _)]
    exact h x hx hne ht
  · rintro ⟨c,hc,h⟩
    have hl : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    refine ⟨min c (Real.log 2),lt_min hc hl,?_⟩
    intro x hx hne ht
    let _ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    let _ := NumberField.of_module_finite ℚ (Qalpha x)
    change _ ≤ measure (generator x)
    by_cases hu : AtUnits (generator x)
    · have hb := h x hx hne ht hu
      have he := unit_sq hu
      unfold deg arch at he
      rw [IntermediateField.adjoin.finrank hx.isIntegral] at he
      rw [← he, Real.sqrt_sq (measure_nonneg _)] at hb
      exact (min_le_left _ _).trans hb
    · have hn := (generator_nt hne ht).1
      have hsq := Real.sqrt_le_sqrt (finite_case hn hu)
      rw [Real.sqrt_sq hl.le, Real.sqrt_sq (measure_nonneg _)] at hsq
      exact (min_le_right _ _).trans hsq


-- Human-readable expansion of the goals, hypotheses and normalization.
#print FiliMiner₂
#print Manuscript₂
#print M₂
#print placeFormula
#print measure
#print energy
#print arch
#print fterm
#print deg
#print generator
#print byPlaces
#print localDegree
#print Qalpha
#print starSet
#print ray
#print two
#print inc
#print Generated
#print Nontorsion
#print AtUnits
#print InvClosed
#print orbit
#check original_iff_places

#print UnitGoal
#check original_iff_units
#print axioms deg_pos
#print axioms local_pos
#print axioms local_le
#print axioms log_abv
#print axioms energy_nonneg
#print axioms measure_sq
#print axioms finite_contribution
#print axioms finite_case
#print axioms arch_sum_zero
#print axioms unit_sq
#print axioms units_integral
#print axioms measure_nonneg
#print axioms log_cosh_strict
#print axioms comparison_places
#print axioms normalized_finite_log
#print axioms inc_zero
#print axioms inc_le
#print axioms inc_strict
#print axioms two_le
#print axioms two_lt
#print axioms sharp_pair
#print axioms base_from_slits
#print axioms sharp_from_slits
#print axioms mem_orbit
#print axioms inj_eval
#print axioms orbit_card
#print axioms orbit_sq
#print axioms orbit_nonzero
#print axioms orbit_nonempty
#print axioms closed_neg
#print axioms fiber_pair
#print axioms sum_square_fibers
#print axioms double_card
#print axioms Nontorsion.sq
#print axioms same_ray
#print axioms keep_star
#print axioms inv_sq
#print axioms inc_double
#print axioms two_double
#print axioms cost_double
#print axioms inv_permutation
#print axioms generator_generated
#print axioms generator_nt
#print axioms sharp_implies_original
#print axioms exact_statement_check
#print axioms original_iff_places
#print axioms original_iff_units
end LehmerL2
