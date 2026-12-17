import LpLehmer.Measure.Space
import Mathlib.MeasureTheory.Function.L2Space
open NumberField MeasureTheory Set
open scoped Classical ENNReal Topology NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]

def f (α : A) (y : Y) := Real.log (val y α)
def wt (K : Type) [Field K] [NumberField K] (n : ℕ) := (n:ℝ) / Module.finrank ℚ K

omit [NumberField K] in
lemma arch_cyl (i : K →+* A) (g : G) (v : InfinitePlace K) :
    arch g ∈ cyl i (fun x => v x) ↔ InfinitePlace.mk (res c0 i g) = v :=
  ⟨fun h => Subtype.ext (AbsoluteValue.ext h),fun h x =>
    congrArg (fun w : InfinitePlace K => w x) h⟩
lemma pad_cyl (i : K →+* A) (p : Nat.Primes) (g : G) (v : FinitePlace K) :
    pad p g ∈ cyl i (av v) ↔ placeP (res (cp p) i g) = v :=
  av_unique p (res (cp p) i g) v
lemma not_arch (i : K →+* A) (g : G) (v : FinitePlace K) :
    arch g ∉ cyl i (av v) := by
  obtain ⟨σ,hσ⟩ := realizes v (over_base v)
  intro h
  exact mixed (base v) σ (InfinitePlace.mk (res c0 i g)) (fun x => (hσ x).trans (h x).symm)
lemma not_pad (i : K →+* A) (p : Nat.Primes) (g : G) (v : InfinitePlace K) :
    pad p g ∉ cyl i (fun x => v x) := mixed p (res (cp p) i g) v

def piece (i : K →+* A) (x : K) (u : K → ℝ) :=
  (cyl i u).indicator (fun _ => (Real.log (u x))^2)
lemma piece_int (i : K →+* A) (x : K) (u : K → ℝ) {n : ℕ}
    (h : μ (cyl i u) = (n:ℝ≥0∞) / Module.finrank ℚ K) :
    Integrable (piece i x u) μ ∧ (∫ y, piece i x u y ∂μ) = wt K n * (Real.log (u x))^2 := by
  have h0 : (Module.finrank ℚ K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hm := (closed i u).measurableSet
  unfold piece
  constructor
  · rw [integrable_indicator_iff hm]
    exact integrableOn_const (by rw [h];exact (ENNReal.div_lt_top (by simp) h0).ne)
  rw [integral_indicator_const _ hm,measureReal_def,h,ENNReal.toReal_div]
  simp [wt]

lemma decompose (i : K →+* A) (x : K) (S : Finset (FinitePlace K))
    (hs : ∀ v : FinitePlace K, v ∉ S → v x = 1) :
    (fun y => f (i x) y ^ 2) =
    fun y => (∑ v : InfinitePlace K, piece i x (fun a => v a) y) +
             (∑ v ∈ S, piece i x (av v) y) := by
  funext y
  rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
  · let v := InfinitePlace.mk (res c0 i g)
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v),Finset.sum_eq_zero
      (s := S) (f := fun w => piece i x (av w) (arch g)) (fun w _ => indicator_of_notMem (not_arch i g w) _),add_zero]
    · rw [piece,indicator_of_mem ((arch_cyl i g v).mpr rfl)]
      rfl
    · intro w _ hn
      exact indicator_of_notMem (mt (arch_cyl i g w).mp (Ne.symm hn)) _
  · let v := placeP (res (cp p) i g)
    have h : pad p g ∈ cyl i (av v) := (pad_cyl i p g v).mpr rfl
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun w : InfinitePlace K => piece i x (fun a => w a) (pad p g)) (fun w _ =>
      indicator_of_notMem (not_pad i p g w) _), zero_add,Finset.sum_eq_single v]
    · rw [piece,indicator_of_mem h,f,h x]
    · intro w _ hn
      exact indicator_of_notMem (mt (pad_cyl i p g w).mp (Ne.symm hn)) _
    · intro hv
      rw [piece,indicator_of_mem h]
      simp [av,hs v hv]

def sum2 (x : K) : ℝ :=
    (∑ v : InfinitePlace K, wt K v.mult * (Real.log (v x))^2) +
    ∑ᶠ v : FinitePlace K, wt K (LehmerL2.localDegree v) * (Real.log (av v x))^2

theorem integral_formula (i : K →+* A) {x : K} (hx : x ≠ 0) :
    Integrable (fun y => f (i x) y ^ 2) μ ∧
    (∫ y, f (i x) y ^ 2 ∂μ) = sum2 x := by
  let S := (FinitePlace.hasFiniteMulSupport hx).toFinset
  have hs : ∀ v : FinitePlace K, v ∉ S → v x = 1 := by
    intro v hv
    by_contra hn
    exact hv ((FinitePlace.hasFiniteMulSupport hx).mem_toFinset.mpr hn)
  have ht : Function.support (fun v : FinitePlace K =>
      wt K (LehmerL2.localDegree v) * (Real.log (av v x))^2) ⊆ (S : Set (FinitePlace K)) := by
    intro v hv
    by_contra hn
    exact hv (by simp [av,hs v hn])
  have ha (v : InfinitePlace K) := piece_int i x _ (mass_inf i v)
  have hb (v : FinitePlace K) := piece_int i x _ (mass_fin i v)
  have h1 := integrable_finsetSum (f := fun v : InfinitePlace K => piece i x (fun a => v a))
    Finset.univ (fun v _ => (ha v).1)
  have h2 := integrable_finsetSum (f := fun v : FinitePlace K => piece i x (av v))
    S (fun v _ => (hb v).1)
  rw [decompose i x S hs]
  refine ⟨h1.add h2,?_⟩
  rw [integral_add h1 h2,integral_finsetSum _ (fun v _ => (ha v).1),
    integral_finsetSum _ (fun v _ => (hb v).1),sum2,finsum_eq_sum_of_support_subset _ ht]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun v _ => (ha v).2))
    (Finset.sum_congr rfl (fun v _ => (hb v).2))

lemma memL2 (i : K →+* A) {x : K} (hx : x ≠ 0) : MemLp (f (i x)) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (f := f (i x)) (Real.measurable_log.comp
    (val_cont (i x)).measurable).aestronglyMeasurable]
  simpa only [Real.norm_eq_abs,sq_abs] using (integral_formula i hx).1

theorem norm_formula (i : K →+* A) {x : K} (hx : x ≠ 0) :
    (eLpNorm (f (i x)) 2 μ).toReal = Real.sqrt (sum2 x) := by
  rw [(memL2 i hx).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,
    (integral_formula i hx).2,← one_div,← Real.sqrt_eq_rpow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
theorem height (i : K →+* A) {x : K} (hx : x ≠ 0) :
    (Module.finrank ℚ K:ℝ) * (eLpNorm (f (i x)) 2 μ).toReal = LehmerL2.measure x := by
  rw [norm_formula i hx,LehmerL2.comparison_places]
  simp only [sum2,wt,logs _ hx,LehmerL2.byPlaces,LehmerL2.deg]
#print axioms integral_formula
#print axioms norm_formula
#print axioms height
end AV
