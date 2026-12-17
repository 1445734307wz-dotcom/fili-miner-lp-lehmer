import Mathlib.RingTheory.Ideal.Int
import LpLehmer.Measure.Haar
import LpLehmer.LocalFields.Dimension
open NumberField MeasureTheory Set
open scoped Classical ENNReal Topology NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]
scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
def base (v : FinitePlace K) : Nat.Primes :=
  ⟨(Ideal.under ℤ v.maximalIdeal.asIdeal).absNorm,by
    have := v.maximalIdeal.isPrime
    have : NeZero v.maximalIdeal.asIdeal := ⟨v.maximalIdeal.ne_bot⟩
    exact Nat.absNorm_under_prime _⟩
lemma over_base (v : FinitePlace K) : Over v (base v).val :=
  Int.liesOver_span_absNorm v.maximalIdeal.asIdeal
lemma base_eq (v : FinitePlace K) {p : Nat.Primes} (h : Over v p.val) : base v = p := by
  apply Subtype.ext
  have he := (Ideal.LiesOver.over (self := over_base v)).trans
    (Ideal.LiesOver.over (self := h)).symm
  rw [Ideal.span_singleton_eq_span_singleton,Int.associated_iff_natAbs] at he
  simpa using he

def c0 : A →+* ℂ := Classical.arbitrary _
def cp (p : Nat.Primes) : A →+* PadicAlgCl p.val := Classical.arbitrary _

/-- Places are actual normalized absolute values on the fixed algebraic closure. -/
def Y := {y : A → ℝ //
  (∃ g : G, ∀ x, y x = ‖c0 (g x)‖) ∨
  (∃ (p : Nat.Primes) (g : G), ∀ x, y x = ‖cp p (g x)‖)}
instance : TopologicalSpace Y := inferInstanceAs (TopologicalSpace (Subtype _))
instance : MeasurableSpace Y := borel Y
instance : BorelSpace Y := ⟨rfl⟩
instance : T2Space Y := inferInstanceAs (T2Space (Subtype _))
def val (y : Y) : A → ℝ := y.val
def arch (g : G) : Y := ⟨fun x => ‖c0 (g x)‖,Or.inl ⟨g,fun _ => rfl⟩⟩
def pad (p : Nat.Primes) (g : G) : Y :=
  ⟨fun x => ‖cp p (g x)‖,Or.inr ⟨p,g,fun _ => rfl⟩⟩
lemma cov (y : Y) : (∃ g, y = arch g) ∨ ∃ p g, y = pad p g := by
  rcases y.property with ⟨g,hg⟩|⟨p,g,hg⟩
  · exact Or.inl ⟨g,Subtype.ext (funext hg)⟩
  exact Or.inr ⟨p,g,Subtype.ext (funext hg)⟩
lemma arch_cont : Continuous arch := by
  exact Continuous.subtype_mk (continuous_pi fun x =>
    ((lc x).comp (fun y => ‖c0 y‖)).continuous) _
lemma pad_cont (p : Nat.Primes) : Continuous (pad p) := by
  exact Continuous.subtype_mk (continuous_pi fun x =>
    ((lc x).comp (fun y => ‖cp p y‖)).continuous) _
lemma val_cont (x : A) : Continuous fun y : Y => val y x :=
  (continuous_apply x).comp continuous_subtypeVal

def μ : Measure Y := haar.map arch + Measure.sum (fun p : Nat.Primes => haar.map (pad p))
def cyl (i : K →+* A) (u : K → ℝ) := {y : Y | ∀ x, val y (i x) = u x}
omit [NumberField K] in
lemma closed (i : K →+* A) (u : K → ℝ) : IsClosed (cyl i u) := by
  rw [cyl,Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (val_cont _) continuous_const

lemma av_unique (p : Nat.Primes) (σ : PE p.val K) (v : FinitePlace K) :
    (∀ x, ‖σ x‖ = av v x) ↔ placeP σ = v := by
  refine ⟨fun h => (ex_place σ).unique (placeP_eqv σ) ?_,
    fun e x => by rw [restrict_p,e]⟩
  apply AbsoluteValue.isEquiv_iff_exists_rpow_eq.mpr
  refine ⟨m v,mp v,funext fun x => ?_⟩
  rw [place_apply,h,av,← Real.rpow_mul (show 0 ≤ v x from v.val.nonneg x),
    inv_mul_cancel₀ (mp v).ne',Real.rpow_one]
  rfl

lemma mixed (p : Nat.Primes) (σ : PE p.val K) (v : InfinitePlace K) :
    ¬ ∀ x, ‖σ x‖ = v x := by
  intro h
  have e := h (p.val:K)
  rw [prime_norm] at e
  obtain ⟨τ,hτ⟩ := v.property
  have hh : v (p.val:K) = (p.val:ℝ) := by
    change v.val _ = _
    rw [← hτ,place_apply,map_natCast,Complex.norm_natCast]
  exact (prime_lt p.val).not_ge (by rw [e,hh]; exact_mod_cast p.property.one_le)

lemma InfPre (i : K →+* A) (v : InfinitePlace K) :
    arch ⁻¹' cyl i (fun x => v x) =
      {g | res c0 i g ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = v)} := by
  ext g
  simp only [Set.mem_preimage,cyl,Set.mem_ofPred_eq,Finset.mem_filter, Finset.mem_univ,true_and]
  exact ⟨fun h => Subtype.ext (AbsoluteValue.ext h),
    fun h x => congrArg (fun w : InfinitePlace K => w x) h⟩

lemma FinPre (i : K →+* A) (v : FinitePlace K) (p : Nat.Primes) :
    pad p ⁻¹' cyl i (av v) = {g | res (cp p) i g ∈ fibre p.val v} := by
  ext g
  simp only [Set.mem_preimage,cyl,Set.mem_ofPred_eq,fibre,Finset.mem_filter,Finset.mem_univ,true_and]
  exact av_unique p (res (cp p) i g) v

lemma mass_inf (i : K →+* A) (v : InfinitePlace K) :
    μ (cyl i (fun x => v x)) = (v.mult:ℝ≥0∞) / Module.finrank ℚ K := by
  have hm := (closed i (fun x => v x)).measurableSet
  rw [μ,add_apply,Measure.map_apply arch_cont.measurable hm,InfPre,mass,
    InfinitePlace.card_filter_mk_eq,Measure.sum_apply _ hm]
  have he (p : Nat.Primes) : haar.map (pad p) (cyl i (fun x => v x)) = 0 := by
    have hh : pad p ⁻¹' cyl i (fun x => v x) = ∅ :=
      Set.eq_empty_of_forall_notMem (fun g => mixed p (res (cp p) i g) v)
    rw [Measure.map_apply (pad_cont p).measurable hm,hh,measure_empty]
  simp [he]

lemma mass_fin (i : K →+* A) (v : FinitePlace K) :
    μ (cyl i (av v)) = (LehmerL2.localDegree v:ℝ≥0∞) / Module.finrank ℚ K := by
  have hm := (closed i (av v)).measurableSet
  have hem : arch ⁻¹' cyl i (av v) = ∅ := by
    obtain ⟨σ,hσ⟩ := realizes v (over_base v)
    refine Set.eq_empty_of_forall_notMem fun g hg =>
      mixed (base v) σ (InfinitePlace.mk (res c0 i g)) ?_
    exact fun x => (hσ x).trans (hg x).symm
  rw [μ,add_apply,Measure.map_apply arch_cont.measurable hm,hem,measure_empty,zero_add,
    Measure.sum_apply _ hm,tsum_eq_single (base v)]
  · rw [Measure.map_apply (pad_cont _).measurable hm,FinPre,mass,fibre_card v (over_base v)]
  · intro p hp
    have h : pad p ⁻¹' cyl i (av v) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun g hg => ?_
      have e := (av_unique p (res (cp p) i g) v).mp hg
      exact hp (base_eq v (p := p) (e ▸ «over» (res (cp p) i g))).symm
    rw [Measure.map_apply (pad_cont _).measurable hm,h,measure_empty]
#print axioms mass_fin
#print axioms mass_inf
end AV
