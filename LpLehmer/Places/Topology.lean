import LpLehmer.Places.Places
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Algebra.AlgebraicCard
open NumberField MeasureTheory Set
open scoped Classical ENNReal Topology NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]

lemma point_abs (y : Y) : ∃ w : AbsoluteValue A ℝ, Normalized w ∧ val y = w := by
  rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
  · refine ⟨place (c0.comp (act g)), Or.inl ?_,rfl⟩
    intro q
    simp [place_apply,← Rat.norm_cast_real]
  refine ⟨place ((cp p).comp (act g)),Or.inr ⟨?_,p,?_⟩,rfl⟩
  · intro x y
    rw [place_apply,place_apply,place_apply,map_add]
    exact PadicAlgCl.isNonarchimedean _ _ _
  rw [place_apply,map_natCast,← PadicAlgCl.valuation_coe,PadicAlgCl.valuation_p]
  simp
def normalizedPlaces : Y ≃ {w : AbsoluteValue A ℝ // Normalized w} where
  toFun y := ⟨(point_abs y).choose,(point_abs y).choose_spec.1⟩
  invFun w := (all_places w.val w.property).exists.choose
  left_inv y := (all_places _ (point_abs y).choose_spec.1).unique
    (all_places _ (point_abs y).choose_spec.1).exists.choose_spec (point_abs y).choose_spec.2
  right_inv w := by
    let y := (all_places w.val w.property).exists.choose
    exact Subtype.ext (AbsoluteValue.ext fun x =>
      congrFun ((point_abs y).choose_spec.2.symm.trans
        (all_places w.val w.property).exists.choose_spec) x)

lemma arch_nat (g : G) (n : ℕ) : val (arch g) (n:A) = n := by
  change ‖c0 (g (n:A))‖ = _
  rw [map_natCast,map_natCast,Complex.norm_natCast]
lemma pad_small (p q : Nat.Primes) (g : G) :
    val (pad p g) (q.val:A) < 1 ↔ p = q := by
  let σ := res (cp p) (algebraMap ℚ A) g
  have he : val (pad p g) (q.val:A) = ‖σ (q.val:ℚ)‖ := by
    change ‖cp p (g (q.val:A))‖ = _
    rw [map_natCast,map_natCast,map_natCast]
  rw [he]
  constructor
  · intro h
    have ho : Over (placeP σ) q.val := by
      rw [Over,Ideal.liesOver_span_iff (placeP σ).maximalIdeal.isPrime.ne_top
        (Nat.prime_iff_prime_int.mp q.property),← FinitePlace.norm_lt_one_iff_mem ℚ,
        FinitePlace.norm_embedding_eq]
      have h' : placeP σ (q.val:ℚ) < 1 := (placeP_eqv σ).lt_one_iff.mp h
      simpa using h'
    exact (base_eq _ (p := p) («over» σ)).symm.trans (base_eq _ (p := q) ho)
  · rintro rfl
    rw [prime_norm]
    exact prime_lt _
lemma arch_open : IsOpen (range arch) := by
  have he : range arch = {y : Y | 1 < val y (2:A)} := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      simpa using (show (1:ℝ) < val (arch g) ((2:ℕ):A) by rw [arch_nat];norm_num)
    intro h
    rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
    · exact ⟨g,rfl⟩
    have hb := (PadicAlgCl.isNonarchimedean p.val).apply_natCast_le_one
      (n := 2) (by simp) (by simp)
    change 1 < ‖cp p (g (2:A))‖ at h
    simp only [map_ofNat] at h
    norm_num at hb
    exact False.elim (h.not_ge hb)
  rw [he]
  exact isOpen_lt continuous_const (val_cont _)
lemma pad_open (p : Nat.Primes) : IsOpen (range (pad p)) := by
  have he : range (pad p) = {y : Y | val y (p.val:A) < 1} := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact (pad_small _ _ _).mpr rfl
    intro h
    rcases cov y with ⟨g,rfl⟩|⟨q,g,rfl⟩
    · exact False.elim ((show 1 ≤ val (arch g) (p.val:A) by
        rw [arch_nat];exact_mod_cast p.property.one_le).not_gt h)
    obtain rfl := (pad_small _ _ _).mp h
    exact ⟨g,rfl⟩
  rw [he]
  exact isOpen_lt (val_cont _) continuous_const

def chart : Option Nat.Primes → G → Y
  | none => arch
  | some p => pad p
lemma chart_prop (j : Option Nat.Primes) :
    Continuous (chart j) ∧ IsOpen (range (chart j)) := by
  cases j with
  | none => exact ⟨arch_cont,arch_open⟩
  | some p => exact ⟨pad_cont _,pad_open _⟩
lemma cover (y : Y) : ∃ j, y ∈ range (chart j) := by
  rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
  · exact ⟨none,g,rfl⟩
  exact ⟨some p,g,rfl⟩
instance : WeaklyLocallyCompactSpace Y := by
  constructor
  intro y
  obtain ⟨j,hj⟩ := cover y
  exact ⟨_,isCompact_range (chart_prop j).1,(chart_prop j).2.mem_nhds hj⟩
instance : SigmaCompactSpace Y := by
  apply SigmaCompactSpace.of_countable (range fun j => range (chart j)) (countable_range _)
  · rintro _ ⟨j,rfl⟩
    exact isCompact_range (chart_prop j).1
  exact eq_univ_of_forall fun y => by
    obtain ⟨j,hj⟩ := cover y
    exact mem_sUnion.mpr ⟨_,⟨j,rfl⟩,hj⟩
instance : Countable A := Set.countable_univ_iff.mp ((Algebraic.countable ℚ A).mono
  (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))
instance : TopologicalSpace.PseudoMetrizableSpace Y :=
  by
    have h : Topology.IsInducing val := ⟨rfl⟩
    exact h.pseudoMetrizableSpace

lemma open_chart {U : Set Y} {j : Option Nat.Primes} (hU : U ⊆ range (chart j))
    (h : IsOpen (chart j ⁻¹' U)) : IsOpen U := by
  have he : U = range (chart j) \ (chart j '' (chart j ⁻¹' U)ᶜ) := by
    ext y
    refine ⟨fun hy => ⟨hU hy,?_⟩,?_⟩
    · rintro ⟨g,hg,rfl⟩
      exact hg hy
    · rintro ⟨⟨g,rfl⟩,hn⟩
      by_contra h'
      exact hn ⟨g,h',rfl⟩
  rw [he]
  exact (chart_prop j).2.sdiff ((chart_prop j).1.isClosedMap _ h.isClosed_compl)
lemma arch_sub (i : K →+* A) (v : InfinitePlace K) :
    cyl i (fun x => v x) ⊆ range arch := by
  intro y hy
  rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
  · exact ⟨g,rfl⟩
  exact False.elim (not_pad i p g v hy)
lemma pad_sub (i : K →+* A) (v : FinitePlace K) :
    cyl i (av v) ⊆ range (pad (base v)) := by
  intro y hy
  rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
  · exact False.elim (not_arch i g v hy)
  have e := (pad_cyl i p g v).mp hy
  rw [base_eq v (p := p) (e ▸ «over» (res (cp p) i g))]
  exact ⟨g,rfl⟩

theorem arch_cylinder (i : K →+* A) (v : InfinitePlace K) :
    IsCompact (cyl i (fun x => v x)) ∧ IsOpen (cyl i (fun x => v x)) := by
  refine ⟨(isCompact_range arch_cont).of_isClosed_subset (closed _ _) (arch_sub i v),
    open_chart (j := none) (arch_sub i v) ?_⟩
  rw [chart,show arch ⁻¹' cyl i (fun x => v x) = {g | InfinitePlace.mk (res c0 i g) = v} from
      Set.ext fun g => arch_cyl i g v]
  exact ((lc_res c0 i).comp InfinitePlace.mk).isOpen_fiber v
theorem pad_cylinder (i : K →+* A) (v : FinitePlace K) :
    IsCompact (cyl i (av v)) ∧ IsOpen (cyl i (av v)) := by
  refine ⟨(isCompact_range (pad_cont _)).of_isClosed_subset (closed _ _) (pad_sub i v),
    open_chart (j := some (base v)) (pad_sub i v) ?_⟩
  rw [chart,show pad (base v) ⁻¹' cyl i (av v) =
    {g | placeP (res (cp (base v)) i g) = v} from Set.ext fun g => pad_cyl i _ g v]
  exact ((lc_res (cp (base v)) i).comp placeP).isOpen_fiber v
end AV
