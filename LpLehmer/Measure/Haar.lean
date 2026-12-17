import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.FieldTheory.PrimitiveElement
open NumberField MeasureTheory Set
open scoped Classical ENNReal Topology
noncomputable section
namespace AV
abbrev A := AlgebraicClosure ℚ
abbrev G := A ≃ₐ[ℚ] A
scoped instance instMeasG : MeasurableSpace G := borel G
scoped instance instBorelG : BorelSpace G := ⟨rfl⟩
variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [CharZero E] [IsAlgClosed E]

def allG : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
def haar : Measure G := Measure.haarMeasure allG
instance : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self (K₀ := allG)⟩
instance : haar.IsMulLeftInvariant := by unfold haar;infer_instance

def act (g : G) : A →+* A := g.toRingEquiv.toRingHom
lemma lc (x : A) : IsLocallyConstant fun g : G => g x := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun h : G => g⁻¹ * h) ⁻¹' (MulAction.stabilizer G x : Set G),
    (stabilizer_isOpen_of_isIntegral x).preimage (by fun_prop),?_,?_⟩
  · simp
  intro h hh
  change g.symm (h x) = x at hh
  exact g.symm_apply_eq.mp hh

def res (e : A →+* E) (i : K →+* A) (g : G) : K →+* E :=
  e.comp ((act g).comp i)
lemma on_gen {x : K} (hx : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤)
    {s t : K →+* E} (he : s x = t x) : s = t := by
  have h : s.toRatAlgHom = t.toRatAlgHom := AlgHom.ext_of_fieldAdjoin_eq_top hx (by
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact he)
  exact congrArg AlgHom.toRingHom h

lemma lc_res (e : A →+* E) (i : K →+* A) : IsLocallyConstant (res e i) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  obtain ⟨U,hU,hg,he⟩ := (IsLocallyConstant.iff_exists_open _).mp (lc (i x)) g
  exact ⟨U,hU,hg,fun h hh => on_gen hx (congrArg e (he h hh))⟩

lemma trans_emb (i j : K →+* A) : ∃ g : G, (act g).comp i = j := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  have hm (k : K →+* A) : minpoly ℚ (k x) = minpoly ℚ x :=
    minpoly.algHom_eq k.toRatAlgHom k.toRatAlgHom.injective x
  have he : Polynomial.aeval (j x) (minpoly ℚ (i x)) = 0 := by
    rw [hm,← hm j,minpoly.aeval]
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) he
  exact ⟨g,on_gen hx hg⟩

lemma lift_emb (e : A →+* E) (s : K →+* E) : ∃ j : K →+* A, e.comp j = s := by
  have h : Function.Bijective (fun i : K →+* A => e.comp i) := by
    rw [Fintype.bijective_iff_injective_and_card,Embeddings.card,Embeddings.card]
    exact ⟨fun _ _ he => RingHom.ext fun x =>
      e.injective (congrArg (fun f : K →+* E => f x) he),rfl⟩
  exact h.2 s

lemma same_mass (e : A →+* E) (i : K →+* A) (s t : K →+* E) :
    haar {g | res e i g = s} = haar {g | res e i g = t} := by
  obtain ⟨j,rfl⟩ := lift_emb e s
  obtain ⟨k,rfl⟩ := lift_emb e t
  obtain ⟨h,rfl⟩ := trans_emb j k
  rw [← measure_preimage_mul haar h {g | res e i g = e.comp ((act h).comp j)}]
  congr 1
  ext g
  change res e i g = e.comp j ↔ res e i (h*g) = e.comp ((act h).comp j)
  simp only [DFunLike.ext_iff]
  exact forall_congr' fun x =>
    (e.injective.eq_iff.trans (h.injective.eq_iff.symm.trans e.injective.eq_iff.symm))

lemma mass (e : A →+* E) (i : K →+* A) (s : Finset (K →+* E)) :
    haar {g | res e i g ∈ s} = (s.card:ℝ≥0∞) / Module.finrank ℚ K := by
  let U := fun t => {g | res e i g = t}
  have hs (T : Finset (K →+* E)) (t : K →+* E) :
      haar {g | res e i g ∈ T} = T.card * haar (U t) := by
    have he : {g | res e i g ∈ T} = ⋃ b ∈ T, U b := by ext; simp [U]
    have hp : (T : Set (K →+* E)).PairwiseDisjoint U := by
      intro a _ b _ h
      exact Set.disjoint_left.mpr fun _ ha hb => h (ha.symm.trans hb)
    rw [he,measure_biUnion_finset hp (fun b _ => ((lc_res e i).isOpen_fiber b).measurableSet)]
    simp_rw [show ∀ b, haar (U b) = haar (U t) from fun b => same_mass e i b t,
      Finset.sum_const,nsmul_eq_mul]
  let t := e.comp i
  have h := hs Finset.univ t
  simp only [Finset.mem_univ,setOf_true,measure_univ,Finset.card_univ,Embeddings.card] at h
  have h0 : (Module.finrank ℚ K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [hs s t,ENNReal.eq_div_iff h0 (by simp),mul_left_comm,← h,mul_one]
end AV
