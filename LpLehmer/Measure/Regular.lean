import LpLehmer.Places.Topology
open NumberField MeasureTheory Set
open scoped Classical ENNReal Topology NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]

def cell (i : K →+* A) (y : Y) := cyl i (fun x => val y (i x))
omit [NumberField K] in
lemma self_cell (i : K →+* A) (y : Y) : y ∈ cell i y := fun _ => rfl
theorem cell_properties (i : K →+* A) (y : Y) :
    IsOpen (cell i y) ∧ IsCompact (cell i y) ∧ 0 < μ (cell i y) ∧ μ (cell i y) < ∞ := by
  have h0 : (Module.finrank ℚ K : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
  · let v := InfinitePlace.mk (res c0 i g)
    change IsOpen (cyl i (fun x => v x)) ∧ IsCompact (cyl i (fun x => v x)) ∧
      0 < μ (cyl i (fun x => v x)) ∧ μ (cyl i (fun x => v x)) < ∞
    rw [mass_inf]
    exact ⟨(arch_cylinder i v).2,(arch_cylinder i v).1,
      ENNReal.div_pos (by exact_mod_cast v.mult_pos.ne') (by simp),
      ENNReal.div_lt_top (by simp) h0⟩
  · let v := placeP (res (cp p) i g)
    have he : cell i (pad p g) = cyl i (av v) := by
      unfold cell
      exact congrArg (cyl i) (funext ((pad_cyl i p g v).mpr rfl))
    rw [he,mass_fin]
    exact ⟨(pad_cylinder i v).2,(pad_cylinder i v).1,
      ENNReal.div_pos (by exact_mod_cast (LehmerL2.local_pos v).ne') (by simp),
      ENNReal.div_lt_top (by simp) h0⟩

theorem cylinder_basis {y : Y} {U : Set Y} (hu : U ∈ 𝓝 y) :
    ∃ L : IntermediateField ℚ A, FiniteDimensional ℚ L ∧ cell L.val.toRingHom y ⊆ U := by
  have h : Topology.IsInducing val := ⟨rfl⟩
  rw [h.nhds_eq_comap,Filter.mem_comap] at hu
  obtain ⟨s,hs,hsu⟩ := hu
  rw [nhds_pi,Filter.mem_pi] at hs
  obtain ⟨I,hI,t,ht,hst⟩ := hs
  let L := IntermediateField.adjoin ℚ I
  have : Finite I := hI
  refine ⟨L,IntermediateField.finiteDimensional_adjoin fun _ _ =>
    Algebra.IsIntegral.isIntegral _,?_⟩
  intro z hz
  apply hsu
  apply hst
  intro x hx
  have he : val z x = val y x := hz ⟨x,IntermediateField.mem_adjoin_of_mem ℚ hx⟩
  rw [he]
  exact mem_of_mem_nhds (ht x)

instance : TotallySeparatedSpace Y := by
  constructor
  intro y _ z _ h
  obtain ⟨L,hL,hs⟩ := cylinder_basis (isOpen_compl_singleton.mem_nhds
    (show y ∈ ({z}:Set Y)ᶜ from h))
  let _ := NumberField.of_module_finite ℚ L
  have hc := cell_properties L.val.toRingHom y
  exact ⟨_,_,hc.1,hc.2.1.isClosed.isOpen_compl,self_cell _ _,
    fun hz => hs hz rfl,by simp,disjoint_compl_right⟩
instance : IsLocallyFiniteMeasure μ := by
  constructor
  intro y
  have h := cell_properties (algebraMap ℚ A) y
  exact ⟨_,h.1.mem_nhds (self_cell _ _),h.2.2.2⟩
instance : μ.IsOpenPosMeasure := by
  constructor
  rintro U hu ⟨y,hy⟩
  obtain ⟨L,hL,hs⟩ := cylinder_basis (hu.mem_nhds hy)
  let _ := NumberField.of_module_finite ℚ L
  exact ((cell_properties L.val.toRingHom y).2.2.1.trans_le (measure_mono hs)).ne'
theorem regular : μ.Regular := by infer_instance
theorem finite_on_compacts (s : Set Y) (h : IsCompact s) : μ s < ∞ := h.measure_lt_top

instance : haar.IsHaarMeasure := by unfold haar;infer_instance
instance : haar.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : IsProbabilityMeasure (haar.map (fun a => a*g)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

def translate (s : G) (y : Y) : Y :=
  ⟨fun x => val y (s⁻¹ x),by
    rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
    · exact Or.inl ⟨g*s⁻¹,fun _ => rfl⟩
    exact Or.inr ⟨p,g*s⁻¹,fun _ => rfl⟩⟩

theorem continuous_translate : Continuous (fun z : G × Y => translate z.1 z.2) := by
  apply (show Topology.IsInducing val from ⟨rfl⟩).continuous_iff.mpr
  refine continuous_pi fun x => ?_
  apply continuous_iff_continuousAt.mpr
  intro z
  have ho := (lc x).isOpen_fiber (z.1⁻¹ x)
  have hu := ho.preimage (show Continuous (fun t : G × Y => t.1⁻¹) by fun_prop)
  refine ((val_cont (z.1⁻¹ x)).comp continuous_snd).continuousAt.congr ?_
  filter_upwards [hu.mem_nhds (show z ∈ (fun t : G × Y => t.1⁻¹) ⁻¹'
    {g : G | g x = z.1⁻¹ x} from rfl)] with t ht
  change val t.2 (z.1⁻¹ x) = val t.2 (t.1⁻¹ x)
  exact congrArg (val t.2) (Eq.symm ht)
theorem invariant (s : G) : MeasurePreserving (translate s) μ μ := by
  have h : Measurable (translate s) :=
    (continuous_translate.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨h,?_⟩
  ext U hu
  rw [Measure.map_apply h hu,μ,add_apply,add_apply,Measure.sum_apply _ (h hu),
    Measure.sum_apply _ hu]
  congr 1
  · rw [Measure.map_apply arch_cont.measurable (h hu),Measure.map_apply arch_cont.measurable hu]
    exact measure_preimage_mul_right haar s⁻¹ (arch ⁻¹' U)
  · apply tsum_congr
    intro p
    rw [Measure.map_apply (pad_cont p).measurable (h hu),Measure.map_apply (pad_cont p).measurable hu]
    exact measure_preimage_mul_right haar s⁻¹ (pad p ⁻¹' U)
#print axioms cylinder_basis
#print axioms regular
#print axioms invariant
end AV
