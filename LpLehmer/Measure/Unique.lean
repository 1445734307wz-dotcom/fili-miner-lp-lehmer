import LpLehmer.Measure.Regular
open NumberField MeasureTheory Set
open scoped Classical ENNReal Topology NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]

def enumA := (exists_surjective_nat A).choose
def prefixA (n : ℕ) := (Finset.range n).image enumA
def extn (n : ℕ) := FiniteGaloisIntermediateField.adjoin ℚ (prefixA n : Set A)
def lev (n : ℕ) := (extn n).toIntermediateField
instance (n : ℕ) : NumberField (lev n) := by
  have : FiniteDimensional ℚ (lev n) := (extn n).finiteDimensional
  exact NumberField.of_module_finite ℚ (lev n)
instance (n : ℕ) : IsGalois ℚ (lev n) := (extn n).isGalois
lemma lev_le {n m : ℕ} (h : n ≤ m) : lev n ≤ lev m :=
  IntermediateField.normalClosure_mono _ _ (IntermediateField.adjoin.mono ℚ _ _
    (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono h))))
lemma lev_exhaust (s : Set A) (hs : s.Finite) : ∃ n, s ⊆ (lev n : Set A) := by
  have he : Function.Surjective enumA := (exists_surjective_nat A).choose_spec
  obtain ⟨N,hN⟩ := (hs.image (Function.surjInv he)).bddAbove
  refine ⟨N+1,?_⟩
  intro x hx
  apply FiniteGaloisIntermediateField.subset_adjoin ℚ (prefixA (N+1) : Set A)
  exact Finset.mem_image.mpr ⟨Function.surjInv he x,
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hN ⟨x,hx,rfl⟩)),Function.surjInv_eq he x⟩

def block (n : ℕ) (y : Y) := cell (lev n).val.toRingHom y
def blocks : Set (Set Y) := {s | ∃ n y, s = block n y}
lemma block_inter {n m : ℕ} {x y z : Y} (hx : z ∈ block n x) (hy : z ∈ block m y) :
    block n x ∩ block m y = block (max n m) z := by
  have hm : ∀ a b : ℕ, a ≤ b → ∀ w t : Y, t ∈ block b w → t ∈ block a w := by
    intro a b h w t ht u
    exact ht ⟨u.val,lev_le h u.property⟩
  have hr {n : ℕ} {z x : Y} (h : z ∈ block n x) (t : Y) :
      t ∈ block n z ↔ t ∈ block n x :=
    ⟨fun ht u => (ht u).trans (h u),fun ht u => (ht u).trans (h u).symm⟩
  ext t
  rw [Set.mem_inter_iff,← hr hx,← hr hy]
  rcases le_total n m with h|h
  · rw [max_eq_right h]
    exact ⟨And.right,fun e => ⟨hm _ _ h _ _ e,e⟩⟩
  rw [max_eq_left h]
  exact ⟨And.left,fun e => ⟨e,hm _ _ h _ _ e⟩⟩
lemma block_basis : TopologicalSpace.IsTopologicalBasis blocks := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨n,y,rfl⟩
    exact (cell_properties (lev n).val.toRingHom y).1
  intro y U hy hu
  have h := hu.mem_nhds hy
  rw [(show Topology.IsInducing val from ⟨rfl⟩).nhds_eq_comap,Filter.mem_comap] at h
  obtain ⟨s,hs,hsu⟩ := h
  rw [nhds_pi,Filter.mem_pi] at hs
  obtain ⟨I,hI,t,ht,hst⟩ := hs
  obtain ⟨n,hn⟩ := lev_exhaust I hI
  refine ⟨block n y,⟨n,y,rfl⟩,self_cell _ _,?_⟩
  intro z hz
  apply hsu
  apply hst
  intro a ha
  have he : val z a = val y a := hz ⟨a,hn ha⟩
  rw [he]
  exact mem_of_mem_nhds (ht a)

theorem unique_measure (ν : Measure Y)
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (i : L →+* A) (y : Y),
      ν (cell i y) = μ (cell i y)) : ν = μ := by
  obtain ⟨s,hs,hcov⟩ := isLindelof_univ.elim_countable_subcover (block 0)
    (fun y => (cell_properties (lev 0).val.toRingHom y).1)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,self_cell _ _⟩)
  have hpi : IsPiSystem blocks := by
    rintro _ ⟨n,x,rfl⟩ _ ⟨m,y,rfl⟩ ⟨z,hz,hz'⟩
    exact ⟨_,z,block_inter hz hz'⟩
  symm
  refine Measure.ext_of_generateFrom_of_cover_subset block_basis.borel_eq_generateFrom hpi
    (T := block 0 '' s) ?_ (hs.image _) ?_ ?_ ?_
  · rintro _ ⟨y,_,rfl⟩
    exact ⟨0,y,rfl⟩
  · rw [Set.sUnion_image]
    exact Set.eq_univ_of_forall fun y => hcov (mem_univ y)
  · rintro _ ⟨y,_,rfl⟩
    exact (cell_properties (lev 0).val.toRingHom y).2.2.2.ne
  · rintro _ ⟨n,y,rfl⟩
    exact (h (lev n) (lev n).val.toRingHom y).symm
#print axioms unique_measure
end AV
