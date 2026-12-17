import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
open Set Metric Filter
open scoped Topology
noncomputable section
namespace ProperDisk

lemma disk_minus {D : Set ℂ} (hd : D.Countable) :
    IsPreconnected (ball 0 1 \ D) := by
  let g : ℂ → ℂ := fun x => (Homeomorph.unitBall x).val
  have hg : Function.Injective g := Subtype.val_injective.comp Homeomorph.unitBall.injective
  have hc : Continuous g := continuous_subtypeVal.comp Homeomorph.unitBall.continuous
  have h := (hd.preimage hg).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have he : ball 0 1 \ D = g '' (g ⁻¹' D)ᶜ := by
    ext y
    constructor
    · rintro ⟨hy,hn⟩
      obtain ⟨x,hx⟩ := Homeomorph.unitBall.surjective (⟨y,hy⟩ : ball (0 : ℂ) 1)
      have hh : g x = y := congrArg Subtype.val hx
      exact ⟨x,show g x ∉ D from hh.symm ▸ hn,hh⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(Homeomorph.unitBall x).property,hx⟩
  rw [he]
  exact h.isPreconnected.image _ hc.continuousOn

variable {U : Set ℂ} {f : ℂ → ℂ}
def ProperOn (f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → IsCompact {x ∈ U | ‖f x‖ ≤ r}

lemma proper_comp (_ho : IsOpen U) (h0 : (0:ℂ) ∈ U) (hp : ProperOn f U) :
    ProperOn f (connectedComponentIn U 0) := by
  let V := connectedComponentIn U 0
  have hv : V ⊆ U := connectedComponentIn_subset _ _
  have hs : V ⊆ U ∩ closure V := fun _ h => ⟨hv h,subset_closure h⟩
  have hc : IsPreconnected V := isPreconnected_connectedComponentIn
  have he := (hc.subset_closure hs inter_subset_right).subset_connectedComponentIn
    (hs (mem_connectedComponentIn h0)) inter_subset_left
  intro r hr hr'
  convert (hp r hr hr').inter_right (isClosed_closure (s := V)) using 1
  exact Set.ext fun x => ⟨fun h => ⟨⟨hv h.1,h.2⟩,subset_closure h.1⟩,
    fun h => ⟨he ⟨h.1.1,h.2⟩,h.1.2⟩⟩

lemma escape (hp : ProperOn f U) (hf : ContinuousOn f U)
    {y : ℂ} (hy : y ∈ ball 0 1) {W : Set ℂ} (hw : IsOpen W)
    (hh : ∀ x ∈ U, f x = y → x ∈ W) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ U, f x = z → x ∈ W := by
  rw [mem_ball_zero_iff] at hy
  obtain ⟨r,hr,hr'⟩ := exists_between hy
  have hk := (hp r ((norm_nonneg _).trans hr.le) hr').diff hw
  have hcl := (hk.image_of_continuousOn (hf.mono (fun _ h => h.1.1))).isClosed
  have hn : y ∈ (f '' ({x ∈ U | ‖f x‖ ≤ r} \ W))ᶜ := by
    rintro ⟨x,hx,h⟩
    exact hx.2 (hh x hx.1.1 h)
  filter_upwards [hcl.isOpen_compl.mem_nhds hn, isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr hr)] with z hz hz' x hx h
  by_contra hn'
  exact hz ⟨x,⟨⟨hx,by rw [h]; exact (mem_ball_zero_iff.mp hz').le⟩,hn'⟩,h⟩

def Multi (f : ℂ → ℂ) (U : Set ℂ) : Set ℂ :=
  {y | ∃ a ∈ U, ∃ b ∈ U, f a = y ∧ f b = y ∧ a ≠ b}

lemma bij (ho : IsOpen U) (hc : IsPreconnected U) (h0 : (0:ℂ) ∈ U)
    (hd : DifferentiableOn ℂ f U) (hf : f 0 = 0) (hn : deriv f 0 ≠ 0)
    (hu : ∀ x ∈ U, f x = 0 → x = 0) (hm : MapsTo f U (ball 0 1))
    (hp : ProperOn f U) : BijOn f U (ball 0 1) := by
  have ha := hd.analyticOnNhd ho
  have hop : ∀ x ∈ U, 𝓝 (f x) ≤ map f (𝓝 x) := by
    intro x hx
    rcases (ha x hx).eventually_constant_or_nhds_le_map_nhds with he|he
    · have hh := ha.eqOn_of_preconnected_of_eventuallyEq
        (g := fun _ => f x) analyticOnNhd_const hc hx he
      have hh' : f =ᶠ[𝓝 0] (fun _ => f x) := by
        filter_upwards [ho.mem_nhds h0] with a h using hh h
      exact False.elim (hn (by rw [hh'.deriv_eq,deriv_const]))
    exact he
  have hs : SurjOn f U (ball 0 1) := by
    have hi : IsOpen (f '' U) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x,hx,rfl⟩
      exact hop x hx (image_mem_map (ho.mem_nhds hx))
    refine isPreconnected_ball.subset_of_closure_inter_subset hi
      ⟨0,mem_ball_self one_pos,0,h0,hf⟩ ?_
    rintro y ⟨hy,hy'⟩
    by_contra hy''
    have h := escape hp hd.continuousOn hy' isOpen_empty
      (fun x hx e => False.elim (hy'' ⟨x,hx,e⟩))
    obtain ⟨z,⟨x,hx,e⟩,hx'⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually h).exists
    exact hx' x hx e
  let C := {x ∈ U | deriv f x = 0}
  let D := f '' C
  have hc' : C.Countable := by
    apply (HereditarilyLindelofSpace.isLindelof C).countable_of_isDiscrete
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    have han := (hd.deriv ho).analyticOnNhd ho
    rcases (han y hy.1).eventually_eq_zero_or_eventually_ne_zero with he|he
    · exact False.elim (hn (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hy.1 he h0))
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp he
    refine ⟨ball y r,isOpen_ball,Set.ext fun x => ⟨fun hx => ?_,?_⟩⟩
    · by_contra hh
      exact hr' ⟨hx.1,hh⟩ hx.2.2
    · rintro rfl
      exact ⟨mem_ball_self hr,hy⟩
  have hdc : D.Countable := hc'.image f
  have hmo : IsOpen (Multi f U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a,ha',b,hb,rfl,he,hne⟩
    obtain ⟨V,W,hv,hw,hav,hbw,hvw⟩ := t2_separation hne
    have h1 := hop a ha' (image_mem_map (inter_mem (ho.mem_nhds ha') (hv.mem_nhds hav)))
    have h2 := hop b hb (image_mem_map (inter_mem (ho.mem_nhds hb) (hw.mem_nhds hbw)))
    rw [he] at h2
    refine mem_of_superset (inter_mem h1 h2) ?_
    rintro z ⟨⟨x,hx,rfl⟩,⟨y,hy,hy'⟩⟩
    exact ⟨x,hx.1,y,hy.1,rfl,hy',fun h => Set.disjoint_left.mp hvw hx.2 (h.symm ▸ hy.2)⟩
  have hno : Disjoint (ball 0 1 \ D) (Multi f U) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra h
    have hsub := (disk_minus hdc).subset_of_closure_inter_subset hmo
      (Set.ne_empty_iff_nonempty.mp h)
    have hsub' : ball 0 1 \ D ⊆ Multi f U := by
      apply hsub
      rintro y ⟨hy,hy',hy''⟩
      by_contra hnm
      obtain ⟨x,hx,rfl⟩ := hs hy'
      have hne : deriv f x ≠ 0 := fun e => hy'' ⟨x,⟨hx,e⟩,rfl⟩
      obtain ⟨W,hw,hwo,hxw⟩ := _root_.mem_nhds_iff.mp
        ((ha x hx).hasStrictDerivAt.eventually_left_inverse hne)
      have he := escape hp hd.continuousOn hy' hwo (by
        intro a ha' he
        have ee : a = x := by
          by_contra hne'
          exact hnm ⟨a,ha',x,hx,he,rfl,hne'⟩
        exact ee.symm ▸ hxw)
      obtain ⟨z,⟨a,ha',b,hb,ea,eb,hne'⟩,hz⟩ :=
        ((mem_closure_iff_frequently.mp hy).and_eventually he).exists
      exact hne' ((hw (hz a ha' ea)).symm.trans
        ((congrArg _ (ea.trans eb.symm)).trans (hw (hz b hb eb))))
    have hnd : 0 ∉ D := by
      rintro ⟨x,hx,he⟩
      exact hn ((hu x hx.1 he) ▸ hx.2)
    obtain ⟨a,ha',b,hb,ea,eb,hab⟩ := hsub' ⟨mem_ball_self one_pos,hnd⟩
    exact hab ((hu _ ha' ea).trans (hu _ hb eb).symm)
  refine ⟨hm,?_,hs⟩
  intro a ha' b hb he
  by_contra hne
  obtain ⟨z,hz,hz',hz''⟩ := (hdc.dense_compl ℝ).exists_mem_open (isOpen_ball.inter hmo)
    ⟨f a,hm ha',a,ha',b,hb,rfl,he.symm,hne⟩
  exact Set.disjoint_left.mp hno ⟨hz',hz⟩ hz''
end ProperDisk
