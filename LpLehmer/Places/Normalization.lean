import LpLehmer.Measure.Regular
open NumberField MeasureTheory Set
open scoped Classical ENNReal Topology NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]

/-- Literal restriction to the usual absolute values of the rationals. -/
def Usual (w : AbsoluteValue A ℝ) :=
  (∀ q : ℚ, w (q:A) = ‖q‖) ∨ (∃ p : Nat.Primes, ∀ q : ℚ, w (q:A) = ‖(q : ℚ_[p.val])‖)

lemma pad_rat (p : Nat.Primes) (g : G) (q : ℚ) :
    val (pad p g) (q:A) = ‖(q:ℚ_[p.val])‖ := by
  change ‖cp p (g (q:A))‖ = _
  rw [map_ratCast,map_ratCast,← PadicAlgCl.norm_extends p.val,map_ratCast]

lemma arch_rat (g : G) (q : ℚ) : val (arch g) (q:A) = ‖q‖ := by
  change ‖c0 (g (q:A))‖ = _
  simp [← Rat.norm_cast_real]

theorem normalized_iff (w : AbsoluteValue A ℝ) : Normalized w ↔ Usual w := by
  constructor
  · intro hw
    obtain ⟨y,hy,_⟩ := all_places w hw
    rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
    · exact Or.inl (fun q => (congrFun hy _).symm.trans (arch_rat g q))
    exact Or.inr ⟨p,fun q => (congrFun hy _).symm.trans (pad_rat p g q)⟩
  · rintro (h|⟨p,hp⟩)
    · exact Or.inl h
    have hn (n : ℕ) : w (n:A) = ‖(n:ℚ_[p.val])‖ := by simpa using hp n
    refine Or.inr ⟨?_,p,(hn _).trans Padic.norm_p⟩
    have hu : IsUltrametricDist (WithAbs w) := by
      rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
      intro n
      change w ((WithAbs.equiv w) (n:WithAbs w)) ≤ 1
      rw [map_natCast,hn]
      exact IsUltrametricDist.norm_natCast_le_one _ _
    intro x y
    exact IsUltrametricDist.isNonarchimedean_norm (WithAbs.toAbs w x) (WithAbs.toAbs w y)

lemma normalized_unique {w v : AbsoluteValue A ℝ} (hw : Normalized w)
    (hv : Normalized v) (he : w.IsEquiv v) : w = v := by
  have aux (x : A) (hn : w x ≠ 1) (hx : 0 < w x) (h : w x = v x) : w = v := by
    obtain ⟨b,_,hb⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp he
    have h1 : b = 1 := (Real.rpow_right_inj hx hn).mp
      ((congrFun hb x).trans (h.symm.trans (Real.rpow_one _).symm))
    exact AbsoluteValue.ext fun y => by simpa [h1] using congrFun hb y
  obtain ⟨y,hy,_⟩ := all_places w hw
  obtain ⟨z,hz,_⟩ := all_places v hv
  have hc (t : A) : val y t < 1 ↔ val z t < 1 := by rw [hy,hz];exact he.lt_one_iff
  rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩ <;> rcases cov z with ⟨k,rfl⟩|⟨q,k,rfl⟩
  · have h : w ((2:ℕ):A) = (2:ℕ) := (congrFun hy _).symm.trans (arch_nat g 2)
    apply aux ((2:ℕ):A) (by rw [h];norm_num) (by rw [h];norm_num)
    exact h.trans ((arch_nat k _).symm.trans (congrFun hz _))
  · have h := (hc _).mpr ((pad_small q q k).mpr rfl)
    rw [arch_nat] at h
    exact False.elim (h.not_ge (by exact_mod_cast q.property.one_le))
  · have h := (hc _).mp ((pad_small p p g).mpr rfl)
    rw [arch_nat] at h
    exact False.elim (h.not_ge (by exact_mod_cast p.property.one_le))
  · have hp := (pad_small p p g).mpr rfl
    obtain rfl := (pad_small q p k).mp ((hc _).mp hp)
    apply aux (q.val:A) ((congrFun hy _).symm.trans_lt hp).ne
      (w.pos (by exact_mod_cast q.property.ne_zero))
    have he' := (pad_rat q g (q.val:ℚ)).trans (pad_rat q k (q.val:ℚ)).symm
    rw [Rat.cast_natCast] at he'
    exact (congrFun hy _).symm.trans (he'.trans (congrFun hz _))

theorem log_locally_constant (α : A) : IsLocallyConstant (f α) := by
  let L := IntermediateField.adjoin ℚ ({α}:Set A)
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral _)
  let _ := NumberField.of_module_finite ℚ L
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  exact ⟨_,(cell_properties L.val.toRingHom y).1,self_cell _ _,
    fun _ hz => congrArg Real.log (hz ⟨α,IntermediateField.mem_adjoin_simple_self ℚ α⟩)⟩

theorem log_compact (α : A) (ha : α ≠ 0) : HasCompactSupport (f α) := by
  let L := IntermediateField.adjoin ℚ ({α}:Set A)
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral _)
  let _ := NumberField.of_module_finite ℚ L
  let x : L := ⟨α,IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hx : x ≠ 0 := fun e => ha (congrArg L.val e)
  let S := (FinitePlace.hasFiniteMulSupport hx).toFinset
  have h : IsCompact (⋃ v ∈ S, cyl L.val.toRingHom (av v)) :=
    S.finite_toSet.isCompact_biUnion (fun v _ => (pad_cylinder _ v).1)
  apply HasCompactSupport.intro ((isCompact_range arch_cont).union h)
  intro y hy
  rcases cov y with ⟨g,rfl⟩|⟨p,g,rfl⟩
  · exact False.elim (hy (Or.inl ⟨g,rfl⟩))
  let v := placeP (res (cp p) L.val.toRingHom g)
  have hv : pad p g ∈ cyl L.val.toRingHom (av v) := (pad_cyl _ _ _ _).mpr rfl
  have he : v x = 1 := by
    by_contra hn
    exact hy (Or.inr (mem_iUnion₂.mpr ⟨v,(FinitePlace.hasFiniteMulSupport hx).mem_toFinset.mpr hn,hv⟩))
  change Real.log (val _ (L.val.toRingHom x)) = 0
  rw [hv x,av,he,Real.one_rpow,Real.log_one]

theorem torsion_invariant (α ζ : A) (hζ : IsOfFinOrder ζ) : f (α*ζ) = f α := by
  funext y
  obtain ⟨w,_,hy⟩ := point_abs y
  have hn : IsOfFinOrder (w ζ) := by
    obtain ⟨n,hp,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hp,by rw [← map_pow,he,map_one]⟩
  rw [f,f,hy,map_mul,IsOfFinOrder.eq_one (w.nonneg _) hn,mul_one]
#print axioms normalized_iff
#print axioms normalized_unique
#print axioms log_compact
#print axioms torsion_invariant
end AV
