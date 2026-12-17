import LpLehmer.Places.Normalization
import Mathlib.NumberTheory.Ostrowski
open NumberField MeasureTheory Set
open scoped Classical ENNReal Topology NumberField
noncomputable section
namespace AV
variable {K : Type} [Field K] [NumberField K]
open Filter

lemma under_nontrivial (w : AbsoluteValue A ℝ) (h : w.IsNontrivial) :
    (w.under ℚ).IsNontrivial := by
  by_contra hh
  have he (r : ℚ) : w (algebraMap ℚ A r) ≤ 1 := by
    by_cases hr : r = 0
    · simp [hr]
    exact ((AbsoluteValue.not_isNontrivial_iff _).mp hh r hr).le
  have hna : IsNonarchimedean w := by
    have hu : IsUltrametricDist (WithAbs w) := by
      rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
      intro n
      change w ((WithAbs.equiv w) (n:WithAbs w)) ≤ 1
      rw [map_natCast]
      simpa using he n
    intro x y
    exact IsUltrametricDist.isNonarchimedean_norm (WithAbs.toAbs w x) (WithAbs.toAbs w y)
  have hle (x : A) : w x ≤ 1 :=
    hna.apply_le_one_of_isIntegral he (Algebra.IsIntegral.isIntegral x)
  obtain ⟨x,hx,hne⟩ := h
  have hh' := hle x⁻¹
  rw [map_inv₀] at hh'
  exact hne (le_antisymm (hle x) ((inv_le_one₀ (w.pos hx)).mp hh'))

lemma growth {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a^n ≤ (n+1:ℝ)*b^n) : a ≤ b := by
  rcases hb.eq_or_lt with h0|h0
  · simpa [← h0] using h 1
  by_contra! hlt
  have hr := (one_lt_div h0).mpr hlt
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 hr)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0 < 1))).exists
  simp only [pow_one,pow_zero,← add_div] at hn
  rw [div_lt_one (pow_pos (zero_lt_one.trans hr) _),div_pow,lt_div_iff₀ (pow_pos h0 n)] at hn
  exact hn.not_ge (h n)

lemma triangle (w : AbsoluteValue A ℝ) (r : ℝ) (hr : 0 < r)
    (hn : ∀ n : ℕ, w (n:A) ^ r ≤ n) (x y : A) :
    w (x+y) ^ r ≤ w x ^ r + w y ^ r := by
  let b := w x ^ r + w y ^ r
  have hb : 0 ≤ b := add_nonneg (Real.rpow_nonneg (w.nonneg _) _) (Real.rpow_nonneg (w.nonneg _) _)
  have hw (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : (a^n)^r = (a^r)^n := by
    rw [← Real.rpow_natCast_mul ha,mul_comm,Real.rpow_mul_natCast ha]
  suffices w (x+y) ≤ b ^ r⁻¹ by
    exact (Real.rpow_le_rpow (w.nonneg _) this hr.le).trans_eq (Real.rpow_inv_rpow hb hr.ne')
  apply growth (Real.rpow_nonneg hb _)
  intro n
  rw [← map_pow,add_pow]
  refine (w.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range (n+1), (b ^ r⁻¹)^n := by
      apply Finset.sum_le_sum
      intro k hk
      apply (Real.rpow_le_rpow_iff (w.nonneg _) (pow_nonneg (Real.rpow_nonneg hb _) _) hr).mp
      rw [hw _ (Real.rpow_nonneg hb _),Real.rpow_inv_rpow hb hr.ne',map_mul,map_mul,map_pow,map_pow,
        Real.mul_rpow (mul_nonneg (pow_nonneg (w.nonneg _) _) (pow_nonneg (w.nonneg _) _)) (w.nonneg _),
        Real.mul_rpow (pow_nonneg (w.nonneg _) _) (pow_nonneg (w.nonneg _) _),
        hw _ (w.nonneg _),hw _ (w.nonneg _)]
      unfold b
      rw [add_pow]
      have h1 := Real.rpow_nonneg (w.nonneg x) r
      have h2 := Real.rpow_nonneg (w.nonneg y) r
      exact (mul_le_mul_of_nonneg_left (hn _) (by positivity)).trans
        (Finset.single_le_sum (f := fun i => (w x ^ r)^i * (w y ^ r)^(n-i) * (n.choose i : ℝ)) (fun _ _ => by positivity) hk)
    _ = _ := by simp [nsmul_eq_mul]

def rescale (w : AbsoluteValue A ℝ) (r : ℝ) (hr : 0 < r)
    (hn : ∀ n : ℕ, w (n:A) ^ r ≤ n) : AbsoluteValue A ℝ where
  toFun x := w x ^ r
  map_mul' x y := by rw [map_mul,Real.mul_rpow (w.nonneg _) (w.nonneg _)]
  nonneg' x := Real.rpow_nonneg (w.nonneg x) _
  eq_zero' x := by
    by_cases hx : x = 0
    · simp [hx,Real.zero_rpow hr.ne']
    exact iff_of_false (Real.rpow_pos_of_pos (w.pos hx) _).ne' hx
  add_le' := triangle w r hr hn

theorem unique_representative (w : AbsoluteValue A ℝ) (hw : w.IsNontrivial) :
    ∃! v : AbsoluteValue A ℝ, Usual v ∧ w.IsEquiv v := by
  have hex : ∃ b : AbsoluteValue ℚ ℝ, (w.under ℚ).IsEquiv b ∧
      (∀ n : ℕ, b n ≤ n) ∧ ((∀ q, b q = ‖q‖) ∨
        ∃ p : Nat.Primes, ∀ q, b q = ‖(q : ℚ_[p.val])‖) := by
    rcases Rat.AbsoluteValue.equiv_real_or_padic _ (under_nontrivial w hw) with h|⟨p,⟨hp,h⟩,_⟩
    · refine ⟨_,h,fun n => ?_,Or.inl fun q => ?_⟩
      · simp
      simp [← Rat.norm_cast_real]
    · have he (q : ℚ) : Rat.AbsoluteValue.padic p q = ‖(q:ℚ_[p])‖ := (Padic.eq_padicNorm q).symm
      refine ⟨_,h,fun n => ?_,Or.inr ⟨⟨p,hp.out⟩,he⟩⟩
      by_cases hn : n = 0
      · simp [hn]
      rw [he,Rat.cast_natCast]
      exact (IsUltrametricDist.norm_natCast_le_one _ n).trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  obtain ⟨b,hb,hn,hb'⟩ := hex
  obtain ⟨r,hr,h⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hb
  have hq (q : ℚ) : w (q:A)^r = b q := by
    have hh : w (algebraMap ℚ A q)^r = b q := congrFun h q
    rw [RingHom.ext_rat (algebraMap ℚ A) (Rat.castHom A)] at hh
    exact hh
  have hnat (n : ℕ) : w (n:A)^r ≤ n := by simpa using (hq n).trans_le (hn n)
  let v := rescale w r hr hnat
  have hv : Usual v := by
    rcases hb' with e|⟨p,e⟩
    · exact Or.inl fun q => (hq q).trans (e q)
    exact Or.inr ⟨p,fun q => (hq q).trans (e q)⟩
  have he : w.IsEquiv v := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mpr ⟨r,hr,rfl⟩
  exact ⟨v,⟨hv,he⟩,fun t ht => normalized_unique ((normalized_iff _).mpr ht.1)
    ((normalized_iff _).mpr hv) (ht.2.symm.trans he)⟩
#print axioms unique_representative
end AV
