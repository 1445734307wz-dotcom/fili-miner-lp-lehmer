-- Adapted from mlgraham/lean-eval-dimitrov-submission 661e66a9, Apache 2.0, see docs/LICENSE-Dimitrov.txt.
-- Merged selected modules and adapted to Lean 4.37.
import Mathlib
set_option maxHeartbeats 1400000

-- HoloLog.lean
section


/-!
# A holomorphic logarithm on a ball

Mathlib has primitives on a disc (`DifferentiableOn.isExactOn_ball`, Morera) but no holomorphic
logarithm. This file supplies it:

> a non-vanishing holomorphic function on a ball is `exp h` for a holomorphic `h`.

The proof is the classical one: `h` is a primitive of `g′/g`, and `g·e^{−h}` has zero derivative on
a convex set, hence is a non-zero constant, which is itself an exponential.

This is the ingredient that makes the *argument* of a non-vanishing factor single-valued — the
second half of the argument principle, and the reason such a factor contributes `0` to the winding.
-/

open Set Metric Complex

namespace LeanEval.HoloLog

/-- **A non-vanishing holomorphic function on a ball has a holomorphic logarithm.** -/
theorem exists_log_on_ball {c : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball c r)) (hgne : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ ∀ z ∈ ball c r, g z = Complex.exp (h z) := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨0, differentiableOn_const 0, fun z hz => ?_⟩
    rw [ball_eq_empty.mpr hr] at hz
    exact absurd hz (notMem_empty z)
  -- the logarithmic derivative is holomorphic
  have hderiv : DifferentiableOn ℂ (deriv g) (ball c r) :=
    ((hg.analyticOnNhd isOpen_ball).deriv).differentiableOn
  have hquot : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c r) :=
    hderiv.div hg hgne
  obtain ⟨H, hH⟩ := hquot.isExactOn_ball
  -- `g·e^{−H}` has zero derivative
  set u : ℂ → ℂ := fun z => g z * Complex.exp (-H z) with hu
  have hud : ∀ z ∈ ball c r, HasDerivAt u 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hHz : HasDerivAt H (deriv g z / g z) z := hH z hz
    have hexp : HasDerivAt (fun w => Complex.exp (-H w))
        (Complex.exp (-H z) * -(deriv g z / g z)) z := (hHz.neg).cexp
    have hprod := hgz.mul hexp
    have hgz0 : g z ≠ 0 := hgne z hz
    have hzero : deriv g z * Complex.exp (-H z)
        + g z * (Complex.exp (-H z) * -(deriv g z / g z)) = 0 := by
      field_simp
      try ring
    rw [hzero] at hprod
    exact hprod
  -- hence constant
  have hconst : ∀ z ∈ ball c r, u z = u c := by
    intro z hz
    have hdiff : DifferentiableOn ℂ u (ball c r) := fun w hw =>
      (hud w hw).differentiableAt.differentiableWithinAt
    have hfd : ∀ w ∈ ball c r, fderivWithin ℂ u (ball c r) w = 0 := by
      intro w hw
      rw [(hud w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_ball.uniqueDiffOn w hw)]
      ext v
      simp
    exact (convex_ball c r).is_const_of_fderivWithin_eq_zero hdiff hfd hz (mem_ball_self hr)
  have hune : u c ≠ 0 := mul_ne_zero (hgne c (mem_ball_self hr)) (Complex.exp_ne_zero _)
  refine ⟨fun z => H z + Complex.log (u c), ?_, fun z hz => ?_⟩
  · exact DifferentiableOn.add (fun w hw => (hH w hw).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _)
  · have h1 : g z * Complex.exp (-H z) = u c := hconst z hz
    rw [Complex.exp_add, Complex.exp_log hune, ← h1,
      show Complex.exp (H z) * (g z * Complex.exp (-H z))
        = g z * (Complex.exp (H z) * Complex.exp (-H z)) from by ring, ← Complex.exp_add]
    simp

end LeanEval.HoloLog

end

-- HoloRoot.lean
section



/-!
# A holomorphic square root on a simply connected domain

Mathlib's `Complex.exists_continuousOn_pow_eq` produces a **continuous** `n`-th root of a
non-vanishing continuous function on a simply connected open set. Dimitrov's series is the square
root of a polynomial that does not vanish on the inverted complement of the hedgehog, and the
Hankel argument needs that root to be **holomorphic**.

The upgrade is local: on a ball, `HoloLog.exists_log_on_ball` gives a holomorphic root `r`, and the
continuous root `s` satisfies `(s/r)² = 1`, so `s/r` is a continuous map into `{±1}` on a connected
set — hence constant. So `s = ±r` near every point, and `s` is holomorphic.
-/

open Set Metric Complex
open scoped Topology

namespace LeanEval.HoloRoot

/-- A continuous function whose square is `1` is constant on a preconnected open set. -/
theorem eq_of_sq_eq_one {u : ℂ → ℂ} {B : Set ℂ} (hBo : IsOpen B) (hBc : IsPreconnected B)
    (hu : ContinuousOn u B) (hsq : ∀ z ∈ B, u z ^ 2 = 1) {z₀ z₁ : ℂ} (h0 : z₀ ∈ B) (h1 : z₁ ∈ B) :
    u z₁ = u z₀ := by
  have hvals : ∀ z ∈ B, u z = 1 ∨ u z = -1 := by
    intro z hz
    have h := hsq z hz
    have hfac : (u z - 1) * (u z + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with hx | hx
    · exact Or.inl (by linear_combination hx)
    · exact Or.inr (by linear_combination hx)
  have key : ∀ a b : ℂ, a ∈ B → b ∈ B → u a = 1 → u b = -1 → False := by
    intro a b ha hb hua hub
    set V₁ : Set ℂ := B ∩ u ⁻¹' (ball (1 : ℂ) 1) with hV₁
    set V₂ : Set ℂ := B ∩ u ⁻¹' (ball (-1 : ℂ) 1) with hV₂
    have hV₁o : IsOpen V₁ := hu.isOpen_inter_preimage hBo isOpen_ball
    have hV₂o : IsOpen V₂ := hu.isOpen_inter_preimage hBo isOpen_ball
    have hcov : B ⊆ V₁ ∪ V₂ := by
      intro z hz
      rcases hvals z hz with h | h
      · exact Or.inl ⟨hz, by simp [mem_preimage, h]⟩
      · exact Or.inr ⟨hz, by simp [mem_preimage, h]⟩
    have hne₁ : (B ∩ V₁).Nonempty := ⟨a, ha, ha, by simp [mem_preimage, hua]⟩
    have hne₂ : (B ∩ V₂).Nonempty := ⟨b, hb, hb, by simp [mem_preimage, hub]⟩
    obtain ⟨z, -, hz₁, hz₂⟩ := hBc V₁ V₂ hV₁o hV₂o hcov hne₁ hne₂
    have hd₁ : ‖u z - 1‖ < 1 := by
      have := hz₁.2
      simpa [mem_preimage, mem_ball, Complex.dist_eq] using this
    have hd₂ : ‖u z + 1‖ < 1 := by
      have := hz₂.2
      simpa [mem_preimage, mem_ball, Complex.dist_eq, sub_neg_eq_add] using this
    have : (2 : ℝ) < 2 := by
      calc (2 : ℝ) = ‖(u z + 1) - (u z - 1)‖ := by
            rw [show (u z + 1) - (u z - 1) = 2 by ring]
            simp
        _ ≤ ‖u z + 1‖ + ‖u z - 1‖ := norm_sub_le _ _
        _ < 1 + 1 := by linarith
        _ = 2 := by norm_num
    linarith
  rcases hvals z₀ h0 with a | a <;> rcases hvals z₁ h1 with b | b
  · rw [a, b]
  · exact absurd (key z₀ z₁ h0 h1 a b) not_false
  · exact absurd (key z₁ z₀ h1 h0 b a) not_false
  · rw [a, b]

/-- **A holomorphic square root on a simply connected domain.** -/
theorem exists_holo_sqrt {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U, f z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ ∀ z ∈ U, s z ^ 2 = f z := by
  obtain ⟨s, hsc, hspow⟩ := Complex.exists_continuousOn_pow_eq hUc hUo hf.continuousOn
    (by
      rintro ⟨z, hz, hz0⟩
      exact hne z hz hz0) (n := 2) two_ne_zero
  refine ⟨s, fun z₀ hz₀ => ?_, fun z hz => hspow z⟩
  -- a ball around `z₀` inside `U`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  have hfB : DifferentiableOn ℂ f (ball z₀ ε) := hf.mono hball
  have hneB : ∀ z ∈ ball z₀ ε, f z ≠ 0 := fun z hz => hne z (hball hz)
  obtain ⟨h, hhd, hhf⟩ := LeanEval.HoloLog.exists_log_on_ball hfB hneB
  set r : ℂ → ℂ := fun z => Complex.exp (h z / 2) with hr
  have hrd : DifferentiableOn ℂ r (ball z₀ ε) := fun z hz =>
    ((hhd z hz).div_const 2).cexp
  have hrsq : ∀ z ∈ ball z₀ ε, r z ^ 2 = f z := by
    intro z hz
    rw [hr, ← Complex.exp_nat_mul, hhf z hz]
    congr 1
    push_cast
    ring
  have hrne : ∀ z ∈ ball z₀ ε, r z ≠ 0 := fun z _ => Complex.exp_ne_zero _
  -- the ratio is a continuous square root of `1`
  set u : ℂ → ℂ := fun z => s z / r z with hu
  have huc : ContinuousOn u (ball z₀ ε) :=
    (hsc.mono hball).div (hrd.continuousOn) hrne
  have husq : ∀ z ∈ ball z₀ ε, u z ^ 2 = 1 := by
    intro z hz
    rw [hu, div_pow, hspow z, ← hrsq z hz]
    exact div_self (pow_ne_zero 2 (hrne z hz))
  have hconst : ∀ z ∈ ball z₀ ε, u z = u z₀ := fun z hz =>
    eq_of_sq_eq_one isOpen_ball (convex_ball z₀ ε).isPreconnected huc husq
      (mem_ball_self hε) hz
  -- so `s = u(z₀)·r` near `z₀`
  have hseq : ∀ z ∈ ball z₀ ε, s z = u z₀ * r z := by
    intro z hz
    have hcz := hconst z hz
    have hrz : r z ≠ 0 := hrne z hz
    rw [← hcz]
    show s z = s z / r z * r z
    field_simp
  have hsd : DifferentiableOn ℂ s (ball z₀ ε) := by
    refine DifferentiableOn.congr (f := fun z => u z₀ * r z) ?_ hseq
    exact (differentiableOn_const _).mul hrd
  exact ((hsd z₀ (mem_ball_self hε)).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hε))).differentiableWithinAt

end LeanEval.HoloRoot

end

-- TaylorRemainder.lean
section


/-!
# The Taylor remainder, globally on the domain

`ResidueTransfer.residue_transfer` reads the `k`-th Taylor coefficient off a circle, and what it
consumes is a representation

  `H ω = (∑_{m ≤ k} aₘ ωᵐ) + ω^{k+1}·R ω`  with `R` holomorphic on **all** of `U`.

That is not just a local Taylor expansion: the remainder has to be holomorphic where the contour
lives. Iterating `dslope` — the difference quotient with its removable singularity already filled in
— gives exactly that, because `dslope` of a function holomorphic on `U` is holomorphic on `U`.
-/

open Set Metric Complex
open scoped Topology

namespace LeanEval.TaylorRemainder

/-- One step: `H ω = H 0 + ω · dslope H 0 ω`, with `dslope H 0` holomorphic on `U`. -/
theorem step {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) :
    DifferentiableOn ℂ (dslope H 0) U ∧ ∀ ω, H ω = H 0 + ω * dslope H 0 ω := by
  refine ⟨(Complex.differentiableOn_dslope hU).mpr hH, fun ω => ?_⟩
  have h := sub_smul_dslope H 0 ω
  rw [sub_zero, smul_eq_mul] at h
  linear_combination -h

/-- **The Taylor remainder representation.** -/
theorem exists_taylor_remainder {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) (k : ℕ) :
    ∃ (a : ℕ → ℂ) (R : ℂ → ℂ), DifferentiableOn ℂ R U ∧
      ∀ ω, H ω = (∑ m ∈ Finset.range (k + 1), a m * ω ^ m) + ω ^ (k + 1) * R ω := by
  classical
  induction k with
  | zero =>
      obtain ⟨hd, heq⟩ := step hU hH
      refine ⟨fun _ => H 0, dslope H 0, hd, fun ω => ?_⟩
      rw [heq ω]
      simp
  | succ k ih =>
      obtain ⟨a, R, hRd, hHR⟩ := ih
      obtain ⟨hd, heq⟩ := step hU hRd
      refine ⟨fun m => if m = k + 1 then R 0 else a m, dslope R 0, hd, fun ω => ?_⟩
      rw [hHR ω, heq ω,
        Finset.sum_range_succ (f := fun m => (if m = k + 1 then R 0 else a m) * ω ^ m)]
      have hsum : ∑ m ∈ Finset.range (k + 1), (if m = k + 1 then R 0 else a m) * ω ^ m
          = ∑ m ∈ Finset.range (k + 1), a m * ω ^ m :=
        Finset.sum_congr rfl fun m hm => by
          rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hm))]
      rw [hsum, if_pos rfl]
      ring

/-! ### A single coefficient sequence

`exists_taylor_remainder` produces a fresh `a` for each `k`. The Hankel argument needs **one**
sequence, so iterate `dslope` explicitly.
-/

/-- The iterated difference quotient. -/
noncomputable def rem (H : ℂ → ℂ) : ℕ → (ℂ → ℂ)
  | 0 => H
  | (n + 1) => dslope (rem H n) 0

/-- The Taylor coefficients, as values of the iterated difference quotient at the origin. -/
noncomputable def coeff (H : ℂ → ℂ) (n : ℕ) : ℂ := rem H n 0

theorem differentiableOn_rem {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H U) : ∀ n, DifferentiableOn ℂ (rem H n) U := by
  intro n
  induction n with
  | zero => exact hH
  | succ n ih => exact (Complex.differentiableOn_dslope hU).mpr ih

/-- **The Taylor representation with a single coefficient sequence.** -/
theorem taylor_rem {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H U) (k : ℕ) (ω : ℂ) :
    H ω = (∑ m ∈ Finset.range (k + 1), coeff H m * ω ^ m) + ω ^ (k + 1) * rem H (k + 1) ω := by
  induction k with
  | zero =>
      have h := sub_smul_dslope (rem H 0) 0 ω
      rw [sub_zero, smul_eq_mul] at h
      rw [show rem H 0 = H from rfl] at h
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
      show H ω = H 0 * ω ^ 0 + ω ^ 1 * dslope H 0 ω
      rw [pow_zero, pow_one, mul_one]
      linear_combination -h
  | succ k ih =>
      have h := sub_smul_dslope (rem H (k + 1)) 0 ω
      rw [sub_zero, smul_eq_mul] at h
      have hstep : rem H (k + 1) ω = coeff H (k + 1) + ω * rem H (k + 1 + 1) ω := by
        show rem H (k + 1) ω = rem H (k + 1) 0 + ω * dslope (rem H (k + 1)) 0 ω
        linear_combination -h
      rw [ih, hstep]
      conv_rhs => rw [Finset.sum_range_succ]
      ring

/-! ### Uniqueness of the representation

The representation determines the coefficients, which is what identifies the Taylor coefficients of
the analytic square root with the coefficients of the formal one.
-/

theorem rem_succ (H : ℂ → ℂ) (m : ℕ) : rem H (m + 1) = rem (dslope H 0) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show rem H (m + 1 + 1) = dslope (rem H (m + 1)) 0 from rfl, ih]; rfl

theorem coeff_succ (H : ℂ → ℂ) (m : ℕ) : coeff H (m + 1) = coeff (dslope H 0) m := by
  rw [coeff, coeff, rem_succ]

/-- Two continuous functions agreeing off the origin agree at the origin. -/
theorem eq_at_zero_of_eventuallyEq {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (heq : ∀ᶠ ω in 𝓝[≠] (0 : ℂ), f ω = g ω) : f 0 = g 0 := by
  have h1 : Filter.Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (f 0)) := hf.continuousWithinAt.tendsto
  have h2 : Filter.Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) := hg.continuousWithinAt.tendsto
  exact tendsto_nhds_unique (h1.congr' heq) h2

/-- **The representation determines the coefficients.** -/
theorem coeff_of_repr {U : Set ℂ} (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H U) {a : ℕ → ℂ} {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R U) {k : ℕ}
    (hrepr : ∀ ω ∈ U, H ω = (∑ m ∈ Finset.range (k + 1), a m * ω ^ m) + ω ^ (k + 1) * R ω) :
    ∀ m ≤ k, coeff H m = a m := by
  have hUnhds : U ∈ 𝓝 (0 : ℂ) := hUo.mem_nhds h0
  induction k generalizing H R a with
  | zero =>
      intro m hm
      interval_cases m
      have h := hrepr 0 h0
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one] at h
      show H 0 = a 0
      simpa using h
  | succ k ih =>
      have hH0 : H 0 = a 0 := by
        have h := hrepr 0 h0
        rw [Finset.sum_eq_single 0 (fun m _ hm => by rw [zero_pow hm, mul_zero])
          (fun hm => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hm)] at h
        simpa using h
      -- the difference quotient satisfies the representation one degree lower
      set S : ℂ → ℂ := fun ω => (∑ m ∈ Finset.range (k + 1), a (m + 1) * ω ^ m)
        + ω ^ (k + 1) * R ω with hS
      have hds : ∀ ω ∈ U, ω ≠ 0 → dslope H 0 ω = S ω := by
        intro ω hω hne
        have h := hrepr ω hω
        have hsum : (∑ m ∈ Finset.range (k + 1), a (m + 1) * ω ^ (m + 1))
            = ω * ∑ m ∈ Finset.range (k + 1), a (m + 1) * ω ^ m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
        have hsplit : H ω - H 0 = ω * S ω := by
          rw [h, hH0, Finset.sum_range_succ']
          simp only [pow_zero, mul_one]
          rw [hsum, hS]
          ring
        rw [dslope_of_ne _ hne, slope_def_field, sub_zero, hsplit]
        field_simp
      -- both sides are continuous at the origin
      have hHd : DifferentiableOn ℂ (dslope H 0) U :=
        (Complex.differentiableOn_dslope hUnhds).mpr hH
      have hSd : DifferentiableOn ℂ S U := by
        rw [hS]
        refine DifferentiableOn.add ?_ ?_
        · exact DifferentiableOn.fun_sum fun m _ =>
            (differentiableOn_const _).mul ((differentiableOn_id).pow _)
        · exact ((differentiableOn_id).pow _).mul hR
      have hzero : dslope H 0 0 = S 0 := by
        refine eq_at_zero_of_eventuallyEq
          (((hHd 0 h0).differentiableAt hUnhds).continuousAt)
          (((hSd 0 h0).differentiableAt hUnhds).continuousAt) ?_
        filter_upwards [self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ),
          mem_nhdsWithin_of_mem_nhds hUnhds] with ω hω hωU
        exact hds ω hωU hω
      have hall : ∀ ω ∈ U, dslope H 0 ω
          = (∑ m ∈ Finset.range (k + 1), a (m + 1) * ω ^ m) + ω ^ (k + 1) * R ω := by
        intro ω hω
        rcases eq_or_ne ω 0 with rfl | hne
        · exact hzero
        · exact hds ω hω hne
      have hcoeff := ih hHd hR hall
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · show H 0 = a 0
        exact hH0
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [coeff_succ]
        exact hcoeff m' (by omega)

end LeanEval.TaylorRemainder

end

-- AnalyticFormal.lean
section



/-!
# The analytic square root has the formal coefficients

Dimitrov's series is a **formal** square root `t ∈ ℤ⟦X⟧` of a polynomial `Q`; `HoloRoot` supplies an
**analytic** square root `S` on the inverted complement. The Hankel argument needs the Taylor
coefficients of `S` to be the coefficients of `t` — that is what makes them integers.

The comparison is local and elementary. With `G` the degree-`k` truncation of `t`,

  `Q − G² ` has vanishing coefficients up to `k` (the formal identity `t² = Q`), so `X^{k+1} ∣ Q − G²`,

and near the origin `S + G ≠ 0` (its value there is `2`), so

  `S − G = ω^{k+1}·P/(S + G)`

with the right-hand factor holomorphic on a small ball. `TaylorRemainder.coeff_of_repr` then reads
the coefficients off — and `coeff_of_repr` only needs *some* neighbourhood of the origin, which is
why the possible zeros of `S + G` further out do no harm.
-/

open Polynomial PowerSeries Set Metric
open scoped Topology

namespace LeanEval.AnalyticFormal

/-- `X^{k+1}` divides `Q − (trunc (k+1) t)²` when `t² = Q`. -/
theorem X_pow_dvd_sub_sq {Q : ℂ[X]} {t : PowerSeries ℂ} (htQ : t ^ 2 = (Q : PowerSeries ℂ))
    (k : ℕ) : (Polynomial.X : ℂ[X]) ^ (k + 1) ∣ (Q - (PowerSeries.trunc (k + 1) t) ^ 2) := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub, sub_eq_zero]
  have hQ : Q.coeff m = PowerSeries.coeff m (t ^ 2) := by
    rw [htQ, Polynomial.coeff_coe]
  rw [hQ, sq, sq, PowerSeries.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hmem := List.Nat.mem_antidiagonal.mp hij
  have h1 : ij.1 < k + 1 := by omega
  have h2 : ij.2 < k + 1 := by omega
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos h1, if_pos h2]
  

/-- **The Taylor coefficients of the analytic square root are the formal ones.** -/
theorem coeff_eq_of_sq {U : Set ℂ} (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U) {S : ℂ → ℂ}
    (hS : DifferentiableOn ℂ S U) (hS0 : S 0 = 1) {Q : ℂ[X]}
    (hSQ : ∀ ω ∈ U, S ω ^ 2 = Q.eval ω) {t : PowerSeries ℂ}
    (ht0 : PowerSeries.constantCoeff t = 1) (htQ : t ^ 2 = (Q : PowerSeries ℂ)) (k : ℕ) :
    LeanEval.TaylorRemainder.coeff S k = PowerSeries.coeff k t := by
  classical
  set G : ℂ[X] := PowerSeries.trunc (k + 1) t with hG
  obtain ⟨P, hP⟩ := X_pow_dvd_sub_sq htQ k
  -- near the origin `S + G ≠ 0`
  have hG0 : G.eval 0 = 1 := by
    rw [hG, ← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc, if_pos (by omega)]
    simpa using ht0
  have hcont : ContinuousOn (fun ω => S ω + G.eval ω) U :=
    hS.continuousOn.add (Polynomial.continuous_aeval G).continuousOn
  have hne0 : S 0 + G.eval 0 = 2 := by rw [hS0, hG0]; norm_num
  have hopen : ∃ ε > 0, ball (0 : ℂ) ε ⊆ U ∧ ∀ ω ∈ ball (0 : ℂ) ε, S ω + G.eval ω ≠ 0 := by
    have hcontAt : ContinuousAt (fun ω => S ω + G.eval ω) 0 :=
      ((hS 0 h0).differentiableAt (hUo.mem_nhds h0)).continuousAt.add
        (Polynomial.continuous_aeval G).continuousAt
    have hev : ∀ᶠ ω in 𝓝 (0 : ℂ), S ω + G.eval ω ≠ 0 := by
      have := hcontAt.eventually_ne (by rw [hne0]; norm_num : (S 0 + G.eval 0) ≠ 0)
      exact this
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hev.and (hUo.mem_nhds h0))
    exact ⟨ε₁, hε₁, fun ω hω => (hball₁ hω).2, fun ω hω => (hball₁ hω).1⟩
  obtain ⟨ε, hε, hsub, hnz⟩ := hopen
  set B : Set ℂ := ball (0 : ℂ) ε with hB
  -- the representation on `B`
  set R : ℂ → ℂ := fun ω => P.eval ω / (S ω + G.eval ω) with hR
  have hrepr : ∀ ω ∈ B, S ω
      = (∑ m ∈ Finset.range (k + 1), (PowerSeries.coeff m t) * ω ^ m) + ω ^ (k + 1) * R ω := by
    intro ω hω
    have hQω : S ω ^ 2 = Q.eval ω := hSQ ω (hsub hω)
    have hPω : Q.eval ω - (G.eval ω) ^ 2 = ω ^ (k + 1) * P.eval ω := by
      have := congrArg (fun q => Polynomial.eval ω q) hP
      simpa using this
    have hfac : (S ω - G.eval ω) * (S ω + G.eval ω) = ω ^ (k + 1) * P.eval ω := by
      have : S ω ^ 2 - (G.eval ω) ^ 2 = ω ^ (k + 1) * P.eval ω := by
        rw [hQω]; exact hPω
      linear_combination this
    have hsum : G.eval ω = ∑ m ∈ Finset.range (k + 1), (PowerSeries.coeff m t) * ω ^ m := by
      rw [hG, Polynomial.eval_eq_sum_range' (n := k + 1) ?_]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.mp hm)]
      · exact PowerSeries.natDegree_trunc_lt t k
    have hne : S ω + G.eval ω ≠ 0 := hnz ω hω
    have key : ω ^ (k + 1) * (P.eval ω / (S ω + G.eval ω)) = S ω - G.eval ω := by
      rw [mul_div_assoc', ← hfac]
      field_simp
    rw [← hsum, hR, key]
    ring
  -- read off the coefficients
  have hSd : DifferentiableOn ℂ S B := hS.mono hsub
  have hRd : DifferentiableOn ℂ R B := by
    refine DifferentiableOn.div ?_ ?_ (fun ω hω => hnz ω hω)
    · exact (Polynomial.differentiable_aeval P).differentiableOn
    · exact hSd.add (Polynomial.differentiable_aeval G).differentiableOn
  exact LeanEval.TaylorRemainder.coeff_of_repr isOpen_ball (mem_ball_self hε) hSd hRd hrepr k
    (le_refl k)

end LeanEval.AnalyticFormal

end

-- TransfiniteDiameter.lean
section


/-!
# Transfinite diameter, combinatorially, and the Fekete polynomial bound

Mathlib has no notion of transfinite diameter or logarithmic capacity. This file builds the part
that approximation arguments actually consume, using **only** compactness and a maximality
argument — no potential theory, no equilibrium measure, no conformal maps.

For a compact `K ⊆ ℂ` we set

* `vdm a` — the Vandermonde-type product `∏_{i<j} ‖a i - a j‖` of a tuple;
* `fekete K n` — its maximum over `n`-tuples drawn from `K` (attained, by compactness).

The payoff is `exists_monic_mul_fekete_le`: from a maximising `n`-tuple one reads off a **monic**
polynomial of degree `n` whose sup-norm on `K` is controlled by `fekete K (n+1) / fekete K n`.
This is exactly the input an arithmetic-algebraization theorem of Pólya–Bertrandias type needs,
and it is obtained without defining capacity at all.
-/

open Finset Polynomial

namespace LeanEval.TransfiniteDiameter

/-- The Vandermonde-type product `∏_{j < i} ‖a i - a j‖`, written with an `if` so that the
`Fin.snoc` split below is a pair of `Fin.prod_univ_castSucc` rewrites. -/
noncomputable def vdm {n : ℕ} (a : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if j < i then ‖a i - a j‖ else 1

/-- Ordered index pairs `(i, j)` with `j < i`. -/
def lowerPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.2 < p.1

@[simp] theorem mem_lowerPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ lowerPairs n ↔ p.2 < p.1 := by simp [lowerPairs]

/-- `vdm` as a single product over ordered pairs. -/
theorem vdm_eq_prod {n : ℕ} (a : Fin n → ℂ) :
    vdm a = ∏ p ∈ lowerPairs n, ‖a p.1 - a p.2‖ := by
  rw [lowerPairs, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  rfl

theorem vdm_nonneg {n : ℕ} (a : Fin n → ℂ) : 0 ≤ vdm a :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by
    split_ifs
    · exact norm_nonneg _
    · exact zero_le_one

/-- A configuration of distinct points has strictly positive Vandermonde product. -/
theorem vdm_pos {n : ℕ} {a : Fin n → ℂ} (ha : Function.Injective a) : 0 < vdm a := by
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  split_ifs with hji
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => absurd (ha h) (ne_of_gt hji))
  · exact zero_lt_one

/-- Tuples with every entry in `K`. -/
def tuples (K : Set ℂ) (n : ℕ) : Set (Fin n → ℂ) := Set.pi Set.univ fun _ => K

theorem isCompact_tuples {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    IsCompact (tuples K n) :=
  isCompact_univ_pi fun _ => hK

theorem tuples_nonempty {K : Set ℂ} (hK : K.Nonempty) (n : ℕ) : (tuples K n).Nonempty := by
  obtain ⟨z, hz⟩ := hK
  exact ⟨fun _ => z, fun i _ => hz⟩

theorem continuous_vdm {n : ℕ} : Continuous (vdm (n := n)) := by
  unfold vdm
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  split_ifs
  · exact ((continuous_apply i).sub (continuous_apply j)).norm
  · exact continuous_const

/-- A maximising tuple exists: `K^n` is compact and `vdm` is continuous. -/
theorem exists_isMaxOn_vdm {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    ∃ a ∈ tuples K n, IsMaxOn vdm (tuples K n) a :=
  (isCompact_tuples hK n).exists_isMaxOn (tuples_nonempty hne n) continuous_vdm.continuousOn

/-- **The Fekete quantity**: the largest Vandermonde product of an `n`-tuple from `K`. -/
noncomputable def fekete (K : Set ℂ) (n : ℕ) : ℝ := sSup (vdm '' tuples K n)

theorem le_fekete {K : Set ℂ} (hK : IsCompact K) {n : ℕ} {a : Fin n → ℂ}
    (ha : a ∈ tuples K n) : vdm a ≤ fekete K n := by
  exact le_csSup ((isCompact_tuples hK n).image continuous_vdm).bddAbove ⟨a, ha, rfl⟩

theorem fekete_nonneg {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    0 ≤ fekete K n := by
  obtain ⟨a, ha⟩ := tuples_nonempty hne n
  exact (vdm_nonneg a).trans (le_fekete hK ha)

/-- Hence `fekete` is positive as soon as `K` carries `n` distinct points. -/
theorem fekete_pos {K : Set ℂ} (hK : IsCompact K) {n : ℕ} {a : Fin n → ℂ}
    (ha : Function.Injective a) (hmem : ∀ i, a i ∈ K) : 0 < fekete K n :=
  lt_of_lt_of_le (vdm_pos ha) (le_fekete hK fun i _ => hmem i)

/-- At a maximiser, `fekete` is attained. -/
theorem fekete_le_vdm {K : Set ℂ} {n : ℕ} {a : Fin n → ℂ}
    (ha : a ∈ tuples K n) (hmax : IsMaxOn vdm (tuples K n) a) : fekete K n ≤ vdm a := by
  refine csSup_le ⟨vdm a, a, ha, rfl⟩ ?_
  rintro y ⟨b, hb, rfl⟩
  exact hmax hb

/-- Appending a point multiplies the Vandermonde product by the distances to the new point. -/
theorem vdm_snoc {n : ℕ} (a : Fin n → ℂ) (z : ℂ) :
    vdm (Fin.snoc a z) = vdm a * ∏ j : Fin n, ‖z - a j‖ := by
  unfold vdm
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_castSucc]
    have hlast : ¬ (Fin.last n < i.castSucc) := by
      simp [not_lt, (Fin.castSucc_lt_last i).le]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_castSucc_iff, hlast, if_false,
      mul_one]
  · rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, lt_irrefl, if_false, mul_one]
    exact Finset.prod_congr rfl fun j _ => by simp [Fin.castSucc_lt_last j]

/-- **`vdm` is the modulus of the Vandermonde determinant.** This connects the combinatorial
object the Fekete theory is built on to Mathlib's determinant API, and is what any argument passing
through row or column operations needs. -/
theorem vdm_eq_norm_det_vandermonde {n : ℕ} (a : Fin n → ℂ) :
    vdm a = ‖(Matrix.vandermonde a).det‖ := by
  rw [Matrix.det_vandermonde, vdm_eq_prod]
  simp only [norm_prod]
  rw [Finset.prod_sigma' Finset.univ (fun i : Fin n => Finset.Ioi i)
    (fun i j => ‖a j - a i‖)]
  refine Finset.prod_nbij (i := fun p : Fin n × Fin n => (⟨p.2, p.1⟩ : Σ _ : Fin n, Fin n))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_lowerPairs] at hp
    simp [Finset.mem_sigma, Finset.mem_Ioi, hp]
  · intro p _ q _ h
    have h1 := congrArg Sigma.fst h
    have h2 : p.1 = q.1 := by
      simpa using congrArg (fun x : Σ _ : Fin n, Fin n => x.2) h
    exact Prod.ext h2 (by simpa using h1)
  · rintro ⟨i, j⟩ hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
      true_and] at hq
    exact ⟨(j, i), by simpa [mem_lowerPairs] using hq, rfl⟩
  · intro p _
    rfl

/-- **Replacing the last Vandermonde column by a monic polynomial's values leaves the determinant
unchanged.** This is the column operation at the heart of the `d ≤ τ` direction: `p` monic of
degree `n` means its top coefficient is `1`, and every lower-order term is a multiple of a column
already present. -/
theorem det_vandermonde_updateCol_eval {n : ℕ} (a : Fin (n + 1) → ℂ) {p : ℂ[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = n) :
    ((Matrix.vandermonde a).updateCol (Fin.last n) (fun k => p.eval (a k))).det
      = (Matrix.vandermonde a).det := by
  have hcol : (fun k => p.eval (a k))
      = fun k => ∑ i : Fin (n + 1), p.coeff i • (Matrix.vandermonde a) k i := by
    funext k
    have hlt : p.natDegree < n + 1 := by omega
    rw [Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
    simp [Matrix.vandermonde, smul_eq_mul]
  rw [hcol, Matrix.det_updateCol_sum]
  have : p.coeff ((Fin.last n : Fin (n + 1)) : ℕ) = 1 := by
    simpa [hdeg] using hmon.coeff_natDegree
  rw [this, one_smul]

/-- The minors of a Vandermonde matrix along its last column are the Vandermonde matrices of the
deleted tuples. -/
theorem vandermonde_submatrix_last {n : ℕ} (a : Fin (n + 1) → ℂ) (i : Fin (n + 1))
    (col : Fin (n + 1) → ℂ) :
    (((Matrix.vandermonde a).updateCol (Fin.last n) col).submatrix i.succAbove
      (Fin.last n).succAbove) = Matrix.vandermonde (fun k : Fin n => a (i.succAbove k)) := by
  ext k l
  have hne : (Fin.last n).succAbove l ≠ Fin.last n := Fin.succAbove_ne _ _
  simp [Matrix.submatrix, Matrix.updateCol_ne hne, Matrix.vandermonde,
    Fin.succAbove_last]

/-- Delete the `k`-th entry of an `(n+1)`-tuple. -/
def delete {n : ℕ} (a : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : Fin n → ℂ := a ∘ k.succAbove

theorem delete_mem_tuples {K : Set ℂ} {n : ℕ} {a : Fin (n + 1) → ℂ}
    (ha : a ∈ tuples K (n + 1)) (k : Fin (n + 1)) : delete a k ∈ tuples K n :=
  fun i _ => ha _ (Set.mem_univ _)

/-- The Vandermonde product of a deleted tuple is the product over the pairs avoiding `k`. -/
theorem vdm_delete {n : ℕ} (a : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    vdm (delete a k) =
      ∏ p ∈ (lowerPairs (n + 1)).filter (fun p => p.1 ≠ k ∧ p.2 ≠ k), ‖a p.1 - a p.2‖ := by
  rw [vdm_eq_prod]
  refine Finset.prod_nbij (fun p => (k.succAbove p.1, k.succAbove p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_lowerPairs] at hp
    simp only [Finset.mem_filter, mem_lowerPairs]
    exact ⟨Fin.succAbove_lt_succAbove_iff.mpr hp, k.succAbove_ne p.1, k.succAbove_ne p.2⟩
  · intro p _ q _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (k.succAbove_right_injective h1) (k.succAbove_right_injective h2)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowerPairs] at hq
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hq.2.1
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hq.2.2
    refine ⟨(i, j), ?_, ?_⟩
    · simp only [Finset.mem_coe, mem_lowerPairs]
      rw [← Fin.succAbove_lt_succAbove_iff (p := k), hi, hj]
      exact hq.1
    · exact Prod.ext hi hj
  · intro p _
    rfl

/-- **The deletion identity.** Every ordered pair survives exactly `n - 1` of the `n + 1`
deletions, so the product of the deleted Vandermonde products is a power of the original. -/
theorem prod_vdm_delete {n : ℕ} (a : Fin (n + 1) → ℂ) :
    ∏ k : Fin (n + 1), vdm (delete a k) = vdm a ^ (n - 1) := by
  simp only [vdm_delete]
  rw [Finset.prod_comm' (t' := lowerPairs (n + 1))
    (s' := fun p => Finset.univ.filter fun k => p.1 ≠ k ∧ p.2 ≠ k)
    (by intro k p; simp only [Finset.mem_univ, Finset.mem_filter, true_and]; tauto)]
  rw [vdm_eq_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Finset.prod_const]
  congr 1
  simp only [mem_lowerPairs] at hp
  have hne : p.2 ≠ p.1 := hp.ne
  have hset : (Finset.univ.filter fun k : Fin (n + 1) => p.1 ≠ k ∧ p.2 ≠ k)
      = (Finset.univ.erase p.1).erase p.2 := by
    ext k
    constructor
    · intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact Finset.mem_erase.mpr
        ⟨Ne.symm h.2, Finset.mem_erase.mpr ⟨Ne.symm h.1, Finset.mem_univ _⟩⟩
    · intro h
      obtain ⟨h2, h1'⟩ := Finset.mem_erase.mp h
      obtain ⟨h1, -⟩ := Finset.mem_erase.mp h1'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Ne.symm h1, Ne.symm h2⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- **The Fekete polynomial bound.** From a maximising `n`-tuple one reads off a monic polynomial
of degree `n` whose values on `K` are controlled by consecutive Fekete quantities. Stated
multiplicatively so that it holds unconditionally, including when `fekete K n = 0`. -/
theorem exists_monic_mul_fekete_le {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧
      ∀ z ∈ K, ‖p.eval z‖ * fekete K n ≤ fekete K (n + 1) := by
  obtain ⟨a, ha, hmax⟩ := exists_isMaxOn_vdm hK hne n
  refine ⟨∏ i : Fin n, (X - C (a i)), monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _, ?_, ?_⟩
  · rw [natDegree_prod _ _ fun i _ => X_sub_C_ne_zero (a i)]
    simp
  · intro z hz
    have hsnoc : Fin.snoc a z ∈ tuples K (n + 1) := by
      intro i _
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa [Fin.snoc_castSucc] using ha j (Set.mem_univ j)
      · simpa [Fin.snoc_last] using hz
    have h1 : vdm (Fin.snoc a z) ≤ fekete K (n + 1) := le_fekete hK hsnoc
    rw [vdm_snoc] at h1
    have h2 : ‖(∏ i : Fin n, (X - C (a i))).eval z‖ = ∏ j : Fin n, ‖z - a j‖ := by
      rw [eval_prod, norm_prod]
      exact Finset.prod_congr rfl fun j _ => by simp
    rw [h2]
    have hnn : (0:ℝ) ≤ ∏ j : Fin n, ‖z - a j‖ :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    calc (∏ j : Fin n, ‖z - a j‖) * fekete K n
        ≤ (∏ j : Fin n, ‖z - a j‖) * vdm a :=
          mul_le_mul_of_nonneg_left (fekete_le_vdm ha hmax) hnn
      _ = vdm a * ∏ j : Fin n, ‖z - a j‖ := mul_comm _ _
      _ ≤ fekete K (n + 1) := h1

/-- **Monotonicity of the transfinite diameter, in integral form.** This is the classical
`d_{n+1} ≤ d_n` with all roots cleared: raising to the powers `n - 1` and `n + 1` makes both sides
the same power of `d`, so no `rpow` is needed. -/
theorem fekete_pow_le_pow {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    fekete K (n + 1) ^ (n - 1) ≤ fekete K n ^ (n + 1) := by
  obtain ⟨a, ha, hmax⟩ := exists_isMaxOn_vdm hK hne (n + 1)
  have hfek : fekete K (n + 1) = vdm a :=
    le_antisymm (fekete_le_vdm ha hmax) (le_fekete hK ha)
  rw [hfek, ← prod_vdm_delete a]
  calc ∏ k : Fin (n + 1), vdm (delete a k)
      ≤ ∏ _k : Fin (n + 1), fekete K n :=
        Finset.prod_le_prod₀ (fun k _ => vdm_nonneg _)
          (fun k _ => le_fekete hK (delete_mem_tuples ha k))
    _ = fekete K n ^ (n + 1) := by simp

/-- Combining the Fekete polynomial bound with monotonicity: the `n`-th Fekete polynomial is
controlled by `fekete K (n+1)` alone, with the `n`-th quantity eliminated. Still rpow-free. -/
theorem exists_monic_pow_mul_le {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧
      ∀ z ∈ K, ‖p.eval z‖ ^ (n + 1) * fekete K (n + 1) ^ (n - 1)
        ≤ fekete K (n + 1) ^ (n + 1) := by
  obtain ⟨p, hmon, hdeg, hbd⟩ := exists_monic_mul_fekete_le hK hne n
  refine ⟨p, hmon, hdeg, fun z hz => ?_⟩
  have hfn : (0:ℝ) ≤ fekete K n := fekete_nonneg hK hne n
  have hpz : (0:ℝ) ≤ ‖p.eval z‖ := norm_nonneg _
  have step1 : (‖p.eval z‖ * fekete K n) ^ (n + 1) ≤ fekete K (n + 1) ^ (n + 1) :=
    pow_le_pow_left₀ (mul_nonneg hpz hfn) (hbd z hz) _
  rw [mul_pow] at step1
  exact le_trans (mul_le_mul_of_nonneg_left (fekete_pow_le_pow hK hne n) (pow_nonneg hpz _)) step1

/-- **The deliverable for arithmetic algebraization.** If `fekete K (n+1) ^ 2 ≤ ρ ^ (n(n+1))` —
i.e. the transfinite diameter of `K` is at most `ρ` at that stage — then `K` carries a monic
polynomial of degree `n` bounded by `ρ ^ n`.

This is exactly the hypothesis a Pólya–Bertrandias rationality theorem consumes, obtained with no
capacity theory, no equilibrium measure and no conformal map. -/
theorem exists_monic_le_pow {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (n : ℕ) (hpos : 0 < fekete K (n + 1))
    (hfek : fekete K (n + 1) ^ 2 ≤ ρ ^ (n * (n + 1))) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ ∀ z ∈ K, ‖p.eval z‖ ≤ ρ ^ n := by
  obtain ⟨p, hmon, hdeg, hbd⟩ := exists_monic_pow_mul_le hK hne n
  refine ⟨p, hmon, hdeg, fun z hz => ?_⟩
  have key : ‖p.eval z‖ ^ (n + 1) ≤ ρ ^ (n * (n + 1)) := by
    have h := hbd z hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h2 : fekete K (0 + 1) ^ 2 ≤ 1 := by simpa using hfek
      have hf1 : fekete K (0 + 1) ≤ 1 := by
        nlinarith [h2, hpos, sq_nonneg (fekete K (0 + 1) - 1)]
      have h3 : ‖eval z p‖ ≤ fekete K (0 + 1) := by simpa using h
      simpa using h3.trans hf1
    · have hrhs : fekete K (n + 1) ^ (n + 1)
          = fekete K (n + 1) ^ 2 * fekete K (n + 1) ^ (n - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hrhs] at h
      exact (le_of_mul_le_mul_right h (pow_pos hpos (n - 1))).trans hfek
  have hpow : (ρ ^ n) ^ (n + 1) = ρ ^ (n * (n + 1)) := by rw [← pow_mul]
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (pow_nonneg hρ n) (by rw [hpow]; exact key)

/-- **The `d ≤ τ` direction.** A monic polynomial of degree `n` bounded by `M` on `K` forces the
Fekete quantities to grow slowly: `δ_{n+1} ≤ (n+1) M δ_n`. Together with `exists_monic_le_pow`
(which is the `τ ≤ d` direction) this makes the transfinite diameter and the Chebyshev constant the
same number — neither of which Mathlib has. -/
theorem fekete_succ_le {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) {n : ℕ}
    {p : ℂ[X]} (hmon : p.Monic) (hdeg : p.natDegree = n) {M : ℝ}
    (hM : ∀ z ∈ K, ‖p.eval z‖ ≤ M) :
    fekete K (n + 1) ≤ ((n : ℝ) + 1) * M * fekete K n := by
  have hbound : ∀ a ∈ tuples K (n + 1), vdm a ≤ ((n : ℝ) + 1) * M * fekete K n := by
    intro a ha
    have hmem : ∀ i, a i ∈ K := fun i => ha i (Set.mem_univ i)
    -- the determinant is unchanged by the column replacement
    rw [vdm_eq_norm_det_vandermonde, ← det_vandermonde_updateCol_eval a hmon hdeg,
      Matrix.det_succ_column _ (Fin.last n)]
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ i : Fin (n + 1),
        ‖(-1 : ℂ) ^ ((i : ℕ) + ((Fin.last n : Fin (n + 1)) : ℕ))
            * ((Matrix.vandermonde a).updateCol (Fin.last n) (fun k => p.eval (a k))) i
                (Fin.last n)
            * (((Matrix.vandermonde a).updateCol (Fin.last n)
                (fun k => p.eval (a k))).submatrix i.succAbove (Fin.last n).succAbove).det‖
          ≤ M * fekete K n := by
      intro i
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Matrix.updateCol_self, vandermonde_submatrix_last]
      refine mul_le_mul (hM (a i) (hmem i)) ?_ (norm_nonneg _) ?_
      · rw [← vdm_eq_norm_det_vandermonde]
        exact le_fekete hK fun k _ => hmem _
      · exact le_trans (norm_nonneg _) (hM (a i) (hmem i))
    refine le_trans (Finset.sum_le_sum fun i _ => hterm i) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  refine csSup_le ?_ ?_
  · obtain ⟨a, ha⟩ := tuples_nonempty hne (n + 1)
    exact ⟨vdm a, a, ha, rfl⟩
  · rintro y ⟨a, ha, rfl⟩
    exact hbound a ha

end LeanEval.TransfiniteDiameter

end

-- Hedgehog.lean
section



/-!
# Hedgehogs

The set Dimitrov's argument runs on is a **hedgehog**: a finite union of straight segments from the
origin,

  `K(b₁, …, b_N) = ⋃ⱼ [0, bⱼ]`.

Several later phases need its basic topology — compactness (for the Fekete quantities and for
tightness of the empirical measures), connectedness and `0 ∈ K` (for the complement to be simply
connected), and a diameter bound (for the `diam ≤ 1` normalisation the logarithmic kernel assumes).
None of it is deep; all of it is needed, and it is cheaper to have it once than to rebuild it in
each phase.
-/

open Set Metric

namespace LeanEval.Hedgehog

/-- The hedgehog with spikes reaching `b j`. -/
noncomputable def hedgehog {ι : Type*} (b : ι → ℂ) : Set ℂ := ⋃ j, segment ℝ 0 (b j)

@[simp] theorem mem_hedgehog {ι : Type*} {b : ι → ℂ} {z : ℂ} :
    z ∈ hedgehog b ↔ ∃ j, z ∈ segment ℝ 0 (b j) := by
  simp [hedgehog]

theorem zero_mem_hedgehog {ι : Type*} [Nonempty ι] (b : ι → ℂ) : (0 : ℂ) ∈ hedgehog b := by
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  exact mem_hedgehog.mpr ⟨j, left_mem_segment ℝ 0 _⟩

theorem hedgehog_nonempty {ι : Type*} [Nonempty ι] (b : ι → ℂ) : (hedgehog b).Nonempty :=
  ⟨0, zero_mem_hedgehog b⟩

theorem isCompact_hedgehog {ι : Type*} [Finite ι] (b : ι → ℂ) : IsCompact (hedgehog b) := by
  have : Fintype ι := Fintype.ofFinite ι
  refine isCompact_iUnion fun j => ?_
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- Every spike contains the origin, so a hedgehog is connected. -/
theorem isConnected_hedgehog {ι : Type*} [Nonempty ι] (b : ι → ℂ) : IsConnected (hedgehog b) := by
  refine ⟨hedgehog_nonempty b, ?_⟩
  refine isPreconnected_iUnion ⟨0, ?_⟩ fun j => (convex_segment (0 : ℂ) (b j)).isPreconnected
  simp only [Set.mem_iInter]
  exact fun j => left_mem_segment ℝ 0 _

/-- Points of a hedgehog are bounded by the longest spike. -/
theorem norm_le_of_mem_hedgehog {ι : Type*} {b : ι → ℂ} {z : ℂ} (hz : z ∈ hedgehog b)
    {r : ℝ} (hr : ∀ j, ‖b j‖ ≤ r) : ‖z‖ ≤ r := by
  obtain ⟨j, hj⟩ := mem_hedgehog.mp hz
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hj
  have hs' : s • (0 : ℂ) + t • b j = t • b j := by simp
  rw [hs', norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  calc t * ‖b j‖ ≤ 1 * ‖b j‖ := by
        refine mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = ‖b j‖ := one_mul _
    _ ≤ r := hr j

/-- The `diam ≤ 1` normalisation used by the logarithmic kernel: spikes of length at most `1/2`
give mutual distances at most `1`. -/
theorem dist_le_one_of_mem {ι : Type*} {b : ι → ℂ} (hb : ∀ j, ‖b j‖ ≤ 1 / 2)
    {z w : ℂ} (hz : z ∈ hedgehog b) (hw : w ∈ hedgehog b) : ‖z - w‖ ≤ 1 := by
  have h1 := norm_le_of_mem_hedgehog hz hb
  have h2 := norm_le_of_mem_hedgehog hw hb
  calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
    _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
    _ = 1 := by norm_num

/-! ### The complement

`ExteriorEscape.exists_annulus_norm_le` requires `frontier V ⊆ K` for the region `V` the exterior
map lands in. For a hedgehog this is immediate from closedness, and worth recording once. -/

theorem isClosed_hedgehog {ι : Type*} [Finite ι] (b : ι → ℂ) : IsClosed (hedgehog b) :=
  (isCompact_hedgehog b).isClosed

theorem isOpen_compl_hedgehog {ι : Type*} [Finite ι] (b : ι → ℂ) : IsOpen (hedgehog b)ᶜ :=
  (isClosed_hedgehog b).isOpen_compl

/-- The frontier of the complement lands back in the hedgehog — the hypothesis the boundary-escape
argument consumes. -/
theorem frontier_compl_subset {ι : Type*} [Finite ι] (b : ι → ℂ) :
    frontier (hedgehog b)ᶜ ⊆ hedgehog b := by
  rw [frontier_compl]
  exact (isClosed_hedgehog b).frontier_subset

/-! ### The approximation machinery, specialised to hedgehogs

Everything `TransfiniteDiameter` needs — compactness and non-emptiness — a hedgehog has, so the
polynomial bound that discharges the arithmetic-algebraization hypothesis specialises directly. -/

open LeanEval.TransfiniteDiameter Polynomial

/-- **A hedgehog with a non-degenerate spike carries arbitrarily many distinct points**, so its
Fekete quantities are strictly positive. This discharges the positivity hypothesis that
`exists_monic_le_pow` carries. -/
theorem fekete_hedgehog_pos {ι : Type*} [Finite ι] {b : ι → ℂ} {j : ι} (hj : b j ≠ 0) (n : ℕ) :
    0 < fekete (hedgehog b) n := by
  refine fekete_pos (isCompact_hedgehog b)
    (a := fun i : Fin n => (((i : ℕ) : ℝ) / (n : ℝ)) • b j) ?_ ?_
  · intro i i' h
    simp only at h
    have hsub : ((((i : ℕ) : ℝ) / (n : ℝ)) - (((i' : ℕ) : ℝ) / (n : ℝ))) • b j = 0 := by
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp hsub with hz | hz
    · have hn : (n : ℝ) ≠ 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact absurd i.isLt (by simp)
        · exact_mod_cast ne_of_gt hpos
      have : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := by
        field_simp at hz
        linarith [hz]
      exact Fin.ext (by exact_mod_cast this)
    · exact absurd hz hj
  · intro i
    refine mem_hedgehog.mpr ⟨j, ?_⟩
    have hn : (0 : ℝ) < (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact absurd i.isLt (by simp)
      · exact_mod_cast hpos
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / (n : ℝ) := by positivity
    have h1 : ((i : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn]
      exact_mod_cast le_of_lt i.isLt
    exact ⟨1 - ((i : ℕ) : ℝ) / (n : ℝ), ((i : ℕ) : ℝ) / (n : ℝ), by linarith, h0, by ring, by simp⟩

/-- **Monic polynomials small on a hedgehog**, from a bound on its Fekete quantity. This is the
hypothesis a Pólya–Bertrandias rationality theorem consumes, stated for the set Dimitrov's argument
actually runs on. -/
theorem exists_monic_le_pow_hedgehog {ι : Type*} [Finite ι] [Nonempty ι] {b : ι → ℂ} {j : ι}
    (hj : b j ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ)
    (hfek : fekete (hedgehog b) (n + 1) ^ 2 ≤ ρ ^ (n * (n + 1))) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ ∀ z ∈ hedgehog b, ‖p.eval z‖ ≤ ρ ^ n :=
  exists_monic_le_pow (isCompact_hedgehog b) (hedgehog_nonempty b) hρ n
    (fekete_hedgehog_pos hj (n + 1)) hfek

end LeanEval.Hedgehog

end

-- InvertedComplement.lean
section



/-!
# The inverted complement of a hedgehog is star-convex

To apply the Riemann mapping theorem one needs a **simply connected** domain. The complement
`ℂ ∖ K` of a hedgehog is not simply connected — a loop around `K` does not contract — so the
argument is run on the sphere, i.e. on the image of the complement under `z ↦ z⁻¹`, with `0`
standing for `∞`.

I had recorded this as blocked on planar topology, since Mathlib has no Jordan curve theorem and no
"complement of a compact connected set is simply connected". **That was wrong.** Because every
spike of a hedgehog emanates from the origin, its inverted complement is

  `{0} ∪ {w ≠ 0 : w⁻¹ ∉ K}`,

and this set is **star-convex about `0`**: shrinking `w` towards the origin only pushes `w⁻¹`
further out along its own ray, and a hedgehog is closed under shrinking towards `0`. Mathlib then
supplies `StarConvex.contractibleSpace` and `SimplyConnectedSpace.ofContractible`.

No planar topology is needed; the geometry of the hedgehog does the work.
-/

open Set LeanEval.Hedgehog

namespace LeanEval.InvertedComplement

variable {ι : Type*} {b : ι → ℂ}

/-- The image of the complement of a hedgehog under `z ↦ z⁻¹`, with `0` for the point at infinity. -/
def invCompl (b : ι → ℂ) : Set ℂ := {w : ℂ | w = 0 ∨ w⁻¹ ∉ hedgehog b}

@[simp] theorem zero_mem_invCompl : (0 : ℂ) ∈ invCompl b := Or.inl rfl

theorem invCompl_nonempty : (invCompl b).Nonempty := ⟨0, zero_mem_invCompl⟩

/-- A hedgehog is closed under shrinking towards the origin. -/
theorem smul_mem_hedgehog {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : z ∈ hedgehog b) : (t : ℂ) * z ∈ hedgehog b := by
  obtain ⟨j, s, u, hs, hu, hsu, hzz⟩ := mem_hedgehog.mp hz
  refine mem_hedgehog.mpr ⟨j, 1 - t * u, t * u, by nlinarith, by positivity, by ring, ?_⟩
  rw [← hzz]
  simp only [smul_zero, zero_add, Complex.real_smul]
  push_cast
  ring

/-- **The key geometric fact.** The inverted complement is star-convex about the origin. -/
theorem starConvex_invCompl : StarConvex ℝ 0 (invCompl b) := by
  intro y hy s t hs ht hst
  simp only [smul_zero, zero_add]
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using zero_mem_invCompl
  rcases hy with rfl | hy
  · simpa using zero_mem_invCompl
  -- `t • y` is non-zero, and its inverse is `y⁻¹` pushed further out along its own ray.
  by_cases hy0 : y = 0
  · simp [hy0]
  refine Or.inr fun hmem => hy ?_
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hinv : ((t : ℝ) • y)⁻¹ = ((t : ℂ))⁻¹ * y⁻¹ := by
    rw [Complex.real_smul, mul_inv]
  rw [hinv] at hmem
  -- shrink by `t ≤ 1` to land back inside the hedgehog
  have ht1 : t ≤ 1 := by linarith
  have := smul_mem_hedgehog (t := t) ht ht1 hmem
  rwa [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast ne_of_gt htpos), one_mul] at this

/-- Hence it is contractible, hence simply connected — which is what the holomorphic square root
of `PolyaSeries` needs. -/
theorem contractibleSpace_invCompl : ContractibleSpace (invCompl b) :=
  starConvex_invCompl.contractibleSpace invCompl_nonempty

theorem simplyConnectedSpace_invCompl : SimplyConnectedSpace (invCompl b) :=
  haveI := contractibleSpace_invCompl (b := b)
  SimplyConnectedSpace.ofContractible _

theorem isSimplyConnected_invCompl : IsSimplyConnected (invCompl b) :=
  simplyConnectedSpace_invCompl

/-! ### Openness -/

variable [Finite ι]

theorem isOpen_invCompl (b : ι → ℂ) (M : ℝ) (hM : 0 < M) (hb : ∀ j, ‖b j‖ ≤ M) :
    IsOpen (invCompl b) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · -- near `0` the inverse is large, and the hedgehog is bounded
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity : (0:ℝ) < M⁻¹)) ?_
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · exact zero_mem_invCompl
    refine Or.inr fun hmem => ?_
    have hlt : ‖v‖ < M⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hbig : M < ‖v⁻¹‖ := by
      rw [norm_inv]
      rw [lt_inv_comm₀ hM (by positivity)]
      exact hlt
    exact absurd (norm_le_of_mem_hedgehog hmem hb) (not_le.mpr hbig)
  · -- away from `0` invert a neighbourhood of `w⁻¹` missing the (closed) hedgehog
    have hnot : w⁻¹ ∉ hedgehog b := hw.resolve_left hw0
    have hopen : IsOpen (hedgehog b)ᶜ := isOpen_compl_hedgehog b
    have hcont : ContinuousAt (fun z : ℂ => z⁻¹) w := continuousAt_inv₀ hw0
    have := hcont (hopen.mem_nhds hnot)
    refine Filter.mem_of_superset this ?_
    intro v hv
    exact Or.inr hv

end LeanEval.InvertedComplement

end

-- PolyaSeries.lean
section





/-!
# The analytic continuation of Dimitrov's series

Everything now meets: `√(P₂P₄)` is an integer power series (`AlphaSeries`), the polynomial it is the
square root of does not vanish on the inverted complement of the hedgehog (its roots invert into the
spikes), the inverted complement is open and simply connected (`InvertedComplement`), so `HoloRoot`
supplies a holomorphic square root there, and `AnalyticFormal` says its Taylor coefficients are the
integer coefficients of the formal series.

That is exactly the input the Pólya/Hankel argument consumes: an analytic function on the inverted
complement whose Taylor coefficients at the origin are integers.
-/

open Polynomial PowerSeries Set Metric
open scoped Topology

namespace LeanEval.PolyaSeries

open LeanEval.Hedgehog LeanEval.InvertedComplement

variable {ι : Type*} [Finite ι] {b : ι → ℂ}

/-- **The analytic continuation, with integer Taylor coefficients.** -/
theorem exists_analytic_sqrt {M : ℝ} (hM : 0 < M) (hb : ∀ j, ‖b j‖ ≤ M)
    {Qz : ℤ[X]} (hQ0 : Qz.coeff 0 = 1)
    (hQne : ∀ w ∈ invCompl b, (Qz.map (Int.castRingHom ℂ)).eval w ≠ 0)
    {g : ℤ⟦X⟧} (hg0 : constantCoeff g = 1) (hg2 : g ^ 2 = (Qz : ℤ⟦X⟧)) :
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (invCompl b) ∧ S 0 = 1 ∧
      (∀ w ∈ invCompl b, S w ^ 2 = (Qz.map (Int.castRingHom ℂ)).eval w) ∧
      ∀ k, LeanEval.TaylorRemainder.coeff S k = ((PowerSeries.coeff k g : ℤ) : ℂ) := by
  classical
  set U : Set ℂ := invCompl b with hU
  set Q : ℂ[X] := Qz.map (Int.castRingHom ℂ) with hQ
  have hUo : IsOpen U := isOpen_invCompl b M hM hb
  have hUc : IsSimplyConnected U := isSimplyConnected_invCompl
  have h0U : (0 : ℂ) ∈ U := zero_mem_invCompl
  have hQd : DifferentiableOn ℂ (fun w => Q.eval w) U :=
    (Polynomial.differentiable_aeval Q).differentiableOn
  obtain ⟨S₀, hS₀d, hS₀sq⟩ := LeanEval.HoloRoot.exists_holo_sqrt hUo hUc hQd hQne
  -- normalise the value at the origin
  have hQ0' : Q.eval 0 = 1 := by
    rw [hQ, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hQ0]
    simp
  have hS₀0 : S₀ 0 ^ 2 = 1 := by rw [hS₀sq 0 h0U, hQ0']
  have hpm : S₀ 0 = 1 ∨ S₀ 0 = -1 := by
    have hfac : (S₀ 0 - 1) * (S₀ 0 + 1) = 0 := by linear_combination hS₀0
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  set S : ℂ → ℂ := if S₀ 0 = 1 then S₀ else fun w => -S₀ w with hS
  have hSd : DifferentiableOn ℂ S U := by
    rw [hS]
    split_ifs
    · exact hS₀d
    · exact hS₀d.neg
  have hSsq : ∀ w ∈ U, S w ^ 2 = Q.eval w := by
    intro w hw
    rw [hS]
    split_ifs
    · exact hS₀sq w hw
    · simpa using hS₀sq w hw
  have hS0 : S 0 = 1 := by
    rw [hS]
    split_ifs with h
    · exact h
    · rcases hpm with h1 | h1
      · exact absurd h1 h
      · simp [h1]
  -- the formal series, over `ℂ`
  set t : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) g with ht
  have ht0 : constantCoeff t = 1 := by
    rw [ht, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hg0]
    simp
  have htQ : t ^ 2 = (Q : PowerSeries ℂ) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hg2
    rw [map_pow] at h
    rw [ht, h, hQ, Polynomial.polynomial_map_coe]
  refine ⟨S, hSd, hS0, hSsq, fun k => ?_⟩
  have := LeanEval.AnalyticFormal.coeff_eq_of_sq hUo h0U hSd hS0 hSsq ht0 htQ k
  rw [this, ht, PowerSeries.coeff_map]
  simp

end LeanEval.PolyaSeries

end

-- FaberSum.lean
section


/-!
# The Faber sum collapses

The Faber estimate rests on one exact algebraic identity: the `n+1` coefficient integrands, weighted
by powers of `z`, sum to a **closed form** with a single simple factor `z·g(w) − 1` in the
denominator. That closed form splits into a piece whose integrand is analytic on the whole disc
(hence integrates to zero) and a piece carrying the factor `w^{−n−1}`, which is where the `r^{−n}`
in the final bound comes from.

This file is the identity, stated pointwise in `ℂ` with no analysis in it. Writing `Gw` for
`G w`, `gpw` for `g' w` and `v = z·w·Gw = z·g(w)`:

  `∑_{j≤n} (gpw/Gw)·(z·Gw)^j · w^{−(n−j+1)} = (gpw/Gw)·w^{−(n+1)}·(v^{n+1} − 1)/(v − 1)`.
-/

open Finset

namespace LeanEval.FaberSum

/-- Splitting a power against the top power: for `j ≤ n`, `w^j / w^{n+1} = 1 / w^{n−j+1}`. -/
theorem pow_mul_inv_pow (w : ℂ) (hw : w ≠ 0) {n j : ℕ} (hj : j ≤ n) :
    w ^ j * (w ^ (n + 1))⁻¹ = (w ^ (n - j + 1))⁻¹ := by
  have h : w ^ (n - j + 1) * w ^ j = w ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [← h, mul_inv]
  field_simp

/-- **The Faber sum, in closed form.** -/
theorem sum_faber (n : ℕ) {z w Gw gpw : ℂ} (hw : w ≠ 0) (hG : Gw ≠ 0)
    (hv : z * (w * Gw) ≠ 1) :
    ∑ j ∈ range (n + 1), gpw / Gw * (z * Gw) ^ j * (w ^ (n - j + 1))⁻¹
      = gpw / Gw * (w ^ (n + 1))⁻¹
          * ((z * (w * Gw)) ^ (n + 1) - 1) / (z * (w * Gw) - 1) := by
  have hv1 : z * (w * Gw) - 1 ≠ 0 := sub_ne_zero.mpr hv
  have hstep : ∀ j ∈ range (n + 1),
      gpw / Gw * (z * Gw) ^ j * (w ^ (n - j + 1))⁻¹
        = gpw / Gw * (w ^ (n + 1))⁻¹ * (z * (w * Gw)) ^ j := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← pow_mul_inv_pow w hw hjn]
    have hsplit : (z * (w * Gw)) ^ j = (z * Gw) ^ j * w ^ j := by ring
    rw [hsplit]
    ring
  rw [sum_congr rfl hstep, ← mul_sum, geom_sum_eq hv (n + 1)]
  field_simp

/-- The closed form, split into the piece that will integrate to zero and the piece that carries
`w^{−n−1}`. -/
theorem faber_split (n : ℕ) {z w Gw gpw : ℂ} (hw : w ≠ 0) (hG : Gw ≠ 0)
    (hv : z * (w * Gw) ≠ 1) :
    ∑ j ∈ range (n + 1), gpw / Gw * (z * Gw) ^ j * (w ^ (n - j + 1))⁻¹
      = z ^ (n + 1) * (gpw * Gw ^ n) / (z * (w * Gw) - 1)
        - gpw / Gw * (w ^ (n + 1))⁻¹ / (z * (w * Gw) - 1) := by
  have hv1 : z * (w * Gw) - 1 ≠ 0 := sub_ne_zero.mpr hv
  rw [sum_faber n hw hG hv]
  have hpow : (z * (w * Gw)) ^ (n + 1) = z ^ (n + 1) * w ^ (n + 1) * Gw ^ (n + 1) := by ring
  rw [hpow]
  field_simp
  ring

end LeanEval.FaberSum

end

-- Faber.lean
section



/-!
# Faber coefficients on the disc

`FaberSum` supplies the exact algebraic collapse of the Faber sum. This file puts it under a circle
integral: the coefficients are defined as Cauchy integrals on `|w| = r` inside the unit disc, and
the collapsed sum has one piece whose integrand is analytic on the closed disc — so Cauchy's theorem
kills it — leaving a single integral carrying `w^{−n−1}`.

Nothing here mentions the outer map: the whole construction lives on the disc, in terms of `g` (the
inverse Riemann map) and `G` with `g w = w · G w` and `G` zero-free. That is what makes it a matter
of `circleIntegral` and Cauchy's theorem rather than Laurent series or Lagrange inversion.
-/

open Set Metric Complex Finset
open scoped Real Topology

namespace LeanEval.Faber

/-- `g'·G^{j−1}`, written without a negative power. -/
noncomputable def fint (g G : ℂ → ℂ) (j : ℕ) : ℂ → ℂ := fun w => deriv g w / G w * G w ^ j

/-- The `j`-th Faber coefficient, read on the circle of radius `r`. -/
noncomputable def coeff (g G : ℂ → ℂ) (n j : ℕ) (r : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ • ∮ w in C(0, r), fint g G j w * (w ^ (n - j + 1))⁻¹

/-- The data the construction needs, all of it on the disc side. -/
structure Setup (g G : ℂ → ℂ) : Prop where
  gd : DifferentiableOn ℂ g (ball 0 1)
  Gd : DifferentiableOn ℂ G (ball 0 1)
  Gne : ∀ w ∈ ball (0 : ℂ) 1, G w ≠ 0
  gG : ∀ w, g w = w * G w

variable {g G : ℂ → ℂ} {r : ℝ}

theorem closedBall_subset (hr1 : r < 1) (hr : 0 ≤ r) :
    closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := by
  intro w hw
  simp only [mem_closedBall, dist_zero_right] at hw
  simp only [mem_ball, dist_zero_right]
  linarith

theorem differentiableOn_derivG (hs : Setup g G) :
    DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) := hs.gd.deriv isOpen_ball

theorem differentiableOn_fint (hs : Setup g G) (j : ℕ) :
    DifferentiableOn ℂ (fint g G j) (ball (0 : ℂ) 1) :=
  ((differentiableOn_derivG hs).div hs.Gd hs.Gne).mul (hs.Gd.pow j)

/-- `g'(0) = G 0`, from `g w = w · G w`. -/
theorem deriv_zero (hs : Setup g G) : deriv g 0 = G 0 := by
  have hG0 : DifferentiableAt ℂ G 0 :=
    hs.Gd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h : HasDerivAt (fun w : ℂ => w * G w) (1 * G 0 + 0 * deriv G 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul hG0.hasDerivAt
  have h2 : HasDerivAt g (1 * G 0 + 0 * deriv G 0) 0 := by
    simpa only [← hs.gG] using h
  simpa using h2.deriv

/-- **The top coefficient is `G(0)^n`** — this is what makes the Faber polynomial monic after
dividing, and `‖G 0‖⁻¹` is the conformal radius. -/
theorem coeff_top (hs : Setup g G) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    coeff g G n n r = G 0 ^ n := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset hr1 hr.le
  have hd : DifferentiableOn ℂ (fint g G n) (closedBall (0 : ℂ) r) :=
    (differentiableOn_fint hs n).mono hsub
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hcf := hd.circleIntegral_sub_inv_smul h0
  have hcongr : (∮ w in C((0 : ℂ), r), fint g G n w * (w ^ (n - n + 1))⁻¹)
      = ∮ w in C((0 : ℂ), r), (w - 0)⁻¹ • fint g G n w := by
    refine circleIntegral.integral_congr hr.le fun w _ => ?_
    simp [smul_eq_mul, mul_comm]
  rw [coeff, hcongr, hcf]
  have hG0 : G 0 ≠ 0 := hs.Gne 0 (mem_ball_self one_pos)
  rw [smul_smul]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Complex.ext_iff, Real.pi_ne_zero]
  rw [inv_mul_cancel₀ h2pi, one_smul, fint, deriv_zero hs, div_self hG0, one_mul]

/-! ### The sum identity

Weighting the coefficients by powers of `z` and summing collapses, by `FaberSum.faber_split`, into
two integrals. The first has an integrand that is analytic on the closed disc — `z·g w ≠ 1` because
`1/z` is never in the range of `g` — so Cauchy's theorem kills it.
-/

theorem sphere_subset (hr1 : r < 1) (hr : 0 ≤ r) :
    sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
  (sphere_subset_closedBall).trans (closedBall_subset hr1 hr)

theorem ne_zero_of_mem_sphere (hr : 0 < r) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) r) : w ≠ 0 := by
  simp only [mem_sphere, dist_zero_right] at hw
  intro h
  rw [h, norm_zero] at hw
  exact absurd hw.symm (ne_of_gt hr)

/-- The integrand that Cauchy's theorem kills. -/
noncomputable def killed (g G : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ → ℂ :=
  fun w => z ^ (n + 1) * (deriv g w * G w ^ n) / (z * g w - 1)

/-- The integrand that survives. -/
noncomputable def survivor (g G : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ → ℂ :=
  fun w => fint g G 0 w * (w ^ (n + 1))⁻¹ / (z * g w - 1)

theorem differentiableOn_killed (hs : Setup g G) (n : ℕ) {z : ℂ}
    (hz : ∀ w ∈ ball (0 : ℂ) 1, z * g w - 1 ≠ 0) :
    DifferentiableOn ℂ (killed g G n z) (ball (0 : ℂ) 1) := by
  refine DifferentiableOn.div ?_ ?_ hz
  · exact ((differentiableOn_derivG hs).mul (hs.Gd.pow n)).const_mul _
  · exact (hs.gd.const_mul z).sub (differentiableOn_const _)

theorem circleIntegral_killed_eq_zero (hs : Setup g G) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) {z : ℂ}
    (hz : ∀ w ∈ ball (0 : ℂ) 1, z * g w - 1 ≠ 0) :
    (∮ w in C((0 : ℂ), r), killed g G n z w) = 0 :=
  DiffContOnCl.circleIntegral_eq_zero hr.le
    ((differentiableOn_killed hs n hz).diffContOnCl_ball (closedBall_subset hr1 hr.le))

/-- **The Faber sum identity.** -/
theorem sum_coeff_mul_pow (hs : Setup g G) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) {z : ℂ}
    (hz : ∀ w ∈ ball (0 : ℂ) 1, z * g w - 1 ≠ 0) :
    ∑ j ∈ range (n + 1), coeff g G n j r * z ^ j
      = -((2 * Real.pi * Complex.I)⁻¹ • ∮ w in C((0 : ℂ), r), survivor g G n z w) := by
  have hsph := sphere_subset hr1 hr.le
  have hcontFint : ∀ j : ℕ, ContinuousOn (fun w => fint g G j w * (w ^ (n - j + 1))⁻¹)
      (sphere (0 : ℂ) r) := by
    intro j
    refine ((differentiableOn_fint hs j).continuousOn.mono hsph).mul ?_
    refine ContinuousOn.inv₀ (continuousOn_pow _) fun w hw => ?_
    exact pow_ne_zero _ (ne_zero_of_mem_sphere hr hw)
  have hintj : ∀ j ∈ range (n + 1),
      CircleIntegrable (fun w => fint g G j w * (w ^ (n - j + 1))⁻¹ * z ^ j) (0 : ℂ) r :=
    fun j _ => ((hcontFint j).mul continuousOn_const).circleIntegrable hr.le
  -- pull the powers of `z` inside a single integral
  have hstep1 : ∑ j ∈ range (n + 1), coeff g G n j r * z ^ j
      = (2 * Real.pi * Complex.I)⁻¹ •
        ∮ w in C((0 : ℂ), r), ∑ j ∈ range (n + 1), fint g G j w * (w ^ (n - j + 1))⁻¹ * z ^ j := by
    rw [circleIntegral.integral_fun_sum hintj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm : (∮ w in C((0 : ℂ), r), fint g G j w * (w ^ (n - j + 1))⁻¹ * z ^ j)
        = z ^ j * ∮ w in C((0 : ℂ), r), fint g G j w * (w ^ (n - j + 1))⁻¹ := by
      rw [← circleIntegral.integral_const_mul]
      exact circleIntegral.integral_congr hr.le fun w _ => by ring
    rw [hcomm, coeff, smul_eq_mul, smul_eq_mul]
    ring
  -- collapse the sum pointwise on the circle
  have hstep2 : (∮ w in C((0 : ℂ), r), ∑ j ∈ range (n + 1),
        fint g G j w * (w ^ (n - j + 1))⁻¹ * z ^ j)
      = ∮ w in C((0 : ℂ), r), (killed g G n z w - survivor g G n z w) := by
    refine circleIntegral.integral_congr hr.le fun w hw => ?_
    have hw0 : w ≠ 0 := ne_zero_of_mem_sphere hr hw
    have hGw : G w ≠ 0 := hs.Gne w (hsph hw)
    have hv : z * (w * G w) ≠ 1 := by
      have := hz w (hsph hw)
      rw [← hs.gG w]
      exact fun hcon => this (by rw [hcon]; ring)
    have hcongr : ∀ j ∈ range (n + 1),
        fint g G j w * (w ^ (n - j + 1))⁻¹ * z ^ j
          = deriv g w / G w * (z * G w) ^ j * (w ^ (n - j + 1))⁻¹ := by
      intro j _
      simp only [fint, mul_pow]
      ring
    rw [Finset.sum_congr rfl hcongr, LeanEval.FaberSum.faber_split n hw0 hGw hv]
    simp only [killed, survivor, fint, pow_zero, mul_one, hs.gG w]
  rw [hstep1, hstep2]
  have hintK : CircleIntegrable (killed g G n z) (0 : ℂ) r :=
    ((differentiableOn_killed hs n hz).continuousOn.mono hsph).circleIntegrable hr.le
  have hintS : CircleIntegrable (survivor g G n z) (0 : ℂ) r := by
    refine ContinuousOn.circleIntegrable hr.le ?_
    refine ContinuousOn.div ?_ ?_ (fun w hw => hz w (hsph hw))
    · refine ((differentiableOn_fint hs 0).continuousOn.mono hsph).mul ?_
      refine ContinuousOn.inv₀ (continuousOn_pow _) fun w hw => ?_
      exact pow_ne_zero _ (ne_zero_of_mem_sphere hr hw)
    · exact (continuousOn_const.mul (hs.gd.continuousOn.mono hsph)).sub continuousOn_const
  rw [circleIntegral.integral_sub hintK hintS, circleIntegral_killed_eq_zero hs hr hr1 n hz,
    zero_sub, smul_neg]

/-! ### The bound, and the monic polynomial

What survives is a single integral with `w^{−n−1}` in it, so on `|w| = r` the integrand is
`O(r^{−n−1})` and the circle bound contributes one factor of `r`. Dividing by the top coefficient
`G(0)^n` turns the sum into a **monic** polynomial of degree `n` whose sup norm on `K` is at most a
constant times `(‖G 0‖⁻¹ / r)^n` — and `‖G 0‖⁻¹` is the conformal radius.
-/

theorem norm_sum_coeff_le (hs : Setup g G) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) {z : ℂ} {A B : ℝ}
    (hz : ∀ w ∈ ball (0 : ℂ) 1, z * g w - 1 ≠ 0)
    (hA : ∀ w ∈ sphere (0 : ℂ) r, ‖fint g G 0 w‖ ≤ A)
    (hB : ∀ w ∈ sphere (0 : ℂ) r, B ≤ ‖z * g w - 1‖) (hB0 : 0 < B) :
    ‖∑ j ∈ range (n + 1), coeff g G n j r * z ^ j‖ ≤ A / B * (r ^ n)⁻¹ := by
  have hbd : ∀ w ∈ sphere (0 : ℂ) r, ‖survivor g G n z w‖ ≤ A / B * (r ^ (n + 1))⁻¹ := by
    intro w hw
    have hwn : ‖w‖ = r := by simpa using hw
    have hA0 : 0 ≤ A := le_trans (norm_nonneg _) (hA w hw)
    rw [survivor, norm_div, norm_mul, norm_inv, norm_pow, hwn]
    have hnum : ‖fint g G 0 w‖ * (r ^ (n + 1))⁻¹ ≤ A * (r ^ (n + 1))⁻¹ :=
      mul_le_mul_of_nonneg_right (hA w hw) (by positivity)
    calc ‖fint g G 0 w‖ * (r ^ (n + 1))⁻¹ / ‖z * g w - 1‖
        ≤ A * (r ^ (n + 1))⁻¹ / B := by
          have h2 := hB w hw
          have hpos : (0 : ℝ) < ‖z * g w - 1‖ := lt_of_lt_of_le hB0 h2
          rw [div_le_div_iff₀ hpos hB0]
          have h1 := hA w hw
          have h3 : (0 : ℝ) ≤ (r ^ (n + 1))⁻¹ := by positivity
          have hA0 : (0 : ℝ) ≤ A := le_trans (norm_nonneg _) h1
          calc ‖fint g G 0 w‖ * (r ^ (n + 1))⁻¹ * B
              ≤ A * (r ^ (n + 1))⁻¹ * B :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h3) hB0.le
            _ ≤ A * (r ^ (n + 1))⁻¹ * ‖z * g w - 1‖ :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A / B * (r ^ (n + 1))⁻¹ := by ring
  rw [sum_coeff_mul_pow hs hr hr1 n hz, norm_neg]
  refine le_trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hbd) ?_
  rw [pow_succ]
  field_simp
  exact le_rfl

/-- The monic Faber polynomial of degree `n`. -/
noncomputable def faberPoly (g G : ℂ → ℂ) (n : ℕ) (r : ℝ) : Polynomial ℂ :=
  Polynomial.X ^ n +
    ∑ j ∈ range n, Polynomial.C (coeff g G n j r / coeff g G n n r) * Polynomial.X ^ j

theorem degree_tail_lt (g G : ℂ → ℂ) (n : ℕ) (r : ℝ) :
    (∑ j ∈ range n, Polynomial.C (coeff g G n j r / coeff g G n n r) * Polynomial.X ^ j).degree
      < (Polynomial.X ^ n : Polynomial ℂ).degree := by
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (by exact WithBot.bot_lt_coe n)).mpr fun j hj => ?_
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast Finset.mem_range.mp hj

theorem faberPoly_monic (g G : ℂ → ℂ) (n : ℕ) (r : ℝ) : (faberPoly g G n r).Monic :=
  (Polynomial.monic_X_pow n).add_of_left (degree_tail_lt g G n r)

theorem faberPoly_natDegree (g G : ℂ → ℂ) (n : ℕ) (r : ℝ) :
    (faberPoly g G n r).natDegree = n := by
  have hdeg : (faberPoly g G n r).degree = (n : WithBot ℕ) := by
    rw [faberPoly, Polynomial.degree_add_eq_left_of_degree_lt (degree_tail_lt g G n r),
      Polynomial.degree_X_pow]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

theorem faberPoly_eval (hs : Setup g G) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) (z : ℂ) :
    (faberPoly g G n r).eval z
      = (coeff g G n n r)⁻¹ * ∑ j ∈ range (n + 1), coeff g G n j r * z ^ j := by
  have hG0 : G 0 ≠ 0 := hs.Gne 0 (mem_ball_self one_pos)
  have hcn : coeff g G n n r ≠ 0 := by
    rw [coeff_top hs hr hr1 n]; exact pow_ne_zero _ hG0
  rw [faberPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hterm : ∀ j ∈ range n, coeff g G n j r / coeff g G n n r * z ^ j
      = (coeff g G n n r)⁻¹ * (coeff g G n j r * z ^ j) := by
    intro j _
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, inv_mul_cancel_left₀ hcn]
  exact add_comm _ _

/-- **The Faber estimate.** A monic polynomial of degree `n` whose sup norm on the relevant set is
at most a constant times `(‖G 0‖⁻¹ / r)^n`. -/
theorem norm_faberPoly_eval_le (hs : Setup g G) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) {z : ℂ}
    {A B : ℝ} (hz : ∀ w ∈ ball (0 : ℂ) 1, z * g w - 1 ≠ 0)
    (hA : ∀ w ∈ sphere (0 : ℂ) r, ‖fint g G 0 w‖ ≤ A)
    (hB : ∀ w ∈ sphere (0 : ℂ) r, B ≤ ‖z * g w - 1‖) (hB0 : 0 < B) :
    ‖(faberPoly g G n r).eval z‖ ≤ A / B * (‖G 0‖⁻¹ / r) ^ n := by
  have hG0 : G 0 ≠ 0 := hs.Gne 0 (mem_ball_self one_pos)
  rw [faberPoly_eval hs hr hr1 n z, norm_mul, norm_inv, coeff_top hs hr hr1 n, norm_pow]
  have hbound := norm_sum_coeff_le hs hr hr1 n hz hA hB hB0
  have hpos : (0 : ℝ) < ‖G 0‖ ^ n := by positivity
  calc (‖G 0‖ ^ n)⁻¹ * ‖∑ j ∈ range (n + 1), coeff g G n j r * z ^ j‖
      ≤ (‖G 0‖ ^ n)⁻¹ * (A / B * (r ^ n)⁻¹) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = A / B * (‖G 0‖⁻¹ / r) ^ n := by
        rw [div_pow, inv_pow]
        ring

end LeanEval.Faber

end

-- FaberPole.lean
section



/-!
# Faber estimates away from the poles, and the rescaled map

`FaberGeneral` derives the pole condition `z·g(w) ≠ 1` from membership in the compact set, which
confines the estimate to sets whose reciprocals avoid the image of the whole disc. The Pólya
argument needs the polynomials to be small **on a level curve** as well, and a level curve sits
inside that image.

The fix is to rescale: run the Faber construction with `g_ρ(w) = g(ρw)`, whose image is only
`g(ball 0 ρ)`. Then any point whose reciprocal is `g(w'')` with `ρ < ‖w''‖` satisfies the pole
condition, so the estimate covers the compact set *and* the level curves beyond radius `ρ` at once.
The price is the constant: the conformal radius `‖G 0‖⁻¹` becomes `‖G 0‖⁻¹/ρ`, so the decay rate is
`c/(ρr)` instead of `c/r` — still below `1` when `c < 1` and `ρ, r` are close enough to `1`.
-/

open Set Metric Complex Finset
open scoped Topology

namespace LeanEval.FaberPole

open LeanEval.Faber

variable {g G : ℂ → ℂ} {r : ℝ}

/-- **The Faber estimate on any compact set avoiding the poles.** -/
theorem exists_monic_norm_le_of_pole (hs : Setup g G) {Z : Set ℂ} (hZc : IsCompact Z)
    (hZne : Z.Nonempty) (hpole : ∀ z ∈ Z, ∀ w ∈ ball (0 : ℂ) 1, z * g w - 1 ≠ 0)
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ q : Polynomial ℂ, q.Monic ∧ q.natDegree = n ∧
      ∀ z ∈ Z, ‖q.eval z‖ ≤ C * (‖G 0‖⁻¹ / r) ^ n := by
  classical
  have hsph : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := Faber.sphere_subset hr1 hr.le
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    ((Faber.differentiableOn_fint hs 0).continuousOn.mono hsph)
  have hprod : IsCompact (Z ×ˢ sphere (0 : ℂ) r) := hZc.prod (isCompact_sphere (0 : ℂ) r)
  have hrmem : (r : ℂ) ∈ sphere (0 : ℂ) r := by
    simp only [mem_sphere_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  obtain ⟨z₀, hz₀⟩ := hZne
  have hne : (Z ×ˢ sphere (0 : ℂ) r).Nonempty := ⟨(z₀, (r : ℂ)), hz₀, hrmem⟩
  have hcont : ContinuousOn (fun q : ℂ × ℂ => ‖q.1 * g q.2 - 1‖) (Z ×ˢ sphere (0 : ℂ) r) := by
    refine ContinuousOn.norm (ContinuousOn.sub ?_ continuousOn_const)
    exact continuousOn_fst.mul ((hs.gd.continuousOn.mono hsph).comp continuousOn_snd
      fun q hq => hq.2)
  obtain ⟨q, hqmem, hqmin⟩ := hprod.exists_isMinOn hne hcont
  set B : ℝ := ‖q.1 * g q.2 - 1‖ with hB
  have hB0 : 0 < B := by
    rw [hB, norm_pos_iff]
    exact hpole q.1 hqmem.1 q.2 (hsph hqmem.2)
  have hBle : ∀ z ∈ Z, ∀ w ∈ sphere (0 : ℂ) r, B ≤ ‖z * g w - 1‖ := by
    intro z hz w hw
    have bound := hqmin (Set.mk_mem_prod hz hw)
    exact bound
  refine ⟨max (A / B) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun n => ⟨Faber.faberPoly g G n r, Faber.faberPoly_monic g G n r,
      Faber.faberPoly_natDegree g G n r, fun z hz => ?_⟩⟩
  have hnorm := Faber.norm_faberPoly_eval_le hs hr hr1 n (hpole z hz) hA (hBle z hz) hB0
  exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-! ### The rescaled map -/

/-- The map restricted to a smaller disc, reparametrised. -/
noncomputable def gRho (g : ℂ → ℂ) (ρ : ℝ) : ℂ → ℂ := fun w => g ((ρ : ℂ) * w)

/-- Its normalised factor. -/
noncomputable def GRho (G : ℂ → ℂ) (ρ : ℝ) : ℂ → ℂ := fun w => (ρ : ℂ) * G ((ρ : ℂ) * w)

theorem mapsTo_rho {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Set.MapsTo (fun w : ℂ => (ρ : ℂ) * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro w hw
  simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ0] at hw ⊢
  have h1 : ρ * ‖w‖ < ρ * 1 := mul_lt_mul_of_pos_left hw hρ0
  rw [mul_one] at h1
  linarith

theorem setup_rescale (hs : Setup g G) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Setup (gRho g ρ) (GRho G ρ) where
  gd := by
    refine DifferentiableOn.comp hs.gd ?_ (mapsTo_rho hρ0 hρ1)
    exact (differentiable_id.const_mul _).differentiableOn
  Gd := by
    refine DifferentiableOn.const_mul (DifferentiableOn.comp hs.Gd ?_ (mapsTo_rho hρ0 hρ1)) _
    exact (differentiable_id.const_mul _).differentiableOn
  Gne := fun w hw => mul_ne_zero (by exact_mod_cast ne_of_gt hρ0) (hs.Gne _ (mapsTo_rho hρ0 hρ1 hw))
  gG := by
    intro w
    rw [gRho, GRho, hs.gG ((ρ : ℂ) * w)]
    ring

theorem GRho_zero (G : ℂ → ℂ) (ρ : ℝ) : GRho G ρ 0 = (ρ : ℂ) * G 0 := by
  rw [GRho, mul_zero]

end LeanEval.FaberPole

end

-- ResidueTransfer.lean
section



/-!
# The residue is a conformal invariant — and that dissolves the contour blocker

Pólya's determinant entries are residues at the origin of `H(ω)·q(1/ω)/ω`, where `H` is the
generating function of the integer coefficients. Read on a small circle `|ω| = s` the residue is
correct but useless: there `1/ω` is *large*, so `q(1/ω)` is huge and the bound is lost. The bound
needs a contour **hugging** the compact set — a level curve, not a circle — and Mathlib has no
general path integral and no homotopy invariance.

**The way through is to change variables rather than to deform.** Under the inverse Riemann map
`g : ball 0 1 → U` with `g 0 = 0`, the level curve *is* the image of a circle, so the contour
integral becomes a circle integral in `w`. What has to be proved is that the substitution preserves
the residue:

  `(2πi)⁻¹ ∮_{|w|=r} H(g w) · g(w)^{−k−1} · g'(w) dw = a_k`.

This looks like Lagrange inversion, and proving it that way would be hopeless here. It is not
needed. Split `H(ω)·ω^{−k−1}` into `a_k/ω`, terms `ω^{−j}` with `j ≥ 2`, and an analytic remainder.
After composing with `g`:

* the remainder stays **analytic on the whole disc**, so Cauchy's theorem kills it;
* each `j ≥ 2` term becomes an **exact** differential `d(g^{1−j}/(1−j))` on the punctured disc, so it
  integrates to zero around the circle;
* the `a_k/ω` term becomes `a_k · g'/g = a_k·(1/w + G'/G)`, whose integral is `2πi·a_k` because `g`
  has a **simple** zero at the origin.

The one place the whole argument uses geometry is that last simple zero. Everything else is Cauchy
on a disc.
-/

open Set Metric Complex Finset
open scoped Real Topology

namespace LeanEval.ResidueTransfer

variable {g G : ℂ → ℂ} {r : ℝ}

/-- The disc-side data: `g w = w · G w` with `G` holomorphic and zero-free. -/
structure Data (g G : ℂ → ℂ) : Prop where
  gd : DifferentiableOn ℂ g (ball 0 1)
  Gd : DifferentiableOn ℂ G (ball 0 1)
  Gne : ∀ w ∈ ball (0 : ℂ) 1, G w ≠ 0
  gG : ∀ w, g w = w * G w

theorem sphere_sub (hr : 0 < r) (hr1 : r < 1) : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := by
  intro w hw
  simp only [mem_sphere, dist_zero_right] at hw
  simp only [mem_ball, dist_zero_right, hw]
  exact hr1

theorem ne_zero_of_sphere (hr : 0 < r) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) r) : w ≠ 0 := by
  simp only [mem_sphere, dist_zero_right] at hw
  intro h
  rw [h, norm_zero] at hw
  exact absurd hw.symm hr.ne'

theorem g_ne_zero (hd : Data g G) (hr : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) r) : g w ≠ 0 := by
  rw [hd.gG]
  exact mul_ne_zero (ne_zero_of_sphere hr hw) (hd.Gne w (sphere_sub hr hr1 hw))

theorem hasDerivAt_g (hd : Data g G) (hr : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) r) : HasDerivAt g (deriv g w) w :=
  (hd.gd.differentiableAt (isOpen_ball.mem_nhds (sphere_sub hr hr1 hw))).hasDerivAt

/-! ### The three pieces -/

/-- Terms with a pole of order at least two are exact, so they integrate to zero. -/
theorem integral_inv_pow_mul_deriv_eq_zero (hd : Data g G) (hr : 0 < r) (hr1 : r < 1) (j : ℕ) :
    (∮ w in C((0 : ℂ), r), (g w ^ (j + 2))⁻¹ * deriv g w) = 0 := by
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f :=
    fun w => -((j : ℂ) + 1)⁻¹ * (g w ^ (j + 1))⁻¹) hr.le fun w hw => ?_
  have hgw : g w ≠ 0 := g_ne_zero hd hr hr1 hw
  have hgd : HasDerivAt g (deriv g w) w := hasDerivAt_g hd hr hr1 hw
  have hpow : HasDerivAt (fun w => g w ^ (j + 1))
      ((j + 1 : ℕ) * g w ^ j * deriv g w) w := hgd.pow (j + 1)
  have hne : g w ^ (j + 1) ≠ 0 := pow_ne_zero _ hgw
  have hinv := hpow.inv hne
  have hj1 : ((j : ℂ) + 1) ≠ 0 := by
    have h : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    simpa using h
  refine HasDerivAt.hasDerivWithinAt ?_
  refine (hinv.const_mul (-((j : ℂ) + 1)⁻¹)).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- The analytic remainder integrates to zero by Cauchy's theorem on the disc. -/
theorem integral_comp_eq_zero (hd : Data g G) (hr : 0 < r) (hr1 : r < 1)
    {U : Set ℂ} {R : ℂ → ℂ} (hRd : DifferentiableOn ℂ R U)
    (hrange : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ U) (hUo : IsOpen U) :
    (∮ w in C((0 : ℂ), r), R (g w) * deriv g w) = 0 := by
  refine DiffContOnCl.circleIntegral_eq_zero hr.le ?_
  refine DifferentiableOn.diffContOnCl_ball (U := ball (0 : ℂ) 1) ?_ ?_
  · refine DifferentiableOn.mul ?_ (hd.gd.deriv isOpen_ball)
    intro w hw
    exact ((hRd.differentiableAt (hUo.mem_nhds (hrange w hw))).comp w
      (hd.gd.differentiableAt (isOpen_ball.mem_nhds hw))).differentiableWithinAt
  · intro w hw
    simp only [mem_closedBall, dist_zero_right] at hw
    simp only [mem_ball, dist_zero_right]
    linarith

/-- The simple pole contributes `2πi`, because `g` has a **simple** zero at the origin. -/
theorem integral_deriv_div_eq (hd : Data g G) (hr : 0 < r) (hr1 : r < 1) :
    (∮ w in C((0 : ℂ), r), (g w)⁻¹ * deriv g w) = 2 * Real.pi * Complex.I := by
  have hsplit : ∀ w ∈ sphere (0 : ℂ) r,
      (g w)⁻¹ * deriv g w = (w - 0)⁻¹ + (G w)⁻¹ * deriv G w := by
    intro w hw
    have hw0 : w ≠ 0 := ne_zero_of_sphere hr hw
    have hGw : G w ≠ 0 := hd.Gne w (sphere_sub hr hr1 hw)
    have hGd : HasDerivAt G (deriv G w) w :=
      (hd.Gd.differentiableAt (isOpen_ball.mem_nhds (sphere_sub hr hr1 hw))).hasDerivAt
    have hfun : g = fun w : ℂ => w * G w := funext hd.gG
    have hgd : HasDerivAt g (G w + w * deriv G w) w := by
      rw [hfun]
      have h := (hasDerivAt_id w).mul hGd
      simp only [id_eq, one_mul] at h
      exact h
    rw [hgd.deriv, hd.gG]
    field_simp
    ring
  rw [circleIntegral.integral_congr hr.le hsplit]
  have hint1 : CircleIntegrable (fun w : ℂ => (w - 0)⁻¹) 0 r := by
    rw [circleIntegrable_sub_inv_iff]
    refine Or.inr ?_
    simp only [mem_sphere, dist_self, abs_of_pos hr]
    exact hr.ne
  have hint2 : CircleIntegrable (fun w : ℂ => (G w)⁻¹ * deriv G w) 0 r := by
    refine ContinuousOn.circleIntegrable hr.le ?_
    refine ContinuousOn.mul ?_ ((hd.Gd.deriv isOpen_ball).continuousOn.mono (sphere_sub hr hr1))
    exact ContinuousOn.inv₀ (hd.Gd.continuousOn.mono (sphere_sub hr hr1))
      fun w hw => hd.Gne w (sphere_sub hr hr1 hw)
  rw [circleIntegral.integral_add hint1 hint2, circleIntegral.integral_sub_center_inv 0 hr.ne']
  have hzero : (∮ w in C((0 : ℂ), r), (G w)⁻¹ * deriv G w) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero hr.le ?_
    refine DifferentiableOn.diffContOnCl_ball (U := ball (0 : ℂ) 1) ?_ ?_
    · exact (hd.Gd.inv hd.Gne).mul (hd.Gd.deriv isOpen_ball)
    · intro w hw
      simp only [mem_closedBall, dist_zero_right] at hw
      simp only [mem_ball, dist_zero_right]
      linarith
  rw [hzero, add_zero]

/-! ### The transfer

Assembling the three pieces: the substitution `ω = g(w)` preserves the residue at the origin.
-/

/-- **The residue transfer.** If `H` agrees on `U` with its degree-`k` Taylor polynomial plus
`ω^{k+1}` times something holomorphic on `U`, then the `k`-th coefficient can be read on **any**
circle `|w| = r` in the disc, after substituting the inverse map. -/
theorem residue_transfer (hd : Data g G) (hr : 0 < r) (hr1 : r < 1)
    {U : Set ℂ} (hUo : IsOpen U) (hrange : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ U)
    {H R : ℂ → ℂ} {a : ℕ → ℂ} {k : ℕ}
    (hRd : DifferentiableOn ℂ R U)
    (hHR : ∀ ω ∈ U, H ω = (∑ m ∈ range (k + 1), a m * ω ^ m) + ω ^ (k + 1) * R ω) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (∮ w in C((0 : ℂ), r), H (g w) * (g w ^ (k + 1))⁻¹ * deriv g w) = a k := by
  have hsph := sphere_sub hr hr1
  have hderiv : ContinuousOn (deriv g) (sphere (0 : ℂ) r) :=
    (hd.gd.deriv isOpen_ball).continuousOn.mono hsph
  have hgcont : ContinuousOn g (sphere (0 : ℂ) r) := hd.gd.continuousOn.mono hsph
  have hgne : ∀ w ∈ sphere (0 : ℂ) r, g w ≠ 0 := fun w hw => g_ne_zero hd hr hr1 hw
  -- the integrand, split
  have hcongr : ∀ w ∈ sphere (0 : ℂ) r,
      H (g w) * (g w ^ (k + 1))⁻¹ * deriv g w
        = (∑ m ∈ range (k + 1), a m * ((g w ^ (k - m + 1))⁻¹ * deriv g w))
          + R (g w) * deriv g w := by
    intro w hw
    have hgw : g w ≠ 0 := hgne w hw
    rw [hHR (g w) (hrange w (hsph hw)), add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hp := LeanEval.FaberSum.pow_mul_inv_pow (g w) hgw (n := k) (j := m) hmk
      calc a m * g w ^ m * (g w ^ (k + 1))⁻¹ * deriv g w
          = a m * (g w ^ m * (g w ^ (k + 1))⁻¹) * deriv g w := by ring
        _ = a m * ((g w ^ (k - m + 1))⁻¹ * deriv g w) := by rw [hp]; ring
    · have hcancel : g w ^ (k + 1) * (g w ^ (k + 1))⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero _ hgw)
      calc g w ^ (k + 1) * R (g w) * (g w ^ (k + 1))⁻¹ * deriv g w
          = R (g w) * (g w ^ (k + 1) * (g w ^ (k + 1))⁻¹) * deriv g w := by ring
        _ = R (g w) * deriv g w := by rw [hcancel, mul_one]
  rw [circleIntegral.integral_congr hr.le hcongr]
  -- integrability of every piece
  have hintm : ∀ m ∈ range (k + 1),
      CircleIntegrable (fun w => a m * ((g w ^ (k - m + 1))⁻¹ * deriv g w)) 0 r := by
    intro m _
    refine ContinuousOn.circleIntegrable hr.le (continuousOn_const.mul ?_)
    exact (ContinuousOn.inv₀ (hgcont.pow _) fun w hw => pow_ne_zero _ (hgne w hw)).mul hderiv
  have hintsum : CircleIntegrable
      (fun w => ∑ m ∈ range (k + 1), a m * ((g w ^ (k - m + 1))⁻¹ * deriv g w)) 0 r := by
    refine ContinuousOn.circleIntegrable hr.le (continuousOn_finsetSum _ fun m hm => ?_)
    refine continuousOn_const.mul ?_
    exact (ContinuousOn.inv₀ (hgcont.pow _) fun w hw => pow_ne_zero _ (hgne w hw)).mul hderiv
  have hintR : CircleIntegrable (fun w => R (g w) * deriv g w) 0 r := by
    refine ContinuousOn.circleIntegrable hr.le (ContinuousOn.mul ?_ hderiv)
    exact (hRd.continuousOn.comp hgcont fun w hw => hrange w (hsph hw))
  rw [circleIntegral.integral_add hintsum hintR,
    integral_comp_eq_zero hd hr hr1 hRd hrange hUo, add_zero,
    circleIntegral.integral_fun_sum hintm]
  -- every term but `m = k` is exact; that one contributes `2πi`
  have hterm : ∀ m ∈ range (k + 1),
      (∮ w in C((0 : ℂ), r), a m * ((g w ^ (k - m + 1))⁻¹ * deriv g w))
        = if m = k then a k * (2 * Real.pi * Complex.I) else 0 := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [circleIntegral.integral_const_mul]
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · rw [if_pos rfl]
      have h1 : m - m + 1 = 1 := by omega
      rw [h1]
      simp only [pow_one]
      rw [integral_deriv_div_eq hd hr hr1]
    · rw [if_neg (Nat.ne_of_lt hlt)]
      have hshape : k - m + 1 = (k - m - 1) + 2 := by omega
      rw [hshape, integral_inv_pow_mul_deriv_eq_zero hd hr hr1, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (range (k + 1)) k
    (fun _ => a k * (2 * Real.pi * Complex.I))]
  have hk : k ∈ range (k + 1) := mem_range.mpr (Nat.lt_succ_self k)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Complex.ext_iff, Real.pi_ne_zero]
  rw [if_pos hk, smul_eq_mul]
  field_simp

/-! ### The Pólya pairing, and its bound on a level curve

`L(q) = ∑ q_k a_k` is what Pólya's determinant entries are built from. Transferred to the disc it
becomes a single circle integral whose integrand carries `q` evaluated at `1/g(w)` — that is, on the
**level curve**, where a polynomial small on the compact set is still small. This is the whole point
of the transfer: the bound is taken where `q` is small, not where the residue is easy.
-/

/-- `L(q)` as a circle integral on the disc. -/
theorem lfun_eq (hd : Data g G) (hr : 0 < r) (hr1 : r < 1) {H : ℂ → ℂ} {a : ℕ → ℂ} {N : ℕ}
    (hcoef : ∀ k ∈ range (N + 1), (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (∮ w in C((0 : ℂ), r), H (g w) * (g w ^ (k + 1))⁻¹ * deriv g w) = a k)
    (hHc : ContinuousOn (fun w => H (g w)) (sphere (0 : ℂ) r))
    (q : Polynomial ℂ) (hdeg : q.natDegree < N + 1) :
    ∑ k ∈ range (N + 1), q.coeff k * a k
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ w in C((0 : ℂ), r), H (g w) * (g w)⁻¹ * q.eval (g w)⁻¹ * deriv g w := by
  have hsph := sphere_sub hr hr1
  have hgne : ∀ w ∈ sphere (0 : ℂ) r, g w ≠ 0 := fun w hw => g_ne_zero hd hr hr1 hw
  have hderiv : ContinuousOn (deriv g) (sphere (0 : ℂ) r) :=
    (hd.gd.deriv isOpen_ball).continuousOn.mono hsph
  have hgcont : ContinuousOn g (sphere (0 : ℂ) r) := hd.gd.continuousOn.mono hsph
  -- rewrite each coefficient and pull the constants inside
  have hstep : ∀ k ∈ range (N + 1), q.coeff k * a k
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (∮ w in C((0 : ℂ), r), q.coeff k * (H (g w) * (g w ^ (k + 1))⁻¹ * deriv g w)) := by
    intro k hk
    rw [circleIntegral.integral_const_mul, ← hcoef k hk, smul_eq_mul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hstep, ← Finset.smul_sum]
  congr 1
  rw [← circleIntegral.integral_fun_sum]
  · refine circleIntegral.integral_congr hr.le fun w hw => ?_
    have hgw : g w ≠ 0 := hgne w hw
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (g w ^ (k + 1))⁻¹ = (g w)⁻¹ * ((g w)⁻¹) ^ k := by
      rw [← inv_pow, ← pow_succ']
    rw [hpow]
    ring
  · intro k _
    refine ContinuousOn.circleIntegrable hr.le (continuousOn_const.mul ?_)
    refine ContinuousOn.mul (ContinuousOn.mul hHc ?_) hderiv
    exact ContinuousOn.inv₀ (hgcont.pow _) fun w hw => pow_ne_zero _ (hgne w hw)

/-- **The Pólya pairing is bounded by the sup of `q` on the level curve.** -/
theorem norm_lfun_le (hd : Data g G) (hr : 0 < r) (hr1 : r < 1) {H : ℂ → ℂ} {a : ℕ → ℂ} {N : ℕ}
    (hcoef : ∀ k ∈ range (N + 1), (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (∮ w in C((0 : ℂ), r), H (g w) * (g w ^ (k + 1))⁻¹ * deriv g w) = a k)
    (hHc : ContinuousOn (fun w => H (g w)) (sphere (0 : ℂ) r))
    (q : Polynomial ℂ) (hdeg : q.natDegree < N + 1) {M S : ℝ}
    (hM : ∀ w ∈ sphere (0 : ℂ) r, ‖H (g w) * (g w)⁻¹ * deriv g w‖ ≤ M)
    (hS : ∀ w ∈ sphere (0 : ℂ) r, ‖q.eval (g w)⁻¹‖ ≤ S) (hS0 : 0 ≤ S) :
    ‖∑ k ∈ range (N + 1), q.coeff k * a k‖ ≤ r * (M * S) := by
  rw [lfun_eq hd hr hr1 hcoef hHc q hdeg]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le fun w hw => ?_
  have h1 : H (g w) * (g w)⁻¹ * q.eval (g w)⁻¹ * deriv g w
      = (H (g w) * (g w)⁻¹ * deriv g w) * q.eval (g w)⁻¹ := by ring
  rw [h1, norm_mul]
  exact mul_le_mul (hM w hw) (hS w hw) (norm_nonneg _)
    (le_trans (norm_nonneg _) (hM w hw))

end LeanEval.ResidueTransfer

end

-- HankelTransform.lean
section


/-!
# The Hankel determinant is unchanged by a monic polynomial basis

Pólya's estimate never bounds the Hankel entries `a_{i+j}` directly — they are integers, so they do
not decay. It bounds the entries of the **transformed** matrix `L(p_i p_j)`, where the `p_i` are
monic of degree `i` and small on the compact set. The determinant is the same, because the change of
basis is unitriangular:

  `(L(p_i p_j))_{i,j} = T · (a_{m+l})_{m,l} · Tᵀ`,  `T_{i,m} = [z^m] p_i`,  `det T = 1`.

That identity is the bridge between `ResidueTransfer` (which bounds `L(p_i p_j)`) and `DetDecay`
(which turns geometric entry bounds into a determinant bound).
-/

open Finset Matrix

namespace LeanEval.HankelTransform

/-- The Hankel matrix over `ℂ`. -/
noncomputable def hankelC (a : ℕ → ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => a (i + j)

/-- The coefficient matrix of a family of monic polynomials, `T_{i,m} = [z^m] p_i`. -/
noncomputable def coeffMat (p : ℕ → Polynomial ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => (p i).coeff j

theorem coeffMat_lower {p : ℕ → Polynomial ℂ} (hdeg : ∀ i, (p i).natDegree = i) {k : ℕ}
    (i j : Fin k) (hij : i < j) : coeffMat p k i j = 0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  rw [hdeg]
  exact_mod_cast hij

theorem coeffMat_diag {p : ℕ → Polynomial ℂ} (hmonic : ∀ i, (p i).Monic)
    (hdeg : ∀ i, (p i).natDegree = i) {k : ℕ} (i : Fin k) : coeffMat p k i i = 1 := by
  have := hmonic (i : ℕ)
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at this
  exact this

/-- **The change of basis is unimodular.** -/
theorem det_coeffMat {p : ℕ → Polynomial ℂ} (hmonic : ∀ i, (p i).Monic)
    (hdeg : ∀ i, (p i).natDegree = i) (k : ℕ) : (coeffMat p k).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (coeffMat_lower hdeg)]
  refine Finset.prod_eq_one fun i _ => coeffMat_diag hmonic hdeg i

/-- **The Hankel determinant is preserved.** -/
theorem det_conj (a : ℕ → ℂ) {p : ℕ → Polynomial ℂ} (hmonic : ∀ i, (p i).Monic)
    (hdeg : ∀ i, (p i).natDegree = i) (k : ℕ) :
    (coeffMat p k * hankelC a k * (coeffMat p k)ᵀ).det = (hankelC a k).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_coeffMat hmonic hdeg k, one_mul, mul_one]

/-- The entries of the transformed matrix are the Pólya pairings of the products `p_i · p_j`. -/
theorem conj_apply (a : ℕ → ℂ) (p : ℕ → Polynomial ℂ) (k : ℕ) (i j : Fin k) :
    (coeffMat p k * hankelC a k * (coeffMat p k)ᵀ) i j
      = ∑ m : Fin k, ∑ l : Fin k, (p i).coeff l * ((p j).coeff m * a (l + m)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coeffMat, hankelC, Matrix.of_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

end LeanEval.HankelTransform

end

-- Pairing.lean
section



/-!
# The Pólya pairing

`ResidueTransfer.norm_lfun_le` bounds `∑_{n < M} q.coeff n · aₙ` for a polynomial `q`; the
transformed Hankel entries of `HankelTransform.conj_apply` are double sums
`∑_l ∑_m (p i).coeff l · (p j).coeff m · a_{l+m}`. This file identifies the two: the pairing is
linear, it sends `c·X^d` to `c·a_d`, and a product of two polynomials expands into monomials.

No antidiagonals: expanding `p·q` as a double sum of monomials and using linearity is shorter than
reindexing a convolution.
-/

open Polynomial Finset Matrix

namespace LeanEval.Pairing

variable (a : ℕ → ℂ)

/-- The Pólya pairing of a polynomial with a coefficient sequence. -/
noncomputable def pairing (M : ℕ) (q : Polynomial ℂ) : ℂ := ∑ n ∈ range M, q.coeff n * a n

theorem pairing_add (M : ℕ) (p q : Polynomial ℂ) :
    pairing a M (p + q) = pairing a M p + pairing a M q := by
  simp only [pairing, Polynomial.coeff_add, add_mul]
  exact Finset.sum_add_distrib

theorem pairing_sum {ι : Type*} (M : ℕ) (s : Finset ι) (f : ι → Polynomial ℂ) :
    pairing a M (∑ i ∈ s, f i) = ∑ i ∈ s, pairing a M (f i) := by
  simp only [pairing, Polynomial.finsetSum_coeff, Finset.sum_mul]
  exact Finset.sum_comm

theorem pairing_monomial {M d : ℕ} (hd : d < M) (c : ℂ) :
    pairing a M (Polynomial.monomial d c) = c * a d := by
  simp only [pairing, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro n _ hn
    simp [Ne.symm hn]
  · intro hd'
    exact absurd (Finset.mem_range.mpr hd) hd'

/-- **The pairing of a product**, as the double sum the Hankel transform produces. -/
theorem pairing_mul {M N : ℕ} (hM : 2 * N ≤ M) (p q : Polynomial ℂ)
    (hp : p.natDegree < N) (hq : q.natDegree < N) :
    pairing a M (p * q)
      = ∑ l ∈ range N, ∑ m ∈ range N, p.coeff l * (q.coeff m * a (l + m)) := by
  classical
  have hpsum : p = ∑ l ∈ range N, Polynomial.monomial l (p.coeff l) :=
    Polynomial.as_sum_range' p N hp
  have hqsum : q = ∑ m ∈ range N, Polynomial.monomial m (q.coeff m) :=
    Polynomial.as_sum_range' q N hq
  have hexp : p * q = ∑ l ∈ range N, ∑ m ∈ range N,
      Polynomial.monomial (l + m) (p.coeff l * q.coeff m) := by
    conv_lhs => rw [hpsum, hqsum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.monomial_mul_monomial]
  rw [hexp, pairing_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [pairing_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hlm : l + m < M := by
    have hl' := Finset.mem_range.mp hl
    have hm' := Finset.mem_range.mp hm
    omega
  rw [pairing_monomial a hlm]
  ring

/-- The pairing does not depend on the cutoff, once it exceeds the degree. -/
theorem pairing_eq_of_lt {M M' : ℕ} (q : Polynomial ℂ) (h : q.natDegree < M) (hMM : M ≤ M') :
    pairing a M q = pairing a M' q := by
  refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hn) hMM)) fun n _ hn => ?_
  have hdeg : q.natDegree < n := by
    have := Finset.mem_range.not.mp hn
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]

/-! ### The transformed Hankel entries are pairings -/

open LeanEval.HankelTransform

/-- **The transformed Hankel entry is the pairing of the product.** -/
theorem conj_apply_pairing {p : ℕ → Polynomial ℂ} (hdeg : ∀ i, (p i).natDegree = i)
    {k M : ℕ} (hM : 2 * k ≤ M) (i j : Fin k) :
    (coeffMat p k * hankelC a k * (coeffMat p k)ᵀ) i j = pairing a M (p i * p j) := by
  rw [conj_apply a p k i j, pairing_mul a hM (p i) (p j) (by rw [hdeg]; exact i.2)
    (by rw [hdeg]; exact j.2)]
  rw [Finset.sum_comm]
  simp only [← Fin.sum_univ_eq_sum_range]

end LeanEval.Pairing

end

-- CoeffResidue.lean
section





/-!
# The Taylor coefficients as circle integrals, and the pairing bound

`ResidueTransfer.residue_transfer` reads a coefficient off a circle **given** a Taylor
representation valid on the whole domain; `TaylorRemainder` supplies exactly that, for the
canonical coefficient sequence. Composing them removes the last hypothesis from the residue
formula: for a function holomorphic on the domain the map covers, *every* Taylor coefficient is the
corresponding circle integral.

`ResidueTransfer.norm_lfun_le` then bounds the Pólya pairing by the sup of the polynomial on the
level curve, which is what the Hankel decay hypothesis of `PolyaEndgame` asks for.
-/

open Set Metric Complex Finset
open scoped Real Topology

namespace LeanEval.CoeffResidue

open LeanEval.ResidueTransfer LeanEval.TaylorRemainder LeanEval.Pairing

variable {g G : ℂ → ℂ} {r : ℝ}

/-- **Every Taylor coefficient is a circle integral.** -/
theorem coeff_eq_residue (hd : Data g G) (hr : 0 < r) (hr1 : r < 1)
    {U : Set ℂ} (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hrange : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ U) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) (k : ℕ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (∮ w in C((0 : ℂ), r), H (g w) * (g w ^ (k + 1))⁻¹ * deriv g w) = coeff H k := by
  have hUnhds : U ∈ 𝓝 (0 : ℂ) := hUo.mem_nhds h0
  refine residue_transfer hd hr hr1 hUo hrange
    (R := rem H (k + 1)) (a := coeff H) (k := k)
    (differentiableOn_rem hUnhds hH (k + 1)) ?_
  intro ω _
  exact taylor_rem hUnhds hH k ω

/-- **The pairing bound.** With `M` a bound for the integrand on the circle and `S` a bound for the
polynomial on the level curve, the Pólya pairing is at most `r·M·S`. -/
theorem norm_pairing_le (hd : Data g G) (hr : 0 < r) (hr1 : r < 1)
    {U : Set ℂ} (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hrange : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ U) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (hHc : ContinuousOn (fun w => H (g w)) (sphere (0 : ℂ) r))
    (q : Polynomial ℂ) {N : ℕ} (hdeg : q.natDegree < N + 1) {M S : ℝ}
    (hM : ∀ w ∈ sphere (0 : ℂ) r, ‖H (g w) * (g w)⁻¹ * deriv g w‖ ≤ M)
    (hS : ∀ w ∈ sphere (0 : ℂ) r, ‖q.eval (g w)⁻¹‖ ≤ S) (hS0 : 0 ≤ S) :
    ‖pairing (coeff H) (N + 1) q‖ ≤ r * (M * S) := by
  have hcoef : ∀ k ∈ range (N + 1), (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ w in C((0 : ℂ), r), H (g w) * (g w ^ (k + 1))⁻¹ * deriv g w) = coeff H k :=
    fun k _ => coeff_eq_residue hd hr hr1 hUo h0 hrange hH k
  have h := norm_lfun_le hd hr hr1 hcoef hHc q hdeg hM hS hS0
  rw [pairing]
  exact h

end LeanEval.CoeffResidue

end

-- Hadamard.lean
section




/-!
# Hadamard's determinant inequality

For a matrix `M` over `𝕜 = ℝ` or `ℂ`, `‖det M‖² ≤ ∏ᵢ ∑ⱼ ‖M i j‖²` (the determinant is bounded
by the product of the Euclidean norms of the rows).

The proof goes through the positive semidefinite form (Fischer/Hadamard):
`re (det G) ≤ ∏ᵢ re (G i i)` for `G` positive semidefinite, proved by induction on the size via
Schur complements, using that the determinant is monotone under adding a positive semidefinite
matrix (`det_re_le_det_re_add`). Then `‖det M‖² = det (M Mᴴ)` and `(M Mᴴ) i i = ∑ⱼ ‖M i j‖²`.

None of this is in Mathlib at the pinned revision (Mathlib has the Hadamard *product*, not the
inequality).
-/

open scoped MatrixOrder Matrix ComplexOrder
open Matrix

namespace Submission

universe u

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Monotonicity of the determinant under adding a positive semidefinite matrix -/

section DetMono

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every eigenvalue of `1 + Z` is at least `1` when `Z` is positive semidefinite. -/
lemma one_le_eigenvalues_one_add {Z : Matrix n n 𝕜} (hZ : Z.PosSemidef) (j : n) :
    1 ≤ (isHermitian_one.add hZ.1).eigenvalues j := by
  set H : (1 + Z).IsHermitian := isHermitian_one.add hZ.1
  set v : n → 𝕜 := ⇑(H.eigenvectorBasis j) with hv_def
  have hv : (1 + Z) *ᵥ v = H.eigenvalues j • v := H.mulVec_eigenvectorBasis j
  have hvv : star v ⬝ᵥ v = 1 := by
    have h := orthonormal_iff_ite.mp (H.eigenvectorBasis).orthonormal j j
    rw [if_pos rfl, EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [dotProduct_comm]
    simpa [hv_def] using h
  have h1 : star v ⬝ᵥ ((1 + Z) *ᵥ v) = ((H.eigenvalues j : ℝ) : 𝕜) := by
    rw [hv, dotProduct_smul, hvv, RCLike.real_smul_eq_coe_mul, mul_one]
  have h2 : star v ⬝ᵥ ((1 + Z) *ᵥ v) = 1 + star v ⬝ᵥ (Z *ᵥ v) := by
    rw [add_mulVec, one_mulVec, dotProduct_add, hvv]
  have h3 : 0 ≤ star v ⬝ᵥ (Z *ᵥ v) := hZ.dotProduct_mulVec_nonneg v
  have h3' := (RCLike.nonneg_iff.mp h3).1
  have := congrArg RCLike.re (h1.symm.trans h2)
  simp only [RCLike.ofReal_re, map_add, RCLike.one_re] at this
  linarith

/-- `det (1 + Z)` is a real number `≥ 1` for `Z` positive semidefinite. -/
lemma exists_one_le_det_one_add {Z : Matrix n n 𝕜} (hZ : Z.PosSemidef) :
    ∃ r : ℝ, 1 ≤ r ∧ (1 + Z).det = (r : 𝕜) := by
  have H : (1 + Z).IsHermitian := isHermitian_one.add hZ.1
  refine ⟨∏ i, H.eigenvalues i, ?_, ?_⟩
  · calc (1 : ℝ) = ∏ _i : n, (1 : ℝ) := by simp
      _ ≤ ∏ i, H.eigenvalues i :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => one_le_eigenvalues_one_add hZ i)
  · rw [H.det_eq_prod_eigenvalues, RCLike.ofReal_prod]

/-- The determinant of a positive semidefinite matrix is a nonnegative real number. -/
lemma posSemidef_exists_det_eq_ofReal {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    ∃ a : ℝ, 0 ≤ a ∧ X.det = (a : 𝕜) := by
  refine ⟨∏ i, hX.1.eigenvalues i, Finset.prod_nonneg (fun i _ => hX.eigenvalues_nonneg i), ?_⟩
  rw [hX.1.det_eq_prod_eigenvalues, RCLike.ofReal_prod]

/-- The determinant is monotone under adding a positive semidefinite matrix. -/
lemma det_re_le_det_re_add {X Y : Matrix n n 𝕜} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    RCLike.re X.det ≤ RCLike.re (X + Y).det := by
  obtain ⟨a, ha, hXa⟩ := posSemidef_exists_det_eq_ofReal hX
  by_cases hdet : X.det = 0
  · rw [hdet, map_zero]
    obtain ⟨b, hb, hb'⟩ := posSemidef_exists_det_eq_ofReal (hX.add hY)
    rw [hb']; simpa using hb
  · set R := CFC.sqrt X with hR
    have hRps : R.PosSemidef := (CFC.sqrt_nonneg X).posSemidef
    have hRR : R * R = X := by rw [← sq]; exact CFC.sq_sqrt X hX.nonneg
    have hXdet : X.det = R.det * R.det := by rw [← hRR, det_mul]
    have hRdet : R.det ≠ 0 := by
      intro h; apply hdet; rw [hXdet, h, zero_mul]
    have hRunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hRdet
    have hRinv : R⁻¹.IsHermitian := hRps.1.inv
    set Z := R⁻¹ * Y * R⁻¹ with hZ
    have hZps : Z.PosSemidef := by
      have := hY.conjTranspose_mul_mul_same R⁻¹
      rwa [hRinv.eq] at this
    have hXY : X + Y = R * (1 + Z) * R := by
      rw [mul_add, add_mul, mul_one, hRR, hZ, ← mul_assoc, ← mul_assoc,
        mul_nonsing_inv _ hRunit, one_mul, mul_assoc, nonsing_inv_mul _ hRunit, mul_one]
    obtain ⟨r, hr, hrdet⟩ := exists_one_le_det_one_add hZps
    obtain ⟨s, hs, hsdet⟩ := posSemidef_exists_det_eq_ofReal hRps
    have hX' : X.det = ((s * s : ℝ) : 𝕜) := by rw [hXdet, hsdet]; push_cast; ring
    have hXY' : (X + Y).det = ((s * r * s : ℝ) : 𝕜) := by
      rw [hXY, det_mul, det_mul, hrdet, hsdet]; push_cast; ring
    rw [hX', hXY', RCLike.ofReal_re, RCLike.ofReal_re]
    nlinarith [mul_nonneg hs hs]

end DetMono

/-! ### One-by-one blocks -/

section Unique

variable {m : Type*} [Fintype m] [DecidableEq m] [Unique m]

lemma inv_unique_apply (M : Matrix m m 𝕜) (i j : m) : M⁻¹ i j = (M i j)⁻¹ := by
  rw [inv_subsingleton]
  obtain rfl := Subsingleton.elim i j
  simp [Ring.inverse_eq_inv]

lemma mul_inv_mul_apply {p : Type*} (X : Matrix p m 𝕜) (M : Matrix m m 𝕜) (Y : Matrix m p 𝕜)
    (i j : p) :
    (X * M⁻¹ * Y) i j = X i default * (M default default)⁻¹ * Y default j := by
  simp [Matrix.mul_apply, inv_unique_apply]

omit [Fintype m] in
lemma posDef_of_unique {M : Matrix m m 𝕜} (h : 0 < M default default) : M.PosDef := by
  have hM : M = diagonal (fun _ => M default default) := by
    ext i j
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i default
    simp
  rw [hM]
  exact posDef_diagonal_iff.mpr (fun _ => h)

end Unique

/-! ### Hadamard's inequality for positive semidefinite matrices -/

theorem posSemidef_det_re_le_prod_diag_aux (k : ℕ) :
    ∀ {n : Type u} [Fintype n] [DecidableEq n], Fintype.card n = k →
      ∀ {G : Matrix n n 𝕜}, G.PosSemidef →
        RCLike.re G.det ≤ ∏ i, RCLike.re (G i i) := by
  induction k with
  | zero =>
    intro n _ _ hcard G _
    haveI : IsEmpty n := Fintype.card_eq_zero_iff.mp hcard
    simp [det_isEmpty]
  | succ k ih =>
    intro n _ _ hcard G hG
    have hdiag : ∀ i, 0 ≤ RCLike.re (G i i) := fun i =>
      (RCLike.nonneg_iff.mp hG.diag_nonneg).1
    by_cases hGdet : G.det = 0
    · rw [hGdet, map_zero]; exact Finset.prod_nonneg (fun i _ => hdiag i)
    have hGpd : G.PosDef := hG.posDef_iff_det_ne_zero.mpr hGdet
    obtain ⟨i₀⟩ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    set e := Equiv.sumCompl (fun i : n => i = i₀) with he
    set G' := G.submatrix e e with hG'def
    have hG' : G'.PosSemidef := hG.submatrix e
    have hdetG : G'.det = G.det := det_submatrix_equiv_self e G
    set G₁₁ := G'.toBlocks₁₁ with hG₁₁
    set G₁₂ := G'.toBlocks₁₂ with hG₁₂
    set G₂₁ := G'.toBlocks₂₁ with hG₂₁
    set G₂₂ := G'.toBlocks₂₂ with hG₂₂
    have hGblk : fromBlocks G₁₁ G₁₂ G₂₁ G₂₂ = G' := fromBlocks_toBlocks G'
    have hG21 : G₂₁ = G₁₂ᴴ := by
      ext i j
      simp only [hG₂₁, hG₁₂, toBlocks₂₁, toBlocks₁₂, of_apply, Matrix.conjTranspose_apply]
      exact (hG'.1.apply _ _).symm
    have hα : 0 < G₁₁ default default := hGpd.diag_pos
    have hαre : 0 < RCLike.re (G₁₁ default default) := (RCLike.pos_iff.mp hα).1
    have hαim : RCLike.im (G₁₁ default default) = 0 := (RCLike.pos_iff.mp hα).2
    have hG11pd : G₁₁.PosDef := posDef_of_unique hα
    haveI : Invertible G₁₁ :=
      invertibleOfIsUnitDet _ (by rw [det_unique]; exact isUnit_iff_ne_zero.mpr hα.ne')
    set S := G₂₂ - G₂₁ * G₁₁⁻¹ * G₁₂ with hS
    have hSpsd : S.PosSemidef := by
      have hblk : (fromBlocks G₁₁ G₁₂ G₁₂ᴴ G₂₂).PosSemidef := by
        rw [← hG21, hGblk]; exact hG'
      have := (PosDef.fromBlocks₁₁ G₁₂ G₂₂ hG11pd).mp hblk
      rwa [← hG21] at this
    have hG22psd : G₂₂.PosSemidef := hG'.submatrix Sum.inr
    have hdetG' : G'.det = G₁₁ default default * S.det := by
      rw [← hGblk, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique]
    -- the correction term is positive semidefinite
    have hP : (G₂₁ * G₁₁⁻¹ * G₁₂).PosSemidef := by
      have hrank : G₂₁ * G₁₁⁻¹ * G₁₂ = (G₁₁ default default)⁻¹ • (G₂₁ * G₂₁ᴴ) := by
        ext i j
        have : G₁₂ = G₂₁ᴴ := by rw [hG21, conjTranspose_conjTranspose]
        simp only [mul_inv_mul_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_unique, this,
          Matrix.conjTranspose_apply, smul_eq_mul, inv_unique_apply]
        ring
      rw [hrank]
      exact (posSemidef_self_mul_conjTranspose G₂₁).smul (inv_nonneg.mpr hα.le)
    have hmono : RCLike.re S.det ≤ RCLike.re G₂₂.det := by
      have := det_re_le_det_re_add hSpsd hP
      rwa [hS, sub_add_cancel] at this
    have hcardU : Fintype.card {i : n // ¬ i = i₀} = k := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; rfl
    have hih := ih hcardU hG22psd
    have hprod : ∏ i, RCLike.re (G i i) =
        RCLike.re (G₁₁ default default) * ∏ j, RCLike.re (G₂₂ j j) := by
      rw [← Fintype.prod_equiv e (fun i => RCLike.re (G' i i)) (fun i => RCLike.re (G i i))
        (fun _ => rfl), Fintype.prod_sum_type, Fintype.prod_unique]
      rfl
    obtain ⟨s, hs, hsdet⟩ := posSemidef_exists_det_eq_ofReal hSpsd
    have hre : RCLike.re G.det = RCLike.re (G₁₁ default default) * RCLike.re S.det := by
      rw [← hdetG, hdetG', hsdet, mul_comm, RCLike.re_ofReal_mul, RCLike.ofReal_re, mul_comm]
    rw [hre, hprod]
    calc RCLike.re (G₁₁ default default) * RCLike.re S.det
        ≤ RCLike.re (G₁₁ default default) * RCLike.re G₂₂.det :=
          mul_le_mul_of_nonneg_left hmono hαre.le
      _ ≤ RCLike.re (G₁₁ default default) * ∏ j, RCLike.re (G₂₂ j j) :=
          mul_le_mul_of_nonneg_left hih hαre.le

/-- **Hadamard's inequality, positive semidefinite form**: `re (det G) ≤ ∏ re (G i i)`. -/
theorem posSemidef_det_re_le_prod_diag {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n 𝕜} (hG : G.PosSemidef) :
    RCLike.re G.det ≤ ∏ i, RCLike.re (G i i) :=
  posSemidef_det_re_le_prod_diag_aux (Fintype.card n) rfl hG

/-- **Hadamard's inequality**: the squared modulus of the determinant is at most the product of
the squared Euclidean norms of the rows. -/
theorem norm_det_sq_le_prod_sum_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) :
    ‖M.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hG : (M * Mᴴ).PosSemidef := posSemidef_self_mul_conjTranspose M
  have h := posSemidef_det_re_le_prod_diag hG
  have hdet : RCLike.re (M * Mᴴ).det = ‖M.det‖ ^ 2 := by
    rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  have hdiag : ∀ i, RCLike.re ((M * Mᴴ) i i) = ∑ j, ‖M i j‖ ^ 2 := by
    intro i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, map_sum,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hdet] at h
  simpa [hdiag] using h

end Submission

end

-- DetDecay.lean
section



/-!
# Determinant decay from geometric entries

The analytic half of Pólya's argument: once `K` carries monic polynomials of size `ρⁿ` with `ρ < 1`,
the Hankel-type determinants built from them have entries bounded by `C ρ^{i+j}`, and Hadamard's
inequality then forces

  `‖det M‖² ≤ (k C²)^k · ρ^{k(k-1)}`,

which tends to `0` far faster than any `A^k`. Against `IntegerHankel.recurrence_or_one_le_det`,
where the non-rational branch keeps `|det| ≥ 1`, that is the contradiction giving `d(K) ≥ 1`.

This file is pure linear algebra over Hadamard's inequality (`Hadamard`): no contour integrals
appear, because the geometric bound on the entries is taken as the hypothesis.
-/

open Matrix Finset

namespace LeanEval.DetDecay

/-- Row bound: a row with geometrically decaying entries has small squared norm. -/
theorem sum_sq_row_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hM : ∀ i j, ‖M i j‖ ≤ C * ρ ^ ((i : ℕ) + (j : ℕ))) (i : Fin k) :
    ∑ j, ‖M i j‖ ^ 2 ≤ (k : ℝ) * C ^ 2 * ρ ^ (2 * (i : ℕ)) := by
  have hterm : ∀ j : Fin k, ‖M i j‖ ^ 2 ≤ C ^ 2 * ρ ^ (2 * (i : ℕ)) := by
    intro j
    have h1 : ‖M i j‖ ^ 2 ≤ (C * ρ ^ ((i : ℕ) + (j : ℕ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
    refine h1.trans ?_
    have h2 : (C * ρ ^ ((i : ℕ) + (j : ℕ))) ^ 2
        = C ^ 2 * ρ ^ (2 * (i : ℕ)) * ρ ^ (2 * (j : ℕ)) := by
      rw [mul_pow, ← pow_mul]
      have he : ((i : ℕ) + (j : ℕ)) * 2 = 2 * (i : ℕ) + 2 * (j : ℕ) := by ring
      rw [he, pow_add, mul_assoc]
    rw [h2]
    have h3 : ρ ^ (2 * (j : ℕ)) ≤ 1 := pow_le_one₀ hρ0 hρ1
    calc C ^ 2 * ρ ^ (2 * (i : ℕ)) * ρ ^ (2 * (j : ℕ))
        ≤ C ^ 2 * ρ ^ (2 * (i : ℕ)) * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C ^ 2 * ρ ^ (2 * (i : ℕ)) := mul_one _
  calc ∑ j, ‖M i j‖ ^ 2 ≤ ∑ _j : Fin k, C ^ 2 * ρ ^ (2 * (i : ℕ)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (k : ℝ) * C ^ 2 * ρ ^ (2 * (i : ℕ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Determinant decay.** Hadamard's inequality applied to geometrically decaying entries. -/
theorem norm_det_sq_le_of_geometric {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hM : ∀ i j, ‖M i j‖ ≤ C * ρ ^ ((i : ℕ) + (j : ℕ))) :
    ‖M.det‖ ^ 2 ≤ ∏ i : Fin k, ((k : ℝ) * C ^ 2 * ρ ^ (2 * (i : ℕ))) := by
  refine (Submission.norm_det_sq_le_prod_sum_norm_sq M).trans ?_
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) ?_
  exact fun i _ => sum_sq_row_le M hC hρ0 hρ1 hM i

/-- The bound in closed form: `(k C²)^k · ρ^{k(k−1)}`. The exponent `k(k−1)` is quadratic in `k`
while the prefactor is only exponential, so for `ρ < 1` this tends to `0` — the decay that
contradicts `|det| ≥ 1`. -/
theorem norm_det_sq_le_closed {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hM : ∀ i j, ‖M i j‖ ≤ C * ρ ^ ((i : ℕ) + (j : ℕ))) :
    ‖M.det‖ ^ 2 ≤ ((k : ℝ) * C ^ 2) ^ k * ρ ^ (k * (k - 1)) := by
  refine (norm_det_sq_le_of_geometric M hC hρ0 hρ1 hM).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum : ∑ i : Fin k, 2 * (i : ℕ) = 2 * ∑ i : Fin k, (i : ℕ) := by
    rw [Finset.mul_sum]
  have hsum2 : (∑ i : Fin k, (i : ℕ)) * 2 = k * (k - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) k]
    exact Finset.sum_range_id_mul_two k
  rw [hsum, ← hsum2]
  ring

end LeanEval.DetDecay

end

-- DetLimit.lean
section


/-!
# The determinant bound eventually drops below one

`DetDecay.norm_det_sq_le_closed` gives `‖det‖² ≤ (k·C²)^k · ρ^{k(k−1)}`. The exponent `k(k−1)` is
quadratic while the prefactor is only exponential, so for `ρ < 1` the bound tends to `0`. Written
with `k = n+1` the whole expression is a single `n+1`-st power,

  `((n+1)·C²·ρⁿ)^{n+1}` ,

whose base tends to `0`; so the bound is eventually `< 1`, which is what contradicts `1 ≤ |det|`
for an integer Hankel determinant.
-/

open Filter
open scoped Topology

namespace LeanEval.DetLimit

theorem tendsto_base {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1) * C ^ 2) * ρ ^ n) atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1
  have h2 : Filter.Tendsto (fun n : ℕ => ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have h3 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) * ρ ^ n + ρ ^ n)) atTop (𝓝 (0 + 0)) := h1.add h2
  rw [add_zero] at h3
  have h4 := h3.const_mul (C ^ 2)
  rw [mul_zero] at h4
  refine h4.congr fun n => ?_
  ring

/-- **The bound is eventually below one.** -/
theorem eventually_lt_one {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((((n : ℕ) + 1 : ℕ) : ℝ) * C ^ 2) ^ (n + 1) * ρ ^ ((n + 1) * n) < 1 := by
  have hbase := tendsto_base (C := C) hρ0 hρ1
  have hev : ∀ᶠ (n : ℕ) in atTop, (((n : ℝ) + 1) * C ^ 2) * ρ ^ n < 1 := by
    have := hbase.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    exact this
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨n₀, fun n hn => ?_⟩
  have hb0 : 0 ≤ (((n : ℝ) + 1) * C ^ 2) * ρ ^ n := by positivity
  have hb1 : (((n : ℝ) + 1) * C ^ 2) * ρ ^ n < 1 := hn₀ n hn
  have hpow : ((((n : ℝ) + 1) * C ^ 2) * ρ ^ n) ^ (n + 1) < 1 :=
    pow_lt_one₀ hb0 hb1 (Nat.succ_ne_zero n)
  have hrw : ((((n : ℝ) + 1) * C ^ 2) * ρ ^ n) ^ (n + 1)
      = ((((n : ℕ) + 1 : ℕ) : ℝ) * C ^ 2) ^ (n + 1) * ρ ^ ((n + 1) * n) := by
    rw [mul_pow, ← pow_mul]
    push_cast
    ring_nf
  rw [hrw] at hpow
  exact hpow

end LeanEval.DetLimit

end

-- Kronecker.lean
section







/-!
# Kronecker's criterion for Hankel determinants

Let `a : ℕ → F` be a sequence in a field and `hankel a k := (a (i + j))_{i,j < k}` its `k × k`
Hankel matrices. **Kronecker's theorem** (the direction needed for Pólya/Bertrandias-type
rationality theorems): if `det (hankel a r) ≠ 0` and `det (hankel a k) = 0` for every `k > r`,
then `a` satisfies a linear recurrence of order `r`, hence `∑ aₙ Xⁿ` is a rational function.

Proof. Solve `c ᵥ* hankel a r = (a (r + j))ⱼ` (possible since `det ≠ 0`); the recurrence defect
`e n := a (n + r) − ∑ₜ cₜ a (n + t)` then vanishes for `n < r`. If `n₀ ≥ r` were the least index
with `e n₀ ≠ 0`, row-reduce the `(n₀+1) × (n₀+1)` Hankel matrix by the recurrence: the result is
block upper triangular with blocks `hankel a r` and an anti-triangular block whose anti-diagonal
is `e n₀`, so its determinant is `det (hankel a r) · (± e n₀ ^ N) ≠ 0`, contradicting the
hypothesis.
-/

open Matrix Finset

namespace Submission

variable {F : Type*} [Field F]

/-- The `k × k` Hankel matrix of a sequence. -/
def hankel (a : ℕ → F) (k : ℕ) : Matrix (Fin k) (Fin k) F := of fun i j => a (i + j)

section Index

variable (r N : ℕ)

/-- The natural index of `Fin r ⊕ Fin N`, viewing it as `{0, …, r + N - 1}`. -/
def idx : Fin r ⊕ Fin N → ℕ := Sum.elim (fun t => (t : ℕ)) (fun i => r + i)

/-- The position of index `i + t` in `Fin r ⊕ Fin N`, for `i < N`, `t < r`. -/
def φ (i : Fin N) (t : Fin r) : Fin r ⊕ Fin N :=
  if h : (i : ℕ) + t < r then Sum.inl ⟨i + t, h⟩ else Sum.inr ⟨i + t - r, by omega⟩

lemma idx_φ (i : Fin N) (t : Fin r) : idx r N (φ r N i t) = i + t := by
  unfold φ
  split_ifs with h
  · simp [idx]
  · simp only [idx, Sum.elim_inr]; omega

lemma φ_ne_inr {i i' : Fin N} (t : Fin r) (h : (i : ℕ) ≤ i') : φ r N i t ≠ Sum.inr i' := by
  unfold φ
  split_ifs with h'
  · simp
  · intro heq
    have := Sum.inr_injective heq
    have := congrArg Fin.val this
    simp at this
    omega

lemma idx_finSumFinEquiv (x : Fin r ⊕ Fin N) : idx r N x = (finSumFinEquiv x : ℕ) := by
  rcases x with t | i <;> simp [idx]

end Index

/-- **Kronecker's criterion.** If `det (hankel a r) ≠ 0` and all larger Hankel determinants
vanish, then `a` satisfies a linear recurrence of order `r`. -/
theorem exists_recurrence_of_hankel_det (a : ℕ → F) (r : ℕ)
    (hr : (hankel a r).det ≠ 0) (hzero : ∀ k, r < k → (hankel a k).det = 0) :
    ∃ c : Fin r → F, ∀ n, a (n + r) = ∑ t, c t * a (n + t) := by
  classical
  have hunit : IsUnit (hankel a r).det := isUnit_iff_ne_zero.mpr hr
  set w : Fin r → F := fun j => a (r + j) with hw
  set c : Fin r → F := w ᵥ* (hankel a r)⁻¹ with hc
  have hcw : c ᵥ* hankel a r = w := by
    rw [hc, vecMul_vecMul, nonsing_inv_mul _ hunit, vecMul_one]
  set e : ℕ → F := fun n => a (n + r) - ∑ t, c t * a (n + t) with he
  have he_lt : ∀ n < r, e n = 0 := by
    intro n hn
    have h := congrFun hcw ⟨n, hn⟩
    simp only [vecMul, dotProduct, hankel, of_apply, hw] at h
    simp only [he, sub_eq_zero]
    rw [add_comm n r, ← h]
    exact Finset.sum_congr rfl fun t _ => by rw [add_comm (n : ℕ) t]
  refine ⟨c, fun n => ?_⟩
  by_contra hne
  have hex : ∃ n, e n ≠ 0 := ⟨n, fun h => hne (sub_eq_zero.mp h)⟩
  set n₀ := Nat.find hex with hn₀
  have hn₀ne : e n₀ ≠ 0 := Nat.find_spec hex
  have hn₀min : ∀ m < n₀, e m = 0 := fun m hm => by
    have := Nat.find_min hex hm
    simpa using this
  have hrn₀ : r ≤ n₀ := by
    by_contra h
    exact hn₀ne (he_lt n₀ (by omega))
  set N := n₀ + 1 - r with hN
  have hNpos : 0 < N := by omega
  -- the big Hankel matrix, indexed by `Fin r ⊕ Fin N`
  set M' : Matrix (Fin r ⊕ Fin N) (Fin r ⊕ Fin N) F :=
    of fun i j => a (idx r N i + idx r N j) with hM'
  have hM'det : M'.det = 0 := by
    have h1 : M' = (hankel a (r + N)).submatrix finSumFinEquiv finSumFinEquiv := by
      ext i j
      simp only [hM', of_apply, submatrix_apply, hankel, idx_finSumFinEquiv]
    rw [h1, det_submatrix_equiv_self]
    exact hzero _ (by omega)
  -- the row-reduction matrix
  set L : Matrix (Fin r ⊕ Fin N) (Fin r ⊕ Fin N) F := of fun i l =>
    Sum.elim (fun i₁ => if l = Sum.inl i₁ then (1 : F) else 0)
      (fun i₂ => (if l = Sum.inr i₂ then (1 : F) else 0) +
        ∑ t, if l = φ r N i₂ t then -c t else 0) i with hL
  have hLM_inl : ∀ i j, (L * M') (Sum.inl i) j = M' (Sum.inl i) j := by
    intro i j
    simp [hL, Matrix.mul_apply, ite_mul]
  have hLM_inr : ∀ i j, (L * M') (Sum.inr i) j = e (i + idx r N j) := by
    intro i j
    simp only [Matrix.mul_apply, hL, of_apply, Sum.elim_inr, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hM', of_apply, idx_φ, he, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hidx : idx r N (Sum.inr i) = r + i := rfl
    rw [hidx, show r + (i : ℕ) + idx r N j = (i : ℕ) + idx r N j + r by omega]
    congr 2
    exact Finset.sum_congr rfl fun t _ => by
      rw [show (i : ℕ) + t + idx r N j = (i : ℕ) + idx r N j + t by omega]
  -- block structure of `L * M'`
  have h11 : (L * M').toBlocks₁₁ = hankel a r := by
    ext i j
    simp only [toBlocks₁₁, of_apply]
    rw [hLM_inl]
    simp [hM', idx, hankel]
  have h21 : (L * M').toBlocks₂₁ = 0 := by
    ext i j
    simp only [toBlocks₂₁, of_apply, hLM_inr, Matrix.zero_apply]
    apply hn₀min
    simp only [idx, Sum.elim_inl]
    omega
  have hdet_LM : (L * M').det = (hankel a r).det * ((L * M').toBlocks₂₂).det := by
    conv_lhs => rw [← fromBlocks_toBlocks (L * M')]
    rw [h21, det_fromBlocks_zero₂₁, h11]
  -- `det L = 1`
  have hL11 : L.toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, hL, Matrix.one_apply, eq_comm]
  have hL12 : L.toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, hL]
  have hL22_apply : ∀ i j : Fin N, L.toBlocks₂₂ i j =
      (if j = i then (1 : F) else 0) + ∑ t, if Sum.inr j = φ r N i t then -c t else 0 := by
    intro i j
    simp [toBlocks₂₂, hL]
  have hL22_lower : L.toBlocks₂₂.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    rw [hL22_apply, if_neg (ne_of_gt hij')]
    simp only [zero_add]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]
    exact fun h => φ_ne_inr r N t (le_of_lt hij') h.symm
  have hL22_diag : ∀ i, L.toBlocks₂₂ i i = 1 := by
    intro i
    rw [hL22_apply, if_pos rfl]
    have : (∑ t, if Sum.inr i = φ r N i t then -c t else 0) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        rw [if_neg]; exact fun h => φ_ne_inr r N t le_rfl h.symm
    rw [this, add_zero]
  have hLdet : L.det = 1 := by
    rw [← fromBlocks_toBlocks L, hL12, det_fromBlocks_zero₁₂, hL11, det_one, one_mul,
      det_of_isLowerTriangular _ hL22_lower]
    simp [hL22_diag]
  -- hence `det (toBlocks₂₂ (L * M')) = 0`
  have hB22 : ((L * M').toBlocks₂₂).det = 0 := by
    have h := hdet_LM
    rw [det_mul, hLdet, one_mul, hM'det] at h
    rcases mul_eq_zero.mp h.symm with h' | h'
    · exact absurd h' hr
    · exact h'
  -- but it is `± (e n₀) ^ N ≠ 0`
  set B := (L * M').toBlocks₂₂ with hB
  have hB_apply : ∀ i j : Fin N, B i j = e (i + (r + j)) := by
    intro i j
    simp [hB, toBlocks₂₂, hLM_inr, idx]
  set P := B.submatrix id Fin.revPerm with hP
  have hP_apply : ∀ i j : Fin N, P i j = e (i + (r + (N - (j + 1)))) := by
    intro i j
    simp [hP, submatrix_apply, hB_apply, Fin.revPerm_apply, Fin.val_rev]
  have hP_lower : P.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    rw [hP_apply]
    apply hn₀min
    have := j.isLt
    have := i.isLt
    omega
  have hP_diag : ∀ i, P i i = e n₀ := by
    intro i
    rw [hP_apply]
    congr 1
    have := i.isLt
    omega
  have hPdet : P.det = e n₀ ^ N := by
    rw [det_of_isLowerTriangular _ hP_lower]
    simp [hP_diag]
  have hPdet' : P.det = Equiv.Perm.sign Fin.revPerm * B.det := det_permute' _ _
  rw [hB22, mul_zero, hPdet] at hPdet'
  exact pow_ne_zero N hn₀ne hPdet'

end Submission

namespace Submission

variable {F : Type*} [Field F]

open Matrix Finset

/-- If all Hankel determinants of `a` from some index on vanish, then `a` satisfies a linear
recurrence (of some order `r ≤ k₀`). -/
theorem exists_recurrence_of_hankel_det_eventually (a : ℕ → F) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → (hankel a k).det = 0) :
    ∃ r, r ≤ k₀ ∧ ∃ c : Fin r → F, ∀ n, a (n + r) = ∑ t, c t * a (n + t) := by
  classical
  set P : ℕ → Prop := fun k => (hankel a k).det ≠ 0 with hP
  have h0 : P 0 := by simp [hP, hankel, det_isEmpty]
  set r := Nat.findGreatest P k₀ with hr
  refine ⟨r, Nat.findGreatest_le k₀, exists_recurrence_of_hankel_det a r ?_ ?_⟩
  · exact Nat.findGreatest_spec (Nat.zero_le k₀) h0
  · intro k hk
    by_cases hkk : k ≤ k₀
    · have := Nat.findGreatest_is_greatest (P := P) hk hkk
      simpa [hP] using this
    · exact h k (by omega)

/-- A sequence satisfying a linear recurrence has a rational generating function:
`(∑ aₙ Xⁿ) · Q = P` with `Q(0) = 1` and `deg P < r`. -/
theorem exists_polynomial_mul_eq_of_recurrence (a : ℕ → F) (r : ℕ) (c : Fin r → F)
    (hrec : ∀ n, a (n + r) = ∑ t, c t * a (n + t)) :
    ∃ (P Q : Polynomial F), Q.coeff 0 = 1 ∧ Q.natDegree ≤ r ∧
      PowerSeries.mk a * (Q : PowerSeries F) = (P : PowerSeries F) := by
  classical
  set Qs : PowerSeries F := 1 - ∑ t : Fin r, PowerSeries.C (c t) * PowerSeries.X ^ (r - t)
    with hQs
  set Qp : Polynomial F := 1 - ∑ t : Fin r, Polynomial.C (c t) * Polynomial.X ^ (r - t)
    with hQp
  have hQcoe : (Qp : PowerSeries F) = Qs := by
    rw [hQp, hQs, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_one, map_sum]
    simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      Polynomial.coe_X]
  -- the coefficients of `mk a * Qs` vanish from `r` on
  have hcoeff : ∀ m, r ≤ m → PowerSeries.coeff m (PowerSeries.mk a * Qs) = 0 := by
    intro m hm
    rw [hQs, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, Finset.mul_sum, map_sum]
    have hterm : ∀ t : Fin r,
        PowerSeries.coeff m (PowerSeries.mk a * (PowerSeries.C (c t) * PowerSeries.X ^ (r - t)))
          = c t * a (m - r + t) := by
      intro t
      rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', if_pos (by omega),
        PowerSeries.coeff_mk]
      congr 2
      omega
    simp only [hterm]
    have := hrec (m - r)
    rw [show m - r + r = m by omega] at this
    rw [this, sub_self]
  refine ⟨PowerSeries.trunc r (PowerSeries.mk a * Qs), Qp, ?_, ?_, ?_⟩
  · rw [hQp, Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_zero (fun t _ => by rw [if_neg (by omega), mul_zero]), sub_zero]
  · rw [hQp]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · rw [hQcoe]
    ext m
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hmr
    · rfl
    · exact hcoeff m (by omega)

end Submission

end

-- IntegerHankel.lean
section



/-!
# The integrality dichotomy

Dimitrov's use of Pólya's theorem turns on a dichotomy for an **integer** power series: either its
Hankel determinants eventually vanish — in which case Kronecker's criterion makes the series
rational — or infinitely many are non-zero integers, hence of absolute value at least `1`.

The second branch is what forces `d(K) ≥ 1`: a determinant that cannot shrink below `1` contradicts
the decay that small polynomials on `K` would produce.

The content is small, but it isolates the one step where **integrality** enters an otherwise
analytic argument — the step that would fail over `ℝ`.
-/

open Matrix

namespace LeanEval.IntegerHankel

/-- The `k × k` Hankel matrix of an integer sequence. -/
def hankelZ (a : ℕ → ℤ) (k : ℕ) : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => a (i + j)

theorem hankelQ_eq_map (a : ℕ → ℤ) (k : ℕ) :
    Submission.hankel (fun n => ((a n : ℚ))) k = (hankelZ a k).map (fun z : ℤ => (z : ℚ)) := by
  ext i j
  simp [Submission.hankel, hankelZ]

theorem det_hankelQ (a : ℕ → ℤ) (k : ℕ) :
    (Submission.hankel (fun n => ((a n : ℚ))) k).det = ((hankelZ a k).det : ℚ) := by
  rw [hankelQ_eq_map]
  simpa using (RingHom.map_det (Int.castRingHom ℚ) (hankelZ a k)).symm

/-- A non-zero integer determinant has absolute value at least `1`. -/
theorem one_le_abs_det {a : ℕ → ℤ} {k : ℕ} (h : (hankelZ a k).det ≠ 0) :
    1 ≤ |(hankelZ a k).det| :=
  Int.one_le_abs (by simpa using h)

/-- **The dichotomy.** Either the rational generating function satisfies a linear recurrence — so
Kronecker's criterion applies and the series is rational — or integer Hankel determinants of
absolute value at least `1` occur arbitrarily late. -/
theorem recurrence_or_one_le_det (a : ℕ → ℤ) :
    (∃ r, ∃ c : Fin r → ℚ, ∀ n, ((a (n + r) : ℚ)) = ∑ t : Fin r, c t * ((a (n + t) : ℚ)))
      ∨ ∀ k₀ : ℕ, ∃ k, k₀ ≤ k ∧ 1 ≤ |(hankelZ a k).det| := by
  classical
  by_cases hall : ∀ k₀ : ℕ, ∃ k, k₀ ≤ k ∧ (hankelZ a k).det ≠ 0
  · refine Or.inr fun k₀ => ?_
    obtain ⟨k, hk, hne⟩ := hall k₀
    exact ⟨k, hk, one_le_abs_det hne⟩
  · push_neg at hall
    obtain ⟨k₀, hk₀⟩ := hall
    refine Or.inl ?_
    have hQ : ∀ k, k₀ ≤ k → (Submission.hankel (fun n => ((a n : ℚ))) k).det = 0 := by
      intro k hk
      rw [det_hankelQ]
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) (hk₀ k hk)
    obtain ⟨r, -, c, hc⟩ :=
      Submission.exists_recurrence_of_hankel_det_eventually (fun n => ((a n : ℚ))) k₀ hQ
    exact ⟨r, c, hc⟩

end LeanEval.IntegerHankel

end

-- PolyaEndgame.lean
section






/-!
# Pólya's endgame: geometric decay of the pairings forces a recurrence

The dichotomy of `IntegerHankel` says an integer sequence either satisfies a linear recurrence or has
Hankel determinants of absolute value `≥ 1` arbitrarily late. This file kills the second branch under
the hypothesis the analytic side produces:

  `‖pairing (pᵢ·pⱼ)‖ ≤ C·λ^{i+j}`   with monic `pᵢ` of degree `i` and `λ < 1`.

`HankelTransform` turns those pairings into the entries of a matrix with the **same determinant** as
the Hankel matrix, `DetDecay` (Hadamard) turns geometric entries into `(kC²)^k λ^{k(k−1)}`, and
`DetLimit` says that is eventually `< 1`. An integer determinant cannot be smaller than `1` without
being `0`.
-/

open Matrix Finset

namespace LeanEval.PolyaEndgame

open LeanEval.Pairing LeanEval.HankelTransform LeanEval.IntegerHankel

/-- The complex Hankel matrix of an integer sequence is the integer one, mapped. -/
theorem hankelC_eq_map (a : ℕ → ℤ) (k : ℕ) :
    hankelC (fun n => ((a n : ℤ) : ℂ)) k = (hankelZ a k).map (fun z : ℤ => (z : ℂ)) := by
  ext i j
  simp [hankelC, hankelZ]

theorem det_hankelC (a : ℕ → ℤ) (k : ℕ) :
    (hankelC (fun n => ((a n : ℤ) : ℂ)) k).det = (((hankelZ a k).det : ℤ) : ℂ) := by
  rw [hankelC_eq_map]
  simpa using (RingHom.map_det (Int.castRingHom ℂ) (hankelZ a k)).symm

/-- **Geometric decay of the Pólya pairings forces a linear recurrence.** -/
theorem exists_recurrence_of_decay {a : ℕ → ℤ} {p : ℕ → Polynomial ℂ}
    (hmonic : ∀ i, (p i).Monic) (hdeg : ∀ i, (p i).natDegree = i)
    {C lam : ℝ} (hC : 0 ≤ C) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hbound : ∀ i j : ℕ,
      ‖pairing (fun n => ((a n : ℤ) : ℂ)) (i + j + 1) (p i * p j)‖ ≤ C * lam ^ (i + j)) :
    ∃ r, ∃ c : Fin r → ℚ, ∀ n, ((a (n + r) : ℚ)) = ∑ t : Fin r, c t * ((a (n + t) : ℚ)) := by
  classical
  rcases recurrence_or_one_le_det a with h | h
  · exact h
  exfalso
  set aC : ℕ → ℂ := fun n => ((a n : ℤ) : ℂ) with haC
  obtain ⟨n₀, hn₀⟩ := LeanEval.DetLimit.eventually_lt_one hl0 hl1 hC
  obtain ⟨k, hk, hdet⟩ := h (n₀ + 1)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : n₀ ≤ n := by omega
  -- the transformed matrix
  set T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    coeffMat p (n + 1) * hankelC aC (n + 1) * (coeffMat p (n + 1))ᵀ with hT
  have hentry : ∀ i j : Fin (n + 1), ‖T i j‖ ≤ C * lam ^ ((i : ℕ) + (j : ℕ)) := by
    intro i j
    have hM : 2 * (n + 1) ≤ 2 * (n + 1) := le_refl _
    have h1 : T i j = pairing aC (2 * (n + 1)) (p i * p j) :=
      conj_apply_pairing aC hdeg hM i j
    have hdeglt : (p (i : ℕ) * p (j : ℕ)).natDegree < (i : ℕ) + (j : ℕ) + 1 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
      rw [hdeg, hdeg]
      omega
    have h2 : pairing aC ((i : ℕ) + (j : ℕ) + 1) (p i * p j)
        = pairing aC (2 * (n + 1)) (p i * p j) := by
      refine pairing_eq_of_lt aC _ hdeglt ?_
      have := i.2
      have := j.2
      omega
    rw [h1, ← h2]
    exact hbound i j
  -- Hadamard
  have hdec := LeanEval.DetDecay.norm_det_sq_le_closed T hC hl0 (le_of_lt hl1) hentry
  -- the determinant is the integer one
  have hdetT : T.det = (((hankelZ a (n + 1)).det : ℤ) : ℂ) := by
    rw [hT, det_conj aC hmonic hdeg (n + 1), det_hankelC]
  have hge : (1 : ℝ) ≤ ‖T.det‖ := by
    rw [hdetT]
    have h1 : ‖(((hankelZ a (n + 1)).det : ℤ) : ℂ)‖ = |((hankelZ a (n + 1)).det : ℤ)| := by
      rw [Complex.norm_intCast]
      simp
    rw [h1]
    exact_mod_cast hdet
  have hsq : (1 : ℝ) ≤ ‖T.det‖ ^ 2 := by nlinarith [hge, norm_nonneg T.det]
  have hlt := hn₀ n hn
  have hcast : (((n + 1 : ℕ) : ℝ) * C ^ 2) ^ (n + 1) * lam ^ ((n + 1) * n)
      = ((((n + 1) : ℕ) : ℝ) * C ^ 2) ^ (n + 1) * lam ^ ((n + 1) * ((n + 1) - 1)) := by
    congr 2
  rw [hcast] at hlt
  linarith [hdec, hsq, hlt]

/-! ### From the recurrence to the rational form the arithmetic side consumes -/

/-- A linear recurrence on the coefficients makes the series rational, in the form
`ArithContradiction` takes: `g·V = U` with `V ≠ 0`. -/
theorem exists_rational_of_recurrence {g : PowerSeries ℤ}
    (h : ∃ r, ∃ c : Fin r → ℚ, ∀ n,
      (((PowerSeries.coeff (n + r) g : ℤ) : ℚ)) = ∑ t : Fin r, c t * ((PowerSeries.coeff (n + t) g : ℤ) : ℚ)) :
    ∃ U V : Polynomial ℚ, V ≠ 0 ∧
      (PowerSeries.map (Int.castRingHom ℚ) g) * (V : PowerSeries ℚ) = (U : PowerSeries ℚ) := by
  obtain ⟨r, c, hrec⟩ := h
  obtain ⟨P, Q, hQ0, hQdeg, hPQ⟩ :=
    Submission.exists_polynomial_mul_eq_of_recurrence
      (fun n => ((PowerSeries.coeff n g : ℤ) : ℚ)) r c hrec
  have hmk : PowerSeries.mk (fun n => ((PowerSeries.coeff n g : ℤ) : ℚ))
      = PowerSeries.map (Int.castRingHom ℚ) g := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_map]
    simp
  have hQne : Q ≠ 0 := by
    intro hzero
    rw [hzero] at hQ0
    simp at hQ0
  exact ⟨P, Q, hQne, by rw [← hmk]; exact hPQ⟩

end LeanEval.PolyaEndgame

end

-- PairingDecay.lean
section





/-!
# The decay hypothesis, supplied

`PolyaEndgame` asks for monic polynomials `pₙ` of degree `n` with
`‖pairing (pᵢ·pⱼ)‖ ≤ C·λ^{i+j}` and `λ < 1`. This file produces them.

The polynomials are the Faber polynomials of the **rescaled** map `g_ρ`, so that the estimate holds
on the level curve `{(g w)⁻¹ : ‖w‖ = r''}` the residue transfer integrates over — the pole condition
is exactly `ρ < r''`, by injectivity of `g`. Then `CoeffResidue.norm_pairing_le` converts the
level-curve bound into a bound on the pairing, and the decay rate is `(ρ·‖G 0‖·r)⁻¹`.
-/

open Set Metric Complex Finset
open scoped Topology

namespace LeanEval.PairingDecay

open LeanEval.Faber LeanEval.FaberPole LeanEval.ResidueTransfer LeanEval.CoeffResidue
open LeanEval.TaylorRemainder LeanEval.Pairing

variable {g G : ℂ → ℂ}

/-- The level curve, as a compact set of reciprocals. -/
theorem isCompact_levelCurve (hd : Data g G) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    IsCompact ((fun w => (g w)⁻¹) '' sphere (0 : ℂ) s) := by
  refine (isCompact_sphere (0 : ℂ) s).image_of_continuousOn ?_
  refine ContinuousOn.inv₀ (hd.gd.continuousOn.mono (sphere_sub hs hs1)) ?_
  exact fun w hw => g_ne_zero hd hs hs1 hw

/-- **The decay bound.** -/
theorem exists_pairing_decay (hd : Data g G) (hginj : Set.InjOn g (ball (0 : ℂ) 1))
    {ρ s r : ℝ} (hρ0 : 0 < ρ) (hρs : ρ < s) (hs1 : s < 1) (hr : 0 < r) (hr1 : r < 1)
    {U : Set ℂ} (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hrange : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ U) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (hHc : ContinuousOn (fun w => H (g w)) (sphere (0 : ℂ) s))
    {M : ℝ} (hM : ∀ w ∈ sphere (0 : ℂ) s, ‖H (g w) * (g w)⁻¹ * deriv g w‖ ≤ M) :
    ∃ (p : ℕ → Polynomial ℂ) (C : ℝ), 0 ≤ C ∧ (∀ i, (p i).Monic) ∧ (∀ i, (p i).natDegree = i) ∧
      ∀ i j : ℕ, ‖pairing (coeff H) (i + j + 1) (p i * p j)‖
        ≤ C * ((‖G 0‖⁻¹ / (ρ * r)) ^ (i + j)) := by
  classical
  have hs0 : 0 < s := lt_trans hρ0 hρs
  have hρ1 : ρ < 1 := lt_trans hρs hs1
  have hsetup : Setup (gRho g ρ) (GRho G ρ) :=
    setup_rescale ⟨hd.gd, hd.Gd, hd.Gne, hd.gG⟩ hρ0 hρ1
  set Z : Set ℂ := (fun w => (g w)⁻¹) '' sphere (0 : ℂ) s with hZ
  have hZc : IsCompact Z := isCompact_levelCurve hd hs0 hs1
  have hZne : Z.Nonempty := by
    refine ⟨(g (s : ℂ))⁻¹, ⟨(s : ℂ), ?_, rfl⟩⟩
    simp only [mem_sphere_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs0]
  -- the pole condition: the rescaled image stops short of the level curve
  have hpole : ∀ z ∈ Z, ∀ w ∈ ball (0 : ℂ) 1, z * gRho g ρ w - 1 ≠ 0 := by
    rintro _ ⟨w'', hw'', rfl⟩ w hw hcon
    have hw''s : ‖w''‖ = s := by simpa [mem_sphere_iff_norm] using hw''
    have hgne : g w'' ≠ 0 := g_ne_zero hd hs0 hs1 hw''
    have hgeq : g ((ρ : ℂ) * w) = g w'' := by
      have h2 := sub_eq_zero.mp hcon
      rw [gRho] at h2
      field_simp at h2
      exact h2
    have hmem1 : (ρ : ℂ) * w ∈ ball (0 : ℂ) 1 := mapsTo_rho hρ0 hρ1 hw
    have hmem2 : w'' ∈ ball (0 : ℂ) 1 := sphere_sub hs0 hs1 hw''
    have heq := hginj hmem1 hmem2 hgeq
    have hnorm : ρ * ‖w‖ = s := by
      have hcg := congrArg (fun z : ℂ => ‖z‖) heq
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, hw''s] using hcg
    have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
    nlinarith [hnorm, hw1, hρ0, hρs]
  -- the Faber polynomials of the rescaled map, on that curve
  obtain ⟨C₀, hC₀, hfam⟩ := exists_monic_norm_le_of_pole hsetup hZc hZne hpole hr hr1
  choose p hmon hdeg hbd using hfam
  have hGρ : ‖GRho G ρ 0‖⁻¹ / r = ‖G 0‖⁻¹ / (ρ * r) := by
    rw [GRho_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, mul_inv]
    field_simp
  have hM0 : 0 ≤ M := by
    refine le_trans (norm_nonneg _) (hM (s : ℂ) ?_)
    simp only [mem_sphere_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs0]
  refine ⟨p, s * (M * C₀ ^ 2), by positivity, hmon, hdeg, fun i j => ?_⟩
  -- the level-curve bound for each factor
  have hcurve : ∀ n : ℕ, ∀ w ∈ sphere (0 : ℂ) s,
      ‖(p n).eval (g w)⁻¹‖ ≤ C₀ * (‖G 0‖⁻¹ / (ρ * r)) ^ n := by
    intro n w hw
    have hz : (g w)⁻¹ ∈ Z := ⟨w, hw, rfl⟩
    have h := hbd n _ hz
    rwa [hGρ] at h
  set lam : ℝ := ‖G 0‖⁻¹ / (ρ * r) with hlam
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    positivity
  have hS : ∀ w ∈ sphere (0 : ℂ) s,
      ‖(p i * p j).eval (g w)⁻¹‖ ≤ (C₀ * lam ^ i) * (C₀ * lam ^ j) := by
    intro w hw
    rw [Polynomial.eval_mul, norm_mul]
    exact mul_le_mul (hcurve i w hw) (hcurve j w hw) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hcurve i w hw))
  have hdegij : (p i * p j).natDegree < i + j + 1 := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    rw [hdeg, hdeg]
    omega
  have hpair := norm_pairing_le hd hs0 hs1 hUo h0 hrange hH hHc (p i * p j) hdegij hM hS
    (by positivity)
  refine hpair.trans (le_of_eq ?_)
  rw [hlam]
  ring

/-- **The Pólya conclusion, assembled**: if the Taylor coefficients of `H` are integers and the
rescaled conformal quantity is below `1`, the integer sequence satisfies a linear recurrence. -/
theorem exists_recurrence_of_conformal (hd : Data g G) (hginj : Set.InjOn g (ball (0 : ℂ) 1))
    {ρ s r : ℝ} (hρ0 : 0 < ρ) (hρs : ρ < s) (hs1 : s < 1) (hr : 0 < r) (hr1 : r < 1)
    {U : Set ℂ} (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hrange : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ U) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (hHc : ContinuousOn (fun w => H (g w)) (sphere (0 : ℂ) s))
    {M : ℝ} (hM : ∀ w ∈ sphere (0 : ℂ) s, ‖H (g w) * (g w)⁻¹ * deriv g w‖ ≤ M)
    {a : ℕ → ℤ} (hcoeff : ∀ k, TaylorRemainder.coeff H k = ((a k : ℤ) : ℂ))
    (hlam : ‖G 0‖⁻¹ / (ρ * r) < 1) :
    ∃ q, ∃ c : Fin q → ℚ, ∀ n, ((a (n + q) : ℚ)) = ∑ t : Fin q, c t * ((a (n + t) : ℚ)) := by
  obtain ⟨p, C, hC, hmon, hdeg, hbound⟩ :=
    exists_pairing_decay hd hginj hρ0 hρs hs1 hr hr1 hUo h0 hrange hH hHc hM
  refine LeanEval.PolyaEndgame.exists_recurrence_of_decay hmon hdeg hC (by positivity) hlam ?_
  intro i j
  have hfun : (fun n => ((a n : ℤ) : ℂ)) = TaylorRemainder.coeff H := by
    funext n
    exact (hcoeff n).symm
  rw [hfun]
  exact hbound i j

end LeanEval.PairingDecay

end

-- HoloInverse.lean
section


/-!
# The inverse of an injective holomorphic map is holomorphic

The Faber route to `d(K) ≤ c` runs the Cauchy estimate on the **level curves** of the Riemann map,
which are the images of circles under its inverse. So the inverse has to be holomorphic, and Mathlib
does not have that theorem.

**How the usual obstacle is avoided.** The textbook proof first shows an injective holomorphic map
has nowhere-vanishing derivative — which needs the local mapping degree, an `m`-th root, and a
counting argument. None of that is needed here. `deriv f` is analytic and not identically zero (the
Riemann map has `deriv f x₀ ≠ 0` at its base point and the domain is preconnected), so its zeros are
isolated by the identity theorem. The inverse is continuous by the open mapping theorem,
differentiable wherever `deriv f ≠ 0` by `HasDerivAt.of_local_left_inverse`, and therefore
differentiable at the remaining isolated points by **removable singularity**. The nonvanishing of
`deriv f` then comes out as a corollary rather than going in as a hypothesis.
-/

open Set Filter Metric Complex
open scoped Topology

namespace LeanEval.HoloInverse

variable {U V : Set ℂ} {f : ℂ → ℂ}

/-- An injective holomorphic map is not locally constant. -/
theorem not_eventually_const (hUo : IsOpen U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ¬ (∀ᶠ z in 𝓝 z₀, f z = f z₀) := by
  intro hconst
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hconst.and (hUo.mem_nhds hz₀))
  set z₁ : ℂ := z₀ + (ε / 2 : ℝ) with hz₁
  have hmem : z₁ ∈ ball z₀ ε := by
    simp only [hz₁, mem_ball, dist_eq, add_sub_cancel_left]
    simpa using by simpa [abs_of_pos, hε] using (half_lt_self hε)
  obtain ⟨heq, hmemU⟩ := hball hmem
  have : z₁ = z₀ := hinj hmemU hz₀ heq
  simp only [hz₁, add_eq_left, Complex.ofReal_eq_zero] at this
  linarith

/-- **The image of an open subset is open.** -/
theorem isOpen_image (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {W : Set ℂ} (hWo : IsOpen W) (hWU : W ⊆ U) : IsOpen (f '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzW, rfl⟩
  have hanz : AnalyticAt ℂ f z := (hf.analyticOnNhd hUo) z (hWU hzW)
  rcases hanz.eventually_constant_or_nhds_le_map_nhds with hconst | hmap
  · exact absurd hconst (not_eventually_const hUo hinj (hWU hzW))
  · exact hmap (image_mem_map (hWo.mem_nhds hzW))

/-- The inverse of a holomorphic bijection is continuous. -/
theorem continuousOn_invFunOn (hUo : IsOpen U) (hVo : IsOpen V) (hf : DifferentiableOn ℂ f U)
    (hbij : BijOn f U V) : ContinuousOn (Function.invFunOn f U) V := by
  set g := Function.invFunOn f U with hg
  have hleft : ∀ z ∈ U, g (f z) = z := hbij.injOn.leftInvOn_invFunOn
  have hright : ∀ w ∈ V, f (g w) = w := hbij.surjOn.rightInvOn_invFunOn
  have hmaps : ∀ w ∈ V, g w ∈ U := fun w hw => hbij.surjOn.mapsTo_invFunOn hw
  rw [continuousOn_open_iff hVo]
  intro t hto
  have hset : V ∩ g ⁻¹' t = f '' (U ∩ t) := by
    ext w
    constructor
    · rintro ⟨hwV, hwt⟩
      exact ⟨g w, ⟨hmaps w hwV, hwt⟩, hright w hwV⟩
    · rintro ⟨z, ⟨hzU, hzt⟩, rfl⟩
      exact ⟨hbij.mapsTo hzU, by simp only [mem_preimage, hleft z hzU]; exact hzt⟩
  rw [hset]
  exact isOpen_image hUo hf hbij.injOn (hUo.inter hto) inter_subset_left

/-- **The inverse of an injective holomorphic map is holomorphic.**

The hypothesis `deriv f x₀ ≠ 0` at a single point is all that is needed: it rules out
`deriv f ≡ 0`, and the identity theorem does the rest. -/
theorem differentiableOn_invFunOn (hUo : IsOpen U) (hUc : IsPreconnected U) (hVo : IsOpen V)
    (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U V)
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) (hd₀ : deriv f x₀ ≠ 0) :
    DifferentiableOn ℂ (Function.invFunOn f U) V := by
  set g := Function.invFunOn f U with hg
  have hright : ∀ w ∈ V, f (g w) = w := hbij.surjOn.rightInvOn_invFunOn
  have hmaps : ∀ w ∈ V, g w ∈ U := fun w hw => hbij.surjOn.mapsTo_invFunOn hw
  have hcont : ContinuousOn g V := continuousOn_invFunOn hUo hVo hf hbij
  have hcontAt : ∀ w ∈ V, ContinuousAt g w := fun w hw =>
    hcont.continuousAt (hVo.mem_nhds hw)
  have hderivAn : AnalyticOnNhd ℂ (deriv f) U := (hf.deriv hUo).analyticOnNhd hUo
  -- differentiability wherever the derivative of `f` does not vanish
  have hstep : ∀ w ∈ V, deriv f (g w) ≠ 0 → DifferentiableAt ℂ g w := by
    intro w hw hne
    have hfd : HasDerivAt f (deriv f (g w)) (g w) :=
      ((hf.differentiableAt (hUo.mem_nhds (hmaps w hw)))).hasDerivAt
    have hfg : ∀ᶠ y in 𝓝 w, f (g y) = y := by
      filter_upwards [hVo.mem_nhds hw] with y hy using hright y hy
    exact (HasDerivAt.of_local_left_inverse (hcontAt w hw) hfd hne hfg).differentiableAt
  -- the vanishing points are isolated, and there `g` has a removable singularity
  intro w₀ hw₀
  by_cases hne : deriv f (g w₀) ≠ 0
  · exact (hstep w₀ hw₀ hne).differentiableWithinAt
  push_neg at hne
  have hpunct : ∀ᶠ z in 𝓝[≠] (g w₀), deriv f z ≠ 0 := by
    rcases (hderivAn (g w₀) (hmaps w₀ hw₀)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := hderivAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (hmaps w₀ hw₀) h
      exact hd₀ (this hx₀)
    · exact h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpunct
  set B : Set ℂ := V ∩ g ⁻¹' (ball (g w₀) ε) with hB
  have hBo : IsOpen B := by
    have := (continuousOn_open_iff hVo).mp hcont (ball (g w₀) ε) isOpen_ball
    exact this
  have hw₀B : w₀ ∈ B := ⟨hw₀, by simp [hε]⟩
  have hBdiff : DifferentiableOn ℂ g (B \ {w₀}) := by
    intro w hw
    refine (hstep w hw.1.1 ?_).differentiableWithinAt
    have hginj : g w ≠ g w₀ := by
      intro hEq
      apply hw.2
      have : f (g w) = f (g w₀) := by rw [hEq]
      rw [hright w hw.1.1, hright w₀ hw₀] at this
      simp [this]
    exact hball ⟨hw.1.2, hginj⟩
  have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hBo.mem_nhds hw₀B)).mp ⟨hBdiff, hcontAt w₀ hw₀⟩
  exact ((this.differentiableAt (hBo.mem_nhds hw₀B))).differentiableWithinAt

/-- **Corollary: the derivative never vanishes.** -/
theorem deriv_ne_zero (hUo : IsOpen U) (hUc : IsPreconnected U) (hVo : IsOpen V)
    (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U V)
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) (hd₀ : deriv f x₀ ≠ 0) {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := by
  set g := Function.invFunOn f U with hg
  have hgd := differentiableOn_invFunOn hUo hUc hVo hf hbij hx₀ hd₀
  have hfz : f z ∈ V := hbij.mapsTo hz
  have hleft : g (f z) = z := hbij.injOn.leftInvOn_invFunOn hz
  intro hzero
  have h1 : HasDerivAt g (deriv g (f z)) (f z) :=
    (hgd.differentiableAt (hVo.mem_nhds hfz)).hasDerivAt
  have h2 : HasDerivAt f (deriv f (g (f z))) (g (f z)) := by
    rw [hleft]; exact (hf.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
  have h3 := h2.comp (f z) h1
  rw [hleft] at h3
  have heq : (fun y : ℂ => y) =ᶠ[𝓝 (f z)] (f ∘ g) := by
    filter_upwards [hVo.mem_nhds hfz] with y hy
    exact (hbij.surjOn.rightInvOn_invFunOn hy).symm
  have h5 : HasDerivAt (fun y : ℂ => y) (deriv f z * deriv g (f z)) (f z) :=
    h3.congr_of_eventuallyEq heq
  have := h5.unique (hasDerivAt_id (f z))
  rw [hzero, zero_mul] at this
  exact zero_ne_one this

end LeanEval.HoloInverse

end

-- DiscInverse.lean
section



/-!
# The Riemann map's inverse, read on the unit disc

The Faber construction lives on the disc side. This file packages the inverse `g` of a Riemann map
`f : U → ball 0 1` fixing the origin, together with the **normalised** inverse

  `G := dslope g 0`,  so that  `g w = w · G w`  and  `G 0 = (deriv f 0)⁻¹`.

`G` is holomorphic and **zero-free** on the whole disc — for `w ≠ 0` because `g` is injective and
`g 0 = 0`, and at the origin because `deriv f 0 · deriv g 0 = 1`. Zero-freeness is what lets negative
powers of `G` appear in the Faber integrand.

`‖G 0‖⁻¹ = ‖deriv f 0‖` is the conformal radius, so `G 0` is the quantity the whole estimate is
aimed at.
-/

open Set Filter Metric Complex
open scoped Topology

namespace LeanEval.DiscInverse

variable {U : Set ℂ} {f : ℂ → ℂ}

/-- The inverse of the Riemann map. -/
noncomputable def inv (f : ℂ → ℂ) (U : Set ℂ) : ℂ → ℂ := Function.invFunOn f U

/-- The normalised inverse: `g w = w · G w`, with `G 0 = deriv g 0`. -/
noncomputable def normInv (f : ℂ → ℂ) (U : Set ℂ) : ℂ → ℂ := dslope (inv f U) 0

theorem inv_mem (hbij : BijOn f U (ball 0 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    inv f U w ∈ U := hbij.surjOn.mapsTo_invFunOn hw

theorem f_inv (hbij : BijOn f U (ball 0 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    f (inv f U w) = w := hbij.surjOn.rightInvOn_invFunOn hw

theorem inv_f (hbij : BijOn f U (ball 0 1)) {z : ℂ} (hz : z ∈ U) : inv f U (f z) = z :=
  hbij.injOn.leftInvOn_invFunOn hz

theorem inv_zero (hbij : BijOn f U (ball 0 1)) (h0 : (0 : ℂ) ∈ U) (hf0 : f 0 = 0) :
    inv f U 0 = 0 := by
  have := inv_f hbij h0
  rwa [hf0] at this

theorem inv_ne_zero (hbij : BijOn f U (ball 0 1)) (h0 : (0 : ℂ) ∈ U) (hf0 : f 0 = 0)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hne : w ≠ 0) : inv f U w ≠ 0 := by
  intro hzero
  apply hne
  have : f (inv f U w) = f 0 := by rw [hzero]
  rw [f_inv hbij hw, hf0] at this
  exact this

theorem differentiableOn_inv (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U (ball 0 1))
    (h0 : (0 : ℂ) ∈ U) (hd0 : deriv f 0 ≠ 0) :
    DifferentiableOn ℂ (inv f U) (ball (0 : ℂ) 1) :=
  LeanEval.HoloInverse.differentiableOn_invFunOn hUo hUc isOpen_ball hf hbij h0 hd0

/-- `g w = w · G w` — the defining property of the normalised inverse. -/
theorem inv_eq_mul_normInv (hbij : BijOn f U (ball 0 1)) (h0 : (0 : ℂ) ∈ U) (hf0 : f 0 = 0)
    (w : ℂ) : inv f U w = w * normInv f U w := by
  rcases eq_or_ne w 0 with rfl | hne
  · simp [inv_zero hbij h0 hf0]
  · have hd : normInv f U w = inv f U w / w := by
      rw [normInv, dslope_of_ne _ hne, slope_def_field, inv_zero hbij h0 hf0]
      simp
    rw [hd, mul_comm, div_mul_cancel₀ _ hne]

theorem differentiableOn_normInv (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U (ball 0 1))
    (h0 : (0 : ℂ) ∈ U) (hd0 : deriv f 0 ≠ 0) :
    DifferentiableOn ℂ (normInv f U) (ball (0 : ℂ) 1) :=
  (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
    (differentiableOn_inv hUo hUc hf hbij h0 hd0)

/-- **The chain rule at the origin**: `deriv f 0 · G 0 = 1`. -/
theorem deriv_mul_normInv_zero (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U (ball 0 1))
    (h0 : (0 : ℂ) ∈ U) (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0) :
    deriv f 0 * normInv f U 0 = 1 := by
  have hg0 : inv f U 0 = 0 := inv_zero hbij h0 hf0
  have hgd : DifferentiableOn ℂ (inv f U) (ball (0 : ℂ) 1) :=
    differentiableOn_inv hUo hUc hf hbij h0 hd0
  have hmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 : HasDerivAt (inv f U) (deriv (inv f U) 0) 0 :=
    (hgd.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
  have h2 : HasDerivAt f (deriv f (inv f U 0)) (inv f U 0) := by
    rw [hg0]; exact (hf.differentiableAt (hUo.mem_nhds h0)).hasDerivAt
  have h3 := h2.comp 0 h1
  rw [hg0] at h3
  have heq : (fun y : ℂ => y) =ᶠ[𝓝 (0 : ℂ)] (f ∘ inv f U) := by
    filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
    exact (f_inv hbij hy).symm
  have h5 : HasDerivAt (fun y : ℂ => y) (deriv f 0 * deriv (inv f U) 0) 0 :=
    h3.congr_of_eventuallyEq heq
  have := h5.unique (hasDerivAt_id (0 : ℂ))
  rw [normInv, dslope_same]
  exact this

/-- **`G` is zero-free on the disc.** -/
theorem normInv_ne_zero (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U (ball 0 1))
    (h0 : (0 : ℂ) ∈ U) (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : normInv f U w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | hne
  · intro hzero
    have := deriv_mul_normInv_zero hUo hUc hf hbij h0 hf0 hd0
    rw [hzero, mul_zero] at this
    exact zero_ne_one this
  · intro hzero
    have := inv_eq_mul_normInv hbij h0 hf0 w
    rw [hzero, mul_zero] at this
    exact inv_ne_zero hbij h0 hf0 hw hne this

/-- The conformal radius, read off `G 0`. -/
theorem norm_normInv_zero (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U (ball 0 1))
    (h0 : (0 : ℂ) ∈ U) (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0) :
    ‖normInv f U 0‖ = ‖deriv f 0‖⁻¹ := by
  have h := deriv_mul_normInv_zero hUo hUc hf hbij h0 hf0 hd0
  have := congrArg norm h
  rw [norm_mul, norm_one] at this
  field_simp at this ⊢
  linarith [this]

end LeanEval.DiscInverse

end

-- FaberBound.lean
section





/-!
# From the Faber estimate to monic polynomials small on the hedgehog

`Faber` produces, for abstract disc data `g`, `G`, a monic polynomial of degree `n` with
`‖p_n(z)‖ ≤ A/B · (‖G 0‖⁻¹ / r)ⁿ`. This file supplies that data from the Riemann map of the inverted
complement and extracts the two constants by compactness:

* `A` bounds `g'/G` on the circle `|w| = r`;
* `B` is a **uniform positive lower bound** for `‖z·g(w) − 1‖` over `z ∈ K` and `|w| = r`. It is
  positive because `1/z` is never in the inverted complement, which is exactly the range of `g`.

Neither constant depends on `n`, so `limsup ‖p_n‖_K^{1/n} ≤ c/r` with `c = ‖deriv f 0‖` the
conformal radius — for every `r < 1`.
-/

open Set Metric Complex
open scoped Topology

namespace LeanEval.FaberBound

open LeanEval.Hedgehog LeanEval.InvertedComplement LeanEval.DiscInverse LeanEval.Faber

variable {ι : Type*} [Finite ι] {b : ι → ℂ} {f : ℂ → ℂ}

/-- The reciprocal of a hedgehog point is never in the inverted complement. -/
theorem inv_notMem_invCompl {z : ℂ} (hz : z ∈ hedgehog b) (hne : z ≠ 0) :
    z⁻¹ ∉ invCompl b := by
  rintro (h0 | hnot)
  · exact hne (by simpa [inv_eq_zero] using h0)
  · exact hnot (by rwa [inv_inv])

/-- Hence `z · g(w) ≠ 1` for every hedgehog point `z` and every `w` in the disc — the fact that
kills the first Faber integral. -/
theorem mul_inv_sub_one_ne_zero (hbij : Set.BijOn f (invCompl b) (ball 0 1))
    {z : ℂ} (hz : z ∈ hedgehog b) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    z * DiscInverse.inv f (invCompl b) w - 1 ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hne
  · simp
  · intro hcon
    have h1 : z * DiscInverse.inv f (invCompl b) w = 1 := sub_eq_zero.mp hcon
    have h2 : DiscInverse.inv f (invCompl b) w = z⁻¹ := by
      field_simp
      linear_combination h1
    exact inv_notMem_invCompl hz hne (h2 ▸ DiscInverse.inv_mem hbij hw)

/-- The Faber data, assembled from a conformal map of **any** domain containing the origin.

The hedgehog plays no part: all that is used is that `f` maps some open, preconnected `U ∋ 0`
conformally onto the disc. Stating it this way is what later lets the argument run on the inverted
complement of a *containing* star, whose conformal map is explicit, instead of on the hedgehog's
own — for which only an existence theorem is available. -/
theorem setup_of (U : Set ℂ) (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hfd : DifferentiableOn ℂ f U) (hbij : Set.BijOn f U (ball 0 1))
    (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0) :
    Faber.Setup (DiscInverse.inv f U) (DiscInverse.normInv f U) where
  gd := DiscInverse.differentiableOn_inv hUo hUc hfd hbij h0 hd0
  Gd := DiscInverse.differentiableOn_normInv hUo hUc hfd hbij h0 hd0
  Gne := fun w hw => DiscInverse.normInv_ne_zero hUo hUc hfd hbij h0 hf0 hd0 hw
  gG := DiscInverse.inv_eq_mul_normInv hbij h0 hf0

/-- The Faber data, assembled from the Riemann map. -/
theorem setup (hUo : IsOpen (invCompl b)) (hUc : IsPreconnected (invCompl b))
    (hfd : DifferentiableOn ℂ f (invCompl b)) (hbij : Set.BijOn f (invCompl b) (ball 0 1))
    (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0) :
    Faber.Setup (DiscInverse.inv f (invCompl b)) (DiscInverse.normInv f (invCompl b)) where
  gd := DiscInverse.differentiableOn_inv hUo hUc hfd hbij zero_mem_invCompl hd0
  Gd := DiscInverse.differentiableOn_normInv hUo hUc hfd hbij zero_mem_invCompl hd0
  Gne := fun w hw =>
    DiscInverse.normInv_ne_zero hUo hUc hfd hbij zero_mem_invCompl hf0 hd0 hw
  gG := DiscInverse.inv_eq_mul_normInv hbij zero_mem_invCompl hf0

/-- **Monic polynomials of every degree, uniformly small on the hedgehog.**

The constant `C` depends on `r` but not on `n`, so this says exactly
`limsup ‖p_n‖_K^{1/n} ≤ ‖deriv f 0‖ / r`. -/
theorem exists_monic_norm_le [Nonempty ι]
    (hUo : IsOpen (invCompl b)) (hUc : IsPreconnected (invCompl b))
    (hfd : DifferentiableOn ℂ f (invCompl b)) (hbij : Set.BijOn f (invCompl b) (ball 0 1))
    (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = n ∧
      ∀ z ∈ hedgehog b, ‖p.eval z‖ ≤ C * (‖deriv f 0‖ / r) ^ n := by
  classical
  set g := DiscInverse.inv f (invCompl b) with hg
  set G := DiscInverse.normInv f (invCompl b) with hG
  have hs : Faber.Setup g G := setup hUo hUc hfd hbij hf0 hd0
  have hsph : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := Faber.sphere_subset hr1 hr.le
  -- the numerator bound on the circle
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    ((Faber.differentiableOn_fint hs 0).continuousOn.mono hsph)
  -- the uniform positive lower bound on `‖z·g w − 1‖`
  have hKcpt : IsCompact (hedgehog b) := isCompact_hedgehog b
  have hprod : IsCompact (hedgehog b ×ˢ sphere (0 : ℂ) r) :=
    hKcpt.prod (isCompact_sphere (0 : ℂ) r)
  have hrmem : (r : ℂ) ∈ sphere (0 : ℂ) r := by
    simp only [mem_sphere_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  have hne : (hedgehog b ×ˢ sphere (0 : ℂ) r).Nonempty :=
    ⟨((0 : ℂ), (r : ℂ)), zero_mem_hedgehog b, hrmem⟩
  have hcont : ContinuousOn (fun p : ℂ × ℂ => ‖p.1 * g p.2 - 1‖)
      (hedgehog b ×ˢ sphere (0 : ℂ) r) := by
    refine ContinuousOn.norm (ContinuousOn.sub ?_ continuousOn_const)
    exact continuousOn_fst.mul ((hs.gd.continuousOn.mono hsph).comp continuousOn_snd
      fun p hp => hp.2)
  obtain ⟨q, hqmem, hqmin⟩ := hprod.exists_isMinOn hne hcont
  set B : ℝ := ‖q.1 * g q.2 - 1‖ with hB
  have hB0 : 0 < B := by
    rw [hB, norm_pos_iff, sub_ne_zero]
    intro hcon
    exact mul_inv_sub_one_ne_zero hbij hqmem.1 (hsph hqmem.2) (by rw [hcon]; ring)
  have hBle : ∀ z ∈ hedgehog b, ∀ w ∈ sphere (0 : ℂ) r, B ≤ ‖z * g w - 1‖ := by
    intro z hz w hw
    have bound := hqmin (Set.mk_mem_prod hz hw)
    exact bound
  refine ⟨max (A / B) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun n => ⟨Faber.faberPoly g G n r, Faber.faberPoly_monic g G n r,
      Faber.faberPoly_natDegree g G n r, fun z hz => ?_⟩⟩
  · have hzw : ∀ w ∈ ball (0 : ℂ) 1, z * g w - 1 ≠ 0 := fun w hw =>
      mul_inv_sub_one_ne_zero hbij hz hw
    have hnorm := Faber.norm_faberPoly_eval_le hs hr hr1 n hzw hA (hBle z hz) hB0
    rw [DiscInverse.norm_normInv_zero hUo hUc hfd hbij zero_mem_invCompl hf0 hd0,
      inv_inv] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end LeanEval.FaberBound

end

-- PolyaInstance.lean
section




/-!
# The Pólya conclusion, instantiated at the Riemann map

`PairingDecay` works with abstract disc-side data `g = w·G w`; here it is fed the actual inverse of
the Riemann map of the inverted complement, and the constants are chosen: with `c = ‖deriv f 0‖ < 1`,
take `ρ = r = (1+c)/2`, so that `ρ·r > c` — the inequality `(1−c)² > 0` — and `s = (ρ+1)/2` for the
contour. The two compactness bounds (the integrand on the contour) come from continuity on a sphere.

What comes out is the statement the arithmetic side consumes: **conformal radius below `1` forces the
integer coefficient sequence to satisfy a linear recurrence.**
-/

open Set Metric Complex
open scoped Topology

namespace LeanEval.PolyaInstance

open LeanEval.InvertedComplement LeanEval.DiscInverse LeanEval.ResidueTransfer
open LeanEval.TaylorRemainder LeanEval.PairingDecay

variable {ι : Type*} [Finite ι] {b : ι → ℂ} {f : ℂ → ℂ}

/-- The inverse of a conformal map is injective on the disc. -/
theorem injOn_inv_of {U : Set ℂ} (hbij : Set.BijOn f U (ball (0 : ℂ) 1)) :
    Set.InjOn (DiscInverse.inv f U) (ball (0 : ℂ) 1) := by
  intro w₁ h₁ w₂ h₂ heq
  have e₁ := DiscInverse.f_inv hbij h₁
  have e₂ := DiscInverse.f_inv hbij h₂
  rw [← e₁, ← e₂, heq]

/-- The inverse of the Riemann map is injective on the disc. -/
theorem injOn_inv (hbij : Set.BijOn f (invCompl b) (ball (0 : ℂ) 1)) :
    Set.InjOn (DiscInverse.inv f (invCompl b)) (ball (0 : ℂ) 1) := by
  intro w₁ h₁ w₂ h₂ heq
  have e₁ := DiscInverse.f_inv hbij h₁
  have e₂ := DiscInverse.f_inv hbij h₂
  rw [← e₁, ← e₂, heq]

/-- **The Pólya conclusion at any conformal map of a domain containing the origin.**

`U` here is not the hedgehog's own inverted complement: it is any open, preconnected `U ∋ 0` carried
conformally onto the disc with `‖f′(0)‖ < 1`, on which the continued series `H` is analytic. Taking
`U` to be the inverted complement of a *containing* set — whose conformal map is an explicit
formula — is what removes the need for an existence theorem. -/
theorem exists_recurrence_of_conformal_lt_one_of {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hfd : DifferentiableOn ℂ f U) (hbij : Set.BijOn f U (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0) (hc1 : ‖deriv f 0‖ < 1)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    {a : ℕ → ℤ} (hcoeff : ∀ k, TaylorRemainder.coeff H k = ((a k : ℤ) : ℂ)) :
    ∃ q, ∃ c : Fin q → ℚ, ∀ n, ((a (n + q) : ℚ)) = ∑ t : Fin q, c t * ((a (n + t) : ℚ)) := by
  classical
  set g : ℂ → ℂ := DiscInverse.inv f U with hg
  set G : ℂ → ℂ := DiscInverse.normInv f U with hG
  have hsetup : LeanEval.Faber.Setup g G :=
    LeanEval.FaberBound.setup_of U hUo hUc h0 hfd hbij hf0 hd0
  have hdata : Data g G := ⟨hsetup.gd, hsetup.Gd, hsetup.Gne, hsetup.gG⟩
  have hginj : Set.InjOn g (ball (0 : ℂ) 1) := injOn_inv_of hbij
  have hrange : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ U := fun w hw => DiscInverse.inv_mem hbij hw
  -- the constants
  set c : ℝ := ‖deriv f 0‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  set u : ℝ := (1 + c) / 2 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hu1 : u < 1 := by rw [hu]; linarith
  have huc : c < u * u := by
    rw [hu]
    nlinarith [sq_nonneg (1 - c)]
  set s : ℝ := (u + 1) / 2 with hs
  have hus : u < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  have hs0 : 0 < s := lt_trans hu0 hus
  have hG0 : ‖G 0‖ = ‖deriv f 0‖⁻¹ :=
    DiscInverse.norm_normInv_zero hUo hUc hfd hbij h0 hf0 hd0
  have hlam : ‖G 0‖⁻¹ / (u * u) < 1 := by
    rw [hG0, inv_inv, div_lt_one (by positivity)]
    exact huc
  have hsph : sphere (0 : ℂ) s ⊆ ball (0 : ℂ) 1 := sphere_sub hs0 hs1
  have hgc : ContinuousOn g (sphere (0 : ℂ) s) := hdata.gd.continuousOn.mono hsph
  have hgne : ∀ w ∈ sphere (0 : ℂ) s, g w ≠ 0 := fun w hw => g_ne_zero hdata hs0 hs1 hw
  have hHgc : ContinuousOn (fun w => H (g w)) (sphere (0 : ℂ) s) := by
    refine hH.continuousOn.comp hgc fun w hw => hrange w (hsph hw)
  have hderivc : ContinuousOn (deriv g) (sphere (0 : ℂ) s) :=
    (hdata.gd.deriv isOpen_ball).continuousOn.mono hsph
  have hcontint : ContinuousOn (fun w => H (g w) * (g w)⁻¹ * deriv g w) (sphere (0 : ℂ) s) :=
    (hHgc.mul (hgc.inv₀ hgne)).mul hderivc
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn hcontint
  exact exists_recurrence_of_conformal hdata hginj hu0 hus hs1 hu0 hu1 hUo h0
    hrange hH hHgc hM hcoeff hlam

/-- **The Pólya conclusion at the Riemann map.** -/
theorem exists_recurrence_of_conformal_lt_one {Mb : ℝ} (hMb : 0 < Mb) (hbb : ∀ j, ‖b j‖ ≤ Mb)
    (hUc : IsPreconnected (invCompl b))
    (hfd : DifferentiableOn ℂ f (invCompl b)) (hbij : Set.BijOn f (invCompl b) (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0) (hc1 : ‖deriv f 0‖ < 1)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (invCompl b))
    {a : ℕ → ℤ} (hcoeff : ∀ k, TaylorRemainder.coeff H k = ((a k : ℤ) : ℂ)) :
    ∃ q, ∃ c : Fin q → ℚ, ∀ n, ((a (n + q) : ℚ)) = ∑ t : Fin q, c t * ((a (n + t) : ℚ)) := by
  classical
  set U : Set ℂ := invCompl b with hU
  have hUo : IsOpen U := isOpen_invCompl b Mb hMb hbb
  set g : ℂ → ℂ := DiscInverse.inv f U with hg
  set G : ℂ → ℂ := DiscInverse.normInv f U with hG
  have hsetup : LeanEval.Faber.Setup g G :=
    LeanEval.FaberBound.setup hUo hUc hfd hbij hf0 hd0
  have hdata : Data g G := ⟨hsetup.gd, hsetup.Gd, hsetup.Gne, hsetup.gG⟩
  have hginj : Set.InjOn g (ball (0 : ℂ) 1) := injOn_inv hbij
  have hrange : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ U := fun w hw => DiscInverse.inv_mem hbij hw
  -- the constants
  set c : ℝ := ‖deriv f 0‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  set u : ℝ := (1 + c) / 2 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hu1 : u < 1 := by rw [hu]; linarith
  have huc : c < u * u := by
    rw [hu]
    nlinarith [sq_nonneg (1 - c)]
  set s : ℝ := (u + 1) / 2 with hs
  have hus : u < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  have hs0 : 0 < s := lt_trans hu0 hus
  -- the norm of `G 0`
  have hG0 : ‖G 0‖ = ‖deriv f 0‖⁻¹ :=
    DiscInverse.norm_normInv_zero hUo hUc hfd hbij zero_mem_invCompl hf0 hd0
  have hlam : ‖G 0‖⁻¹ / (u * u) < 1 := by
    rw [hG0, inv_inv, div_lt_one (by positivity)]
    exact huc
  -- the integrand is bounded on the contour
  have hsph : sphere (0 : ℂ) s ⊆ ball (0 : ℂ) 1 := sphere_sub hs0 hs1
  have hgc : ContinuousOn g (sphere (0 : ℂ) s) := hdata.gd.continuousOn.mono hsph
  have hgne : ∀ w ∈ sphere (0 : ℂ) s, g w ≠ 0 := fun w hw => g_ne_zero hdata hs0 hs1 hw
  have hHgc : ContinuousOn (fun w => H (g w)) (sphere (0 : ℂ) s) := by
    refine hH.continuousOn.comp hgc fun w hw => hrange w (hsph hw)
  have hderivc : ContinuousOn (deriv g) (sphere (0 : ℂ) s) :=
    (hdata.gd.deriv isOpen_ball).continuousOn.mono hsph
  have hcontint : ContinuousOn (fun w => H (g w) * (g w)⁻¹ * deriv g w) (sphere (0 : ℂ) s) :=
    (hHgc.mul (hgc.inv₀ hgne)).mul hderivc
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn hcontint
  exact exists_recurrence_of_conformal hdata hginj hu0 hus hs1 hu0 hu1 hUo zero_mem_invCompl
    hrange hH hHgc hM hcoeff hlam

end LeanEval.PolyaInstance

end

-- RationalSquare.lean
section


/-!
# Rationality forces the square

Dimitrov's endgame: the series `g = √(P₂P₄)` is rational, and its square is a *polynomial*, so the
polynomial is a perfect square. In a UFD that is one divisibility step — `V² ∣ U²` gives `V ∣ U` —
and then the cancellation is immediate.

Combined with `SquaringLemma.eq_of_irreducible_of_mul_eq_sq` (`P·R = Q²` with `P` irreducible forces
`R = P`) this is what turns rationality into `P₄ = P₂`.
-/

open Polynomial PowerSeries

namespace LeanEval.RationalSquare

variable {F : Type*} [Field F]

/-- **A rational power series whose square is a polynomial has a polynomial square root.** -/
theorem eq_sq_of_rational {g : PowerSeries F} {C U V : Polynomial F} (hV : V ≠ 0)
    (hC : g ^ 2 = (C : PowerSeries F))
    (hUV : g * (V : PowerSeries F) = (U : PowerSeries F)) :
    ∃ W : Polynomial F, C = W ^ 2 := by
  have hsq : ((C * V ^ 2 : Polynomial F) : PowerSeries F)
      = ((U ^ 2 : Polynomial F) : PowerSeries F) := by
    push_cast
    calc (C : PowerSeries F) * (V : PowerSeries F) ^ 2
        = g ^ 2 * (V : PowerSeries F) ^ 2 := by rw [hC]
      _ = (g * (V : PowerSeries F)) ^ 2 := by ring
      _ = (U : PowerSeries F) ^ 2 := by rw [hUV]
  have hpoly : C * V ^ 2 = U ^ 2 := Polynomial.coe_inj.mp hsq
  have hdvd : V ^ 2 ∣ U ^ 2 := ⟨C, by linear_combination -hpoly⟩
  obtain ⟨W, hW⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hdvd
  refine ⟨W, ?_⟩
  have hcancel : C * V ^ 2 = W ^ 2 * V ^ 2 := by
    rw [hpoly, hW]
    ring
  exact mul_right_cancel₀ (pow_ne_zero 2 hV) hcancel

/-! ### Transporting the square across `reverse` -/

/-- `reverse` is an involution on polynomials with nonzero constant coefficient. -/
theorem reverse_reverse {R : Type*} [Semiring R] {f : R[X]} (h : f.coeff 0 ≠ 0) :
    f.reverse.reverse = f := by
  have hnat : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree,
      Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero h]
    simp
  have hstep : f.reverse.reverse = Polynomial.reflect f.natDegree f.reverse := by
    rw [Polynomial.reverse, hnat]
  rw [hstep, Polynomial.reverse]
  ext i
  simp

/-- If the reverse of `S` is a square, so is `S`. -/
theorem eq_sq_of_reverse_eq_sq {R : Type*} [CommRing R] [NoZeroDivisors R] {S W : R[X]}
    (hS : S.coeff 0 ≠ 0) (h : S.reverse = W ^ 2) : S = (W.reverse) ^ 2 := by
  have hrev : S.reverse.reverse = (W ^ 2).reverse := by rw [h]
  rw [reverse_reverse hS, sq, Polynomial.reverse_mul_of_domain, ← sq] at hrev
  exact hrev

end LeanEval.RationalSquare

end

-- SquaringLemma.lean
section






/-!
# The squaring lemma (Dimitrov, Lemma 2.3)

* If a finite multiset `M` of nonzero elements of a field is stable under squaring
  (`M.map (·^2) = M`), then every element of `M` is a root of unity: squaring is a surjective
  self-map of the finite set of elements, hence a permutation of finite order `k`, and
  `β^(2^k) = β`.
* If `P` is irreducible and `P * R = Q²` with `R` monic of the same degree as `P`, then `R = P`.
* Consequently, if the polynomial with roots `xᵢ⁴` equals the one with roots `xᵢ²`, all the
  (nonzero) `xᵢ` are roots of unity.

No Galois theory is used (Dimitrov's proof iterates a Galois automorphism; here the permutation
of the finite root set does the same job).
-/

open Polynomial

namespace Submission

section Squaring

variable {F : Type*} [Field F]

/-- **Squaring lemma.** A finite multiset of nonzero elements stable under squaring consists of
roots of unity. -/
theorem isOfFinOrder_of_multiset_map_sq_eq {M : Multiset F}
    (hM : M.map (fun z => z ^ 2) = M) {β : F} (hβ : β ∈ M) (h0 : β ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ β ^ k = 1 := by
  classical
  set S := M.toFinset with hS
  -- squaring maps `S` to itself
  have hmaps : ∀ z ∈ S, z ^ 2 ∈ S := by
    intro z hz
    rw [hS, Multiset.mem_toFinset] at hz ⊢
    rw [← hM]
    exact Multiset.mem_map_of_mem _ hz
  set f : S → S := fun z => ⟨z.1 ^ 2, hmaps z.1 z.2⟩ with hf
  -- and surjectively
  have hsurj : Function.Surjective f := by
    intro ⟨γ, hγ⟩
    rw [hS, Multiset.mem_toFinset, ← hM, Multiset.mem_map] at hγ
    obtain ⟨z, hz, hzγ⟩ := hγ
    exact ⟨⟨z, by rw [hS, Multiset.mem_toFinset]; exact hz⟩, Subtype.ext hzγ⟩
  have hbij : Function.Bijective f := Finite.surjective_iff_bijective.mp hsurj
  set π : Equiv.Perm S := Equiv.ofBijective f hbij with hπ
  obtain ⟨k, hk, hπk⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite π)
  -- `π ^ k` raises to the power `2 ^ k`
  have hpow : ∀ (j : ℕ) (z : S), ((π ^ j) z).1 = z.1 ^ (2 ^ j) := by
    intro j
    induction j with
    | zero => intro z; simp
    | succ j ih =>
      intro z
      rw [pow_succ, Equiv.Perm.mul_apply, ih, hπ, Equiv.ofBijective_apply, hf]
      simp only
      rw [← pow_mul, pow_succ, mul_comm]
  have hβS : β ∈ S := by rw [hS, Multiset.mem_toFinset]; exact hβ
  have h1 := hpow k ⟨β, hβS⟩
  rw [hπk, Equiv.Perm.one_apply] at h1
  -- `β ^ (2 ^ k) = β` with `β ≠ 0`
  refine ⟨2 ^ k - 1, ?_, ?_⟩
  · have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  · have h2 : β ^ (2 ^ k - 1) * β = β := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow), ← h1]
    exact mul_right_cancel₀ h0 (by rw [h2, one_mul])

/-- If `P` is irreducible, `R` is monic of the same degree, and `P * R` is a square, then
`R = P`. -/
theorem eq_of_irreducible_of_mul_eq_sq {P R Q : F[X]} (hP : Irreducible P) (hPm : P.Monic)
    (hRm : R.Monic) (hdeg : R.natDegree = P.natDegree) (h : P * R = Q ^ 2) : R = P := by
  have hprime : Prime P := hP.prime
  have hPQ : P ∣ Q := hprime.dvd_of_dvd_pow (h ▸ dvd_mul_right P R)
  obtain ⟨T, hT⟩ := hPQ
  have hP0 : P ≠ 0 := hPm.ne_zero
  have hR : R = P * T ^ 2 := by
    have : P * R = P * (P * T ^ 2) := by rw [h, hT]; ring
    exact mul_left_cancel₀ hP0 this
  have hdvd : P ∣ R := ⟨T ^ 2, hR⟩
  exact eq_of_monic_of_dvd_of_natDegree_le hPm hRm hdvd hdeg.le

/-- If the polynomial with roots `xᵢ⁴` equals the polynomial with roots `xᵢ²`, every nonzero
`xᵢ` is a root of unity. -/
theorem isOfFinOrder_of_prod_X_sub_C_pow_four_eq_two {σ : Type*} [Fintype σ] (x : σ → F)
    (h : ∏ i, (X - C (x i ^ 4)) = ∏ i, (X - C (x i ^ 2))) (i : σ) (hi : x i ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ x i ^ k = 1 := by
  classical
  set M : Multiset F := Finset.univ.val.map fun i => x i ^ 2 with hMdef
  have hmm : ∀ m, ∏ i, (X - C (x i ^ m)) =
      ((Finset.univ.val.map fun i => x i ^ m).map fun a => X - C a).prod := by
    intro m
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hroots := congrArg Polynomial.roots h
  rw [hmm 4, hmm 2, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hroots
  have hM : M.map (fun z => z ^ 2) = M := by
    rw [hMdef, Multiset.map_map, ← hroots]
    congr 1
    funext j
    simp only [Function.comp]
    ring
  have hβ : x i ^ 2 ∈ M := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨k, hk, hk'⟩ := isOfFinOrder_of_multiset_map_sq_eq hM hβ (pow_ne_zero 2 hi)
  exact ⟨2 * k, by omega, by rw [pow_mul, hk']⟩

end Squaring

end Submission

end

-- Endgame.lean
section




/-!
# The endgame: rationality forces `P₄ = P₂`, and `α` is a root of unity

Dimitrov's Lemma 2.3, assembled. If the series `√(P₂P₄)` is rational then `P₂P₄` is a perfect
square; with `P₂` irreducible and `P₄` monic of the same degree, `eq_of_irreducible_of_mul_eq_sq`
forces `P₄ = P₂`; and the squaring lemma then says every root is a root of unity.

The `reverse` bookkeeping is real but shallow: the series lives in `ℤ[[1/X]]`, so the polynomial
identity it produces is about the reversed polynomials, and `reverse` is an involution on
polynomials with nonzero constant coefficient.
-/

open Polynomial PowerSeries

namespace LeanEval.Endgame

variable {F : Type*} [Field F]

/-- **Rationality forces `P₄ = P₂`.** -/
theorem eq_of_rational {P₂ P₄ : F[X]} (h2 : P₂.Monic) (h4 : P₄.Monic) (hirr : Irreducible P₂)
    (hdeg : P₄.natDegree = P₂.natDegree) (h20 : P₂.coeff 0 ≠ 0) (h40 : P₄.coeff 0 ≠ 0)
    {g : PowerSeries F} (hg : g ^ 2 = ((P₂.reverse * P₄.reverse : F[X]) : PowerSeries F))
    {U V : F[X]} (hV : V ≠ 0) (hUV : g * (V : PowerSeries F) = (U : PowerSeries F)) :
    P₄ = P₂ := by
  obtain ⟨W, hW⟩ := LeanEval.RationalSquare.eq_sq_of_rational hV hg hUV
  have hrev : (P₂ * P₄).reverse = W ^ 2 := by
    rw [Polynomial.reverse_mul_of_domain]
    exact hW
  have hzero : (P₂ * P₄).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero h20 h40
  have hsq : P₂ * P₄ = (W.reverse) ^ 2 :=
    LeanEval.RationalSquare.eq_sq_of_reverse_eq_sq hzero hrev
  exact Submission.eq_of_irreducible_of_mul_eq_sq hirr h2 h4 hdeg hsq

/-- **The roots are roots of unity.** -/
theorem exists_pow_eq_one {σ : Type*} [Fintype σ] {x : σ → F} {P₂ P₄ : F[X]}
    (hP₂ : P₂ = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 2)))
    (hP₄ : P₄ = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 4)))
    (heq : P₄ = P₂) (i : σ) (hi : x i ≠ 0) : ∃ k : ℕ, 0 < k ∧ x i ^ k = 1 := by
  refine Submission.isOfFinOrder_of_prod_X_sub_C_pow_four_eq_two x ?_ i hi
  rw [← hP₂, ← hP₄, heq]

end LeanEval.Endgame

end

-- RootOfUnity.lean
section


/-!
# From a root of unity among the conjugates to `α` itself

The squaring lemma produces `x^k = 1` for a **root of the minimal polynomial**, not for `α`. The
step back is the usual one: the minimal polynomial of `α` over `ℚ` is irreducible and has `x` as a
root, so it *is* the minimal polynomial of `x`; `x^k = 1` makes it divide `X^k − 1`; and `α`, being
a root of it, satisfies `α^k = 1`.
-/

open Polynomial

namespace LeanEval.RootOfUnity

variable {K : Type*} [Field K] [NumberField K]

/-- The complex image of the integer minimal polynomial is the complex image of the rational one. -/
theorem map_minpoly_eq {α : K} (hα : IsIntegral ℤ α) :
    (minpoly ℤ α).map (Int.castRingHom ℂ)
      = (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
  have hmin : minpoly ℚ α = (minpoly ℤ α).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα
  rw [hmin, Polynomial.map_map]
  congr 1

/-- A root of the minimal polynomial is nonzero when `α` is. -/
theorem root_ne_zero {α : K} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0) {x : ℂ}
    (hx : ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval x = 0) : x ≠ 0 := by
  intro hzero
  subst hzero
  have hint : IsIntegral ℚ α := hα.tower_top
  rw [map_minpoly_eq hα] at hx
  have hcoeff : (minpoly ℚ α).coeff 0 = 0 := by
    have h0 : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).eval 0
        = algebraMap ℚ ℂ ((minpoly ℚ α).coeff 0) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rw [h0] at hx
    exact (map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp hx
  obtain ⟨q, hq⟩ : Polynomial.X ∣ minpoly ℚ α := Polynomial.X_dvd_iff.mpr hcoeff
  have hmne : minpoly ℚ α ≠ 0 := minpoly.ne_zero hint
  have hqne : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact hmne hq
  have haeval : (Polynomial.aeval α) q = 0 := by
    have hz := minpoly.aeval ℚ α
    rw [hq, map_mul] at hz
    simp only [Polynomial.aeval_X] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hα0
    · exact h
  have hdeg := minpoly.degree_le_of_ne_zero ℚ α hqne haeval
  have hdegN : (minpoly ℚ α).natDegree ≤ q.natDegree :=
    Polynomial.natDegree_le_natDegree hdeg
  have hsplit : (minpoly ℚ α).natDegree = q.natDegree + 1 := by
    rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hqne, Polynomial.natDegree_X]
    omega
  omega

/-- **From `x^k = 1` for a conjugate to `IsOfFinOrder α`.** -/
theorem isOfFinOrder_of_root_pow_eq_one {α : K} (hα : IsIntegral ℤ α) {x : ℂ}
    (hx : ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval x = 0) {k : ℕ} (hk : 0 < k)
    (hxk : x ^ k = 1) : IsOfFinOrder α := by
  have hint : IsIntegral ℚ α := hα.tower_top
  have hirr : Irreducible (minpoly ℚ α) := minpoly.irreducible hint
  have hmon : (minpoly ℚ α).Monic := minpoly.monic hint
  have haeval : (Polynomial.aeval x) (minpoly ℚ α) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← map_minpoly_eq hα]
    exact hx
  -- the minimal polynomial of `α` is the minimal polynomial of `x`
  have hxmin : minpoly ℚ x = minpoly ℚ α :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
  -- and it divides `X^k − 1`
  have hdvd : minpoly ℚ α ∣ (Polynomial.X ^ k - 1 : ℚ[X]) := by
    rw [← hxmin]
    refine minpoly.dvd ℚ x ?_
    simp [hxk]
  obtain ⟨S, hS⟩ := hdvd
  have hpow : α ^ k = 1 := by
    have := minpoly.aeval ℚ α
    have hzero : (Polynomial.aeval α) (Polynomial.X ^ k - 1 : ℚ[X]) = 0 := by
      rw [hS, map_mul, this, zero_mul]
    have h2 : α ^ k - 1 = 0 := by simpa using hzero
    exact sub_eq_zero.mp h2
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hpow⟩

end LeanEval.RootOfUnity

end

-- SymmetricIntegrality.lean
section




/-!
# Symmetric functions of the roots of a polynomial over the base ring

If `x : σ → S` (say the roots of a polynomial in a splitting field `S` of an `R`-polynomial) has
all its elementary symmetric functions in the image of `R`, then every *symmetric* polynomial
expression in `x` lies in the image of `R` (fundamental theorem of symmetric polynomials).

Consequences used for Dimitrov's proof of Schinzel–Zassenhaus:
* if `P.map (algebraMap R S) = ∏ᵢ (X − C (x i))` then the elementary symmetric functions of `x`
  lie in `R`;
* hence for every `m` the polynomial `∏ᵢ (X − C (x i ^ m))` is the image of a polynomial over `R`
  (the polynomial "`P_m`" whose roots are the `m`-th powers of the roots of `P`).
-/

open MvPolynomial Polynomial

namespace Submission

variable {σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S] [Algebra R S]

/-- If the elementary symmetric functions of `x` lie in (the image of) `R`, so does every
symmetric polynomial expression in `x`. -/
theorem aeval_mem_range_of_isSymmetric (x : σ → S)
    (hx : ∀ k, aeval x (esymm σ R k) ∈ Set.range (algebraMap R S))
    {p : MvPolynomial σ R} (hp : p.IsSymmetric) :
    aeval x p ∈ Set.range (algebraMap R S) := by
  classical
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := σ) R (n := Fintype.card σ) le_rfl ⟨p, hp⟩
  have hpq : p = aeval (fun i : Fin (Fintype.card σ) => esymm σ R (i + 1)) q := by
    rw [← esymmAlgHom_apply, hq]
  choose y hy using fun i : Fin (Fintype.card σ) => hx (i + 1)
  rw [hpq, ← AlgHom.comp_apply, comp_aeval]
  have hfun : (fun i : Fin (Fintype.card σ) => aeval x (esymm σ R (i + 1))) =
      fun i => algebraMap R S (y i) := by
    funext i; exact (hy i).symm
  rw [hfun]
  refine ⟨aeval y q, ?_⟩
  rw [map_aeval]
  simp [aeval_eq_eval₂Hom]

/-- Substituting `Xᵢ ↦ Xᵢ ^ m` preserves symmetry. -/
theorem IsSymmetric.aeval_X_pow {p : MvPolynomial σ R} (hp : p.IsSymmetric) (m : ℕ) :
    (aeval (fun i => X i ^ m : σ → MvPolynomial σ R) p).IsSymmetric := by
  intro e
  rw [← AlgHom.comp_apply, comp_aeval]
  simp only [map_pow, rename_X]
  have : (fun i : σ => (X (e i) : MvPolynomial σ R) ^ m) =
      (fun i => X i ^ m) ∘ e := rfl
  rw [this, ← aeval_rename, hp e]

/-- The elementary symmetric functions of the `m`-th powers of `x` are symmetric in `x`. -/
theorem aeval_esymm_pow_mem_range (x : σ → S)
    (hx : ∀ k, aeval x (esymm σ R k) ∈ Set.range (algebraMap R S)) (m k : ℕ) :
    aeval (fun i => x i ^ m) (esymm σ R k) ∈ Set.range (algebraMap R S) := by
  have h := aeval_mem_range_of_isSymmetric x hx (IsSymmetric.aeval_X_pow (esymm_isSymmetric σ R k) m)
  rw [← AlgHom.comp_apply, comp_aeval] at h
  simpa [MvPolynomial.aeval_X] using h

/-- If `P` maps to `∏ᵢ (X − C (x i))`, the elementary symmetric functions of `x` lie in `R`. -/
theorem aeval_esymm_mem_range_of_map_eq_prod (x : σ → S) (P : R[X])
    (hP : P.map (algebraMap R S) = ∏ i, (Polynomial.X - Polynomial.C (x i))) (k : ℕ) :
    aeval x (esymm σ R k) ∈ Set.range (algebraMap R S) := by
  classical
  set n := Fintype.card σ with hn
  have hcard : Multiset.card (Finset.univ.val.map x) = n := by simp [hn]
  by_cases hk : k ≤ n
  · have hcoeff := congrArg (fun q => q.coeff (n - k)) hP
    simp only [Polynomial.coeff_map] at hcoeff
    have hmm : Multiset.map (fun i => Polynomial.X - Polynomial.C (x i)) Finset.univ.val =
        (Finset.univ.val.map x).map (fun t => Polynomial.X - Polynomial.C t) := by
      rw [Multiset.map_map]; rfl
    rw [Finset.prod_eq_multiset_prod, hmm,
      Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; omega), hcard,
      show n - (n - k) = k by omega, ← aeval_esymm_eq_multiset_esymm (σ := σ) (R := R)] at hcoeff
    refine ⟨(-1) ^ k * P.coeff (n - k), ?_⟩
    rw [map_mul, map_pow, map_neg, map_one, hcoeff, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul]
    simp
  · refine ⟨0, ?_⟩
    rw [map_zero, aeval_esymm_eq_multiset_esymm, Multiset.esymm,
      Multiset.powersetCard_eq_empty _ (by rw [hcard]; omega)]
    simp

/-- **Integrality of `P_m`.** If the elementary symmetric functions of `x` lie in `R`, then
`∏ᵢ (X − C (x i ^ m))` is the image of a polynomial over `R`. -/
theorem exists_map_eq_prod_X_sub_C_pow [Nontrivial S] (x : σ → S)
    (hx : ∀ k, aeval x (esymm σ R k) ∈ Set.range (algebraMap R S)) (m : ℕ) :
    ∃ Q : R[X], Q.map (algebraMap R S) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ m)) := by
  classical
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  intro j
  set n := Fintype.card σ with hn
  have hcard : Multiset.card (Finset.univ.val.map fun i => x i ^ m) = n := by simp [hn]
  have hmm : Multiset.map (fun i => Polynomial.X - Polynomial.C (x i ^ m)) Finset.univ.val =
      (Finset.univ.val.map fun i => x i ^ m).map (fun t => Polynomial.X - Polynomial.C t) := by
    rw [Multiset.map_map]; rfl
  rw [Finset.prod_eq_multiset_prod, hmm]
  by_cases hj : j ≤ n
  · rw [Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; omega), hcard,
      ← aeval_esymm_eq_multiset_esymm (σ := σ) (R := R)]
    obtain ⟨r, hr⟩ := aeval_esymm_pow_mem_range x hx m (n - j)
    exact ⟨(-1) ^ (n - j) * r, by rw [map_mul, map_pow, map_neg, map_one, hr]⟩
  · refine ⟨0, ?_⟩
    rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt]
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
    omega

end Submission

end

-- ModFourCongruence.lean
section



/-!
# The Arnold–Smyth congruence `P₄ ≡ P₂ (mod 4)`

For `x : σ → S` whose elementary symmetric functions are integers, the elementary symmetric
functions of the fourth powers `x⁴` and of the squares `x²` are integers that agree modulo `4`
(Dimitrov, Lemma 2.1, after Arnold and Smyth). Two ingredients:

* **Power sums.** Newton's identities give, for integers `e₁, …, e₄`,
  `s₂ = e₁² − 2e₂` and `s₄ = e₁⁴ − 4e₁²e₂ + 2e₂² + 4e₁e₃ − 4e₄`, so `s₄ ≡ s₂ (mod 4)` because
  `e₁⁴ ≡ e₁²` and `2e₂² ≡ −2e₂ (mod 4)` for integers.
* **Symmetric powers.** `eₖ(x⁴) = s₄(y)` and `eₖ(x²) = s₂(y)` where `y` runs over the products
  `∏ᵢ∈ₜ xᵢ` for `k`-subsets `t`; the elementary symmetric functions of `y` are symmetric in `x`,
  hence integers.
-/

open MvPolynomial Finset

namespace Submission

section PowerSums

variable {τ S : Type*} [Fintype τ] [CommRing S]

/-- Integer arithmetic: `e₁⁴ − e₁² ≡ 0 (mod 4)`. -/
lemma four_dvd_pow_four_sub_sq (e : ℤ) : (4 : ℤ) ∣ e ^ 4 - e ^ 2 := by
  rcases Int.even_or_odd' e with ⟨a, rfl | rfl⟩
  · exact ⟨4 * a ^ 4 - a ^ 2, by ring⟩
  · exact ⟨(2 * a + 1) ^ 2 * (a ^ 2 + a), by ring⟩

/-- Integer arithmetic: `2e₂² + 2e₂ ≡ 0 (mod 4)`. -/
lemma four_dvd_two_mul_sq_add_two_mul (e : ℤ) : (4 : ℤ) ∣ 2 * e ^ 2 + 2 * e := by
  rcases Int.even_or_odd' e with ⟨b, rfl | rfl⟩
  · exact ⟨2 * b ^ 2 + b, by ring⟩
  · exact ⟨2 * b ^ 2 + 3 * b + 1, by ring⟩

/-- Newton's identities, unfolded for `k ≤ 4`, evaluated at `y`. -/
lemma aeval_psum_four_two (y : τ → S) :
    aeval y (psum τ ℤ 2) = aeval y (esymm τ ℤ 1) ^ 2 - 2 * aeval y (esymm τ ℤ 2) ∧
    aeval y (psum τ ℤ 4) = aeval y (esymm τ ℤ 1) ^ 4
      - 4 * aeval y (esymm τ ℤ 1) ^ 2 * aeval y (esymm τ ℤ 2)
      + 2 * aeval y (esymm τ ℤ 2) ^ 2
      + 4 * aeval y (esymm τ ℤ 1) * aeval y (esymm τ ℤ 3)
      - 4 * aeval y (esymm τ ℤ 4) := by
  classical
  have h1 : (∑ i, y i) = aeval y (esymm τ ℤ 1) := by
    rw [esymm_one]; simp
  have h2 := congrArg (aeval y) (psum_eq_mul_esymm_sub_sum τ ℤ 2 (by norm_num))
  have h3 := congrArg (aeval y) (psum_eq_mul_esymm_sub_sum τ ℤ 3 (by norm_num))
  have h4 := congrArg (aeval y) (psum_eq_mul_esymm_sub_sum τ ℤ 4 (by norm_num))
  have s2 : ({a ∈ antidiagonal 2 | a.1 ∈ Set.Ioo 0 2} : Finset (ℕ × ℕ)) = {(1, 1)} := by decide
  have s3 : ({a ∈ antidiagonal 3 | a.1 ∈ Set.Ioo 0 3} : Finset (ℕ × ℕ)) =
      {(1, 2), (2, 1)} := by decide
  have s4 : ({a ∈ antidiagonal 4 | a.1 ∈ Set.Ioo 0 4} : Finset (ℕ × ℕ)) =
      {(1, 3), (2, 2), (3, 1)} := by decide
  rw [s2] at h2
  rw [s3] at h3
  rw [s4] at h4
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    Finset.sum_empty, Finset.sum_singleton, Finset.sum_insert, Finset.mem_singleton,
    Finset.mem_insert, Prod.mk.injEq] at h2 h3 h4
  simp only [Nat.cast_ofNat, Nat.cast_one, sub_zero] at h2 h3 h4
  norm_num at h2 h3 h4
  constructor
  · rw [h2, h1]; ring
  · rw [h4, h3, h2, h1]; ring

/-- **Power-sum congruence.** If the elementary symmetric functions of `y` are integers, then
`s₄(y)` and `s₂(y)` are integers congruent modulo `4`. -/
theorem exists_int_psum_four_two (y : τ → S)
    (hy : ∀ k, aeval y (esymm τ ℤ k) ∈ Set.range (algebraMap ℤ S)) :
    ∃ A B : ℤ, (A : S) = aeval y (psum τ ℤ 4) ∧ (B : S) = aeval y (psum τ ℤ 2) ∧
      (4 : ℤ) ∣ A - B := by
  obtain ⟨e1, he1⟩ := hy 1
  obtain ⟨e2, he2⟩ := hy 2
  obtain ⟨e3, he3⟩ := hy 3
  obtain ⟨e4, he4⟩ := hy 4
  obtain ⟨hs2, hs4⟩ := aeval_psum_four_two y
  simp only [algebraMap_int_eq, Int.coe_castRingHom] at he1 he2 he3 he4
  refine ⟨e1 ^ 4 - 4 * e1 ^ 2 * e2 + 2 * e2 ^ 2 + 4 * e1 * e3 - 4 * e4, e1 ^ 2 - 2 * e2, ?_, ?_, ?_⟩
  · rw [hs4, ← he1, ← he2, ← he3, ← he4]; push_cast; ring
  · rw [hs2, ← he1, ← he2]; push_cast; ring
  · have h := dvd_add (four_dvd_pow_four_sub_sq e1) (four_dvd_two_mul_sq_add_two_mul e2)
    have h' := dvd_sub h (dvd_mul_right (4 : ℤ) (e1 ^ 2 * e2 - e1 * e3 + e4))
    have heq : e1 ^ 4 - 4 * e1 ^ 2 * e2 + 2 * e2 ^ 2 + 4 * e1 * e3 - 4 * e4 - (e1 ^ 2 - 2 * e2) =
        e1 ^ 4 - e1 ^ 2 + (2 * e2 ^ 2 + 2 * e2) - 4 * (e1 ^ 2 * e2 - e1 * e3 + e4) := by ring
    rw [heq]; exact h'

end PowerSums

section SymmetricPowers

variable {σ S : Type*} [Fintype σ] [CommRing S]

/-- The `k`-subsets of `σ`. -/
abbrev KSubsets (σ : Type*) (k : ℕ) := {s : Finset σ // s.card = k}

/-- The permutation of `k`-subsets induced by a permutation of `σ`. -/
def kSubsetsPerm (k : ℕ) (e : Equiv.Perm σ) : Equiv.Perm (KSubsets σ k) :=
  Equiv.subtypeEquiv e.finsetCongr (fun s => by simp)

/-- The product monomial `∏ᵢ∈ₜ Xᵢ` attached to a `k`-subset `t`. -/
noncomputable def subsetProd (k : ℕ) (t : KSubsets σ k) : MvPolynomial σ ℤ := ∏ i ∈ t.1, X i

lemma rename_subsetProd (k : ℕ) (e : Equiv.Perm σ) (t : KSubsets σ k) :
    rename e (subsetProd k t) = subsetProd k (kSubsetsPerm k e t) := by
  simp only [subsetProd, map_prod, rename_X, kSubsetsPerm, Equiv.subtypeEquiv_apply,
    Equiv.finsetCongr_apply]
  rw [Finset.prod_map]
  rfl

/-- A symmetric polynomial in the subset products is symmetric in `σ`. -/
lemma isSymmetric_aeval_subsetProd (k : ℕ) {p : MvPolynomial (KSubsets σ k) ℤ}
    (hp : p.IsSymmetric) : (aeval (subsetProd k) p).IsSymmetric := by
  intro e
  rw [← AlgHom.comp_apply, comp_aeval]
  simp only [rename_subsetProd]
  have : (fun t => subsetProd k (kSubsetsPerm k e t)) = subsetProd k ∘ (kSubsetsPerm k e) := rfl
  rw [this, ← aeval_rename, hp]

/-- `eₖ(xᵐ) = sₘ(y)` for `y` the subset products of `x`. -/
lemma aeval_esymm_pow_eq_aeval_psum (x : σ → S) (k m : ℕ) :
    aeval (fun i => x i ^ m) (esymm σ ℤ k) =
      aeval (fun t : KSubsets σ k => ∏ i ∈ t.1, x i) (psum (KSubsets σ k) ℤ m) := by
  rw [esymm_eq_sum_subtype, psum]
  simp only [map_sum, map_prod, map_pow, aeval_X, Finset.prod_pow]

/-- **Arnold–Smyth congruence, symmetric-function form.** If the elementary symmetric functions
of `x` are integers, then `eₖ(x⁴)` and `eₖ(x²)` are integers congruent modulo `4`. -/
theorem exists_int_esymm_pow_four_two (x : σ → S)
    (hx : ∀ k, aeval x (esymm σ ℤ k) ∈ Set.range (algebraMap ℤ S)) (k : ℕ) :
    ∃ A B : ℤ, (A : S) = aeval (fun i => x i ^ 4) (esymm σ ℤ k) ∧
      (B : S) = aeval (fun i => x i ^ 2) (esymm σ ℤ k) ∧ (4 : ℤ) ∣ A - B := by
  classical
  set y : KSubsets σ k → S := fun t => ∏ i ∈ t.1, x i with hy_def
  have hy : ∀ j, aeval y (esymm (KSubsets σ k) ℤ j) ∈ Set.range (algebraMap ℤ S) := by
    intro j
    have h := aeval_mem_range_of_isSymmetric x hx
      (isSymmetric_aeval_subsetProd k (esymm_isSymmetric (KSubsets σ k) ℤ j))
    rw [← AlgHom.comp_apply, comp_aeval] at h
    have hfun : (fun t => aeval x (subsetProd k t)) = y := by
      funext t
      simp [hy_def, subsetProd, map_prod, aeval_X]
    rw [hfun] at h
    exact h
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_int_psum_four_two y hy
  exact ⟨A, B, by rw [hA, aeval_esymm_pow_eq_aeval_psum], by rw [hB, aeval_esymm_pow_eq_aeval_psum],
    hAB⟩

end SymmetricPowers

section Polynomials

open Polynomial

variable {σ S : Type*} [Fintype σ] [CommRing S] [Nontrivial S] [CharZero S]

/-- Coefficients of `∏ᵢ (X − C (x i ^ m))` are `(−1)^(n−j) · e_{n−j}(xᵐ)`. -/
lemma coeff_prod_X_sub_C_pow (x : σ → S) (m j : ℕ) (hj : j ≤ Fintype.card σ) :
    (∏ i, (Polynomial.X - Polynomial.C (x i ^ m))).coeff j =
      (-1) ^ (Fintype.card σ - j) * aeval (fun i => x i ^ m) (esymm σ ℤ (Fintype.card σ - j)) := by
  classical
  have hcard : Multiset.card (Finset.univ.val.map fun i => x i ^ m) = Fintype.card σ := by simp
  have hmm : Multiset.map (fun i => Polynomial.X - Polynomial.C (x i ^ m)) Finset.univ.val =
      (Finset.univ.val.map fun i => x i ^ m).map (fun t => Polynomial.X - Polynomial.C t) := by
    rw [Multiset.map_map]; rfl
  rw [Finset.prod_eq_multiset_prod, hmm, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; omega),
    hcard, ← aeval_esymm_eq_multiset_esymm (σ := σ) (R := ℤ)]

/-- **Arnold–Smyth congruence, polynomial form.** If the elementary symmetric functions of `x`
are integers, then the integer polynomials `P₂`, `P₄` with roots `x²`, `x⁴` satisfy
`P₄ ≡ P₂ (mod 4)` coefficientwise. -/
theorem exists_int_polys_pow_four_two_congr (x : σ → S)
    (hx : ∀ k, aeval x (esymm σ ℤ k) ∈ Set.range (algebraMap ℤ S)) :
    ∃ P₂ P₄ : ℤ[X],
      P₂.map (Int.castRingHom S) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 2)) ∧
      P₄.map (Int.castRingHom S) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 4)) ∧
      ∀ j, (4 : ℤ) ∣ P₄.coeff j - P₂.coeff j := by
  classical
  obtain ⟨P₂, hP₂⟩ := exists_map_eq_prod_X_sub_C_pow x hx 2
  obtain ⟨P₄, hP₄⟩ := exists_map_eq_prod_X_sub_C_pow x hx 4
  refine ⟨P₂, P₄, hP₂, hP₄, fun j => ?_⟩
  set n := Fintype.card σ with hn
  have hc₂ := congrArg (fun q => q.coeff j) hP₂
  have hc₄ := congrArg (fun q => q.coeff j) hP₄
  simp only [Polynomial.coeff_map, algebraMap_int_eq, Int.coe_castRingHom] at hc₂ hc₄
  by_cases hj : j ≤ n
  · obtain ⟨A, B, hA, hB, hAB⟩ := exists_int_esymm_pow_four_two x hx (n - j)
    rw [coeff_prod_X_sub_C_pow x 4 j hj, ← hA] at hc₄
    rw [coeff_prod_X_sub_C_pow x 2 j hj, ← hB] at hc₂
    have h₄ : P₄.coeff j = (-1) ^ (n - j) * A := by
      apply Int.cast_injective (α := S); push_cast; exact hc₄
    have h₂ : P₂.coeff j = (-1) ^ (n - j) * B := by
      apply Int.cast_injective (α := S); push_cast; exact hc₂
    rw [h₄, h₂, ← mul_sub]
    exact Dvd.dvd.mul_left hAB _
  · have hdeg : ∀ m, (∏ i, (Polynomial.X - Polynomial.C (x i ^ m))).coeff j = 0 := by
      intro m
      have hcard : Multiset.card (Finset.univ.val.map fun i => x i ^ m) = n := by simp [hn]
      have hmm : Multiset.map (fun i => Polynomial.X - Polynomial.C (x i ^ m)) Finset.univ.val =
          (Finset.univ.val.map fun i => x i ^ m).map (fun t => Polynomial.X - Polynomial.C t) := by
        rw [Multiset.map_map]; rfl
      rw [Finset.prod_eq_multiset_prod, hmm, Polynomial.coeff_eq_zero_of_natDegree_lt]
      rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
      omega
    rw [hdeg] at hc₂ hc₄
    have h₄ : P₄.coeff j = 0 := by exact_mod_cast hc₄
    have h₂ : P₂.coeff j = 0 := by exact_mod_cast hc₂
    rw [h₄, h₂, sub_zero]
    exact dvd_zero _

end Polynomials

end Submission

end

-- SqrtIntegrality.lean
section




/-!
# 2-adic integrality of square roots of power series

The formal power series `√(1 + 4X)` has integer coefficients: explicitly
`√(1 + 4X) = 1 + 2 X · C(-X)` where `C` is the Catalan generating function, because
`C(X)² X + 1 = C(X)`. Consequently, if `Q ∈ ℤ⟦X⟧` has `Q(0) = 1` and is a perfect square
modulo `4`, i.e. `Q = U² + 4V` with `U(0) = 1`, then `Q` has a square root in `1 + X ℤ⟦X⟧`.

This is Proposition 2.2 of V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on
polynomials* (2019); the Catalan route replaces the binomial-series argument there.
-/

open PowerSeries

namespace Submission

/-- The Catalan generating function with integer coefficients. -/
noncomputable def catalanZ : ℤ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

theorem catalanZ_sq_mul_X_add_one : catalanZ ^ 2 * X + 1 = catalanZ := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simpa [catalanZ, map_add, map_mul, map_pow, PowerSeries.map_X] using h

/-- `√(1 + 4X) = 1 + 2 X C(-X)` as an integer power series. -/
noncomputable def sqrtOneAddFourX : ℤ⟦X⟧ := 1 + 2 * X * rescale (-1) catalanZ

theorem sqrtOneAddFourX_sq : sqrtOneAddFourX ^ 2 = 1 + 4 * X := by
  have h := congrArg (rescale (-1 : ℤ)) catalanZ_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, rescale_neg_one_X] at h
  unfold sqrtOneAddFourX
  linear_combination (-4 * X) * h

@[simp] theorem constantCoeff_sqrtOneAddFourX : constantCoeff sqrtOneAddFourX = 1 := by
  simp [sqrtOneAddFourX]

/-- **Dimitrov, Prop. 2.2.** If `Q = U² + 4V` with `U(0) = 1` (so `Q(0) = 1` and `Q` is a
square mod `4`), then `Q` has a square root in `1 + X ℤ⟦X⟧`. -/
theorem exists_sq_eq_of_sq_add_four_mul (U V : ℤ⟦X⟧) (hU : constantCoeff U = 1)
    (hV : constantCoeff V = 0) :
    ∃ g : ℤ⟦X⟧, g ^ 2 = U ^ 2 + 4 * V ∧ constantCoeff g = 1 := by
  set Uinv := invOfUnit U 1 with hUinv
  have hUU : U * Uinv = 1 := mul_invOfUnit U 1 (by simpa using hU)
  set W := V * Uinv ^ 2 with hW
  have hWc : constantCoeff W = 0 := by simp [hW, hV]
  have hsub : HasSubst W := HasSubst.of_constantCoeff_zero' hWc
  refine ⟨U * subst W sqrtOneAddFourX, ?_, ?_⟩
  · have h1 : subst W (sqrtOneAddFourX ^ 2) = subst W ((1 : ℤ⟦X⟧) + 4 * X) := by
      rw [sqrtOneAddFourX_sq]
    rw [subst_pow hsub, subst_add hsub, subst_mul hsub, subst_X hsub] at h1
    have h4 : subst W (4 : ℤ⟦X⟧) = 4 := by
      have : (4 : ℤ⟦X⟧) = C 4 := by simp
      rw [this, subst_C]; simp
    have h1' : subst W (1 : ℤ⟦X⟧) = 1 := by
      have : (1 : ℤ⟦X⟧) = C 1 := by simp
      rw [this, subst_C]; simp
    rw [h4, h1'] at h1
    calc (U * subst W sqrtOneAddFourX) ^ 2 = U ^ 2 * subst W sqrtOneAddFourX ^ 2 := by ring
      _ = U ^ 2 * (1 + 4 * W) := by rw [h1]
      _ = U ^ 2 + 4 * V * (U * Uinv) ^ 2 := by rw [hW]; ring
      _ = U ^ 2 + 4 * V := by rw [hUU]; ring
  · have hS₀ : constantCoeff (2 * X * rescale (-1 : ℤ) catalanZ) = 0 := by simp
    have h0 : constantCoeff (subst W (2 * X * rescale (-1 : ℤ) catalanZ)) = 0 :=
      constantCoeff_subst_eq_zero hWc _ hS₀
    have h1' : subst W (1 : ℤ⟦X⟧) = 1 := by
      have : (1 : ℤ⟦X⟧) = C 1 := by simp
      rw [this, subst_C]; simp
    rw [map_mul, hU, one_mul]
    unfold sqrtOneAddFourX
    rw [subst_add hsub, h1', map_add, h0]
    simp

end Submission
end

-- AlphaSeries.lean
section



/-!
# The integer power series of Dimitrov's argument

`ModFourCongruence` gives integer polynomials `P₂`, `P₄` with

  `P₂ ↦ ∏(X − αᵢ²)` , `P₄ ↦ ∏(X − αᵢ⁴)` , `P₄ ≡ P₂ (mod 4)` .

Reversing them gives power series with constant term `1`, and the congruence says their quotient is
`1 + 4W`. `SqrtIntegrality` extracts an honest square root in `ℤ⟦X⟧`:

  `g² · reverse P₂ = reverse P₄` ,  `g(0) = 1` .

`g` is the series whose Hankel determinants Dimitrov's argument bounds two ways — from below because
they are integers, from above because `g` continues analytically off the inverted hedgehog.

The only real work is dividing by `4` inside `ℤ⟦X⟧`, done coefficientwise on a series already known
to be `4`-divisible.
-/

open Polynomial PowerSeries

namespace LeanEval.AlphaSeries

/-- A power series all of whose coefficients are divisible by `4` is `4` times a series. -/
theorem exists_eq_four_mul {S : ℤ⟦X⟧} (h : ∀ n, (4 : ℤ) ∣ PowerSeries.coeff n S) :
    ∃ W : ℤ⟦X⟧, S = 4 * W := by
  refine ⟨PowerSeries.mk fun n => PowerSeries.coeff n S / 4, ?_⟩
  ext n
  rw [show ((4 : ℤ⟦X⟧)) = PowerSeries.C 4 by simp, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk]
  exact (Int.mul_ediv_cancel' (h n)).symm

/-- **The square root of the product of the reversed polynomials.**

`P₄ ≡ P₂ (mod 4)` gives `reverse P₂ · reverse P₄ = (reverse P₂)² + 4V`, which is exactly the shape
`SqrtIntegrality` consumes. This is Dimitrov's `√(P₂P₄) ∈ ℤ[[1/X]]`. -/
theorem exists_sqrt_product {P₂ P₄ : ℤ[X]} (h2 : P₂.Monic) (h4 : P₄.Monic)
    (hdeg : P₂.natDegree = P₄.natDegree)
    (hcong : ∀ j, (4 : ℤ) ∣ P₄.coeff j - P₂.coeff j) :
    ∃ g : ℤ⟦X⟧, constantCoeff g = 1 ∧
      g ^ 2 = (P₂.reverse : ℤ⟦X⟧) * (P₄.reverse : ℤ⟦X⟧) := by
  set A : ℤ⟦X⟧ := (P₂.reverse : ℤ⟦X⟧) with hA
  set B : ℤ⟦X⟧ := (P₄.reverse : ℤ⟦X⟧) with hB
  have hcoeffA : ∀ n, PowerSeries.coeff n A = P₂.coeff (revAt P₂.natDegree n) := by
    intro n
    rw [hA, Polynomial.coeff_coe, Polynomial.coeff_reverse]
  have hcoeffB : ∀ n, PowerSeries.coeff n B = P₄.coeff (revAt P₂.natDegree n) := by
    intro n
    rw [hB, Polynomial.coeff_coe, Polynomial.coeff_reverse, hdeg]
  have hA0 : constantCoeff A = 1 := by
    have h := hcoeffA 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at h
    rw [h, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact h2
  have hB0 : constantCoeff B = 1 := by
    have h := hcoeffB 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at h
    rw [h, revAt_le (Nat.zero_le _), Nat.sub_zero, hdeg]
    exact h4
  -- the difference is divisible by four
  have hdiff : ∀ n, (4 : ℤ) ∣ PowerSeries.coeff n (B - A) := by
    intro n
    rw [map_sub, hcoeffA n, hcoeffB n]
    exact hcong _
  obtain ⟨D, hD⟩ := exists_eq_four_mul hdiff
  have hD0 : constantCoeff D = 0 := by
    have hc : constantCoeff (B - A) = 0 := by rw [map_sub, hA0, hB0, sub_self]
    rw [hD, map_mul] at hc
    have h4c : constantCoeff (4 : ℤ⟦X⟧) = 4 := rfl
    rw [h4c] at hc
    omega
  have hV0 : constantCoeff (A * D) = 0 := by rw [map_mul, hD0, mul_zero]
  obtain ⟨g, hg2, hg0⟩ := Submission.exists_sq_eq_of_sq_add_four_mul A (A * D) hA0 hV0
  refine ⟨g, hg0, ?_⟩
  rw [hg2]
  have hBA : B = A + 4 * D := by
    have : B - A = 4 * D := hD
    linear_combination this
  rw [hBA]
  ring

end LeanEval.AlphaSeries

end

-- AlphaPolys.lean
section





/-!
# From `α` to the integer series

The arithmetic side of Dimitrov's argument runs on the roots of the **minimal polynomial** of `α`
over `ℤ`, not on the embeddings: the elementary symmetric functions of those roots are, up to sign,
the coefficients of an integer polynomial, so the integrality hypothesis that
`SymmetricIntegrality` and `ModFourCongruence` consume is immediate. (The hedgehog is unaffected:
it depends only on the *set* of conjugate values, and the roots of the minimal polynomial and the
images of the embeddings are the same set.)

Chaining that with `AlphaSeries` produces the object the Hankel argument runs on: an integer power
series `g` with `g(0) = 1` and `g² · reverse P₂ = reverse P₄`.
-/

open Polynomial PowerSeries MvPolynomial

namespace LeanEval.AlphaPolys

/-- `List.ofFn` of a function of the entries is the map. -/
theorem ofFn_get_map {α β : Type*} (l : List α) (f : α → β) :
    (List.ofFn fun i : Fin l.length => f (l.get i)) = l.map f := by simp

/-- Enumerate the complex roots of a monic integer polynomial. -/
theorem exists_root_enum {P : ℤ[X]} (hP : P.Monic) :
    ∃ (d : ℕ) (x : Fin d → ℂ),
      P.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i)) := by
  classical
  set Q : ℂ[X] := P.map (Int.castRingHom ℂ) with hQ
  have hQm : Q.Monic := hP.map _
  have hsplit : Q = (Q.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits Q) hQm
  set l : List ℂ := Q.roots.toList with hl
  have hcoe : Q.roots = (l : Multiset ℂ) := (Multiset.coe_toList Q.roots).symm
  have hlist := ofFn_get_map l (fun a => Polynomial.X - Polynomial.C a)
  refine ⟨l.length, fun i => l.get i, ?_⟩
  rw [hsplit, hcoe, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn, hlist]

/-- **The integer data attached to `α`.** -/
theorem exists_alpha_data {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IsIntegral ℤ α) :
    ∃ (d : ℕ) (x : Fin d → ℂ) (P₂ P₄ : ℤ[X]) (g : ℤ⟦X⟧),
      (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i)) ∧
      P₂.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 2)) ∧
      P₄.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 4)) ∧
      constantCoeff g = 1 ∧
      g ^ 2 = (P₂.reverse : ℤ⟦X⟧) * (P₄.reverse : ℤ⟦X⟧) := by
  classical
  have hmon : (minpoly ℤ α).Monic := minpoly.monic hα
  obtain ⟨d, x, hx⟩ := exists_root_enum hmon
  -- the elementary symmetric functions of the roots are integers
  have hesymm : ∀ k, aeval x (esymm (Fin d) ℤ k) ∈ Set.range (algebraMap ℤ ℂ) := by
    intro k
    exact Submission.aeval_esymm_mem_range_of_map_eq_prod x (minpoly ℤ α) hx k
  obtain ⟨P₂, P₄, hP₂, hP₄, hcong⟩ :=
    Submission.exists_int_polys_pow_four_two_congr x hesymm
  -- both are monic of the same degree
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by
    simpa using hab
  have hmon2 : P₂.Monic := by
    refine (Function.Injective.monic_map_iff hinj).mpr ?_
    rw [hP₂]
    exact monic_prod_X_sub_C (fun i => x i ^ 2) Finset.univ
  have hmon4 : P₄.Monic := by
    refine (Function.Injective.monic_map_iff hinj).mpr ?_
    rw [hP₄]
    exact monic_prod_X_sub_C (fun i => x i ^ 4) Finset.univ
  have hdeg : P₂.natDegree = P₄.natDegree := by
    have h2 : P₂.natDegree = d := by
      rw [← Polynomial.natDegree_map_eq_of_injective hinj, hP₂,
        Polynomial.natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have h4 : P₄.natDegree = d := by
      rw [← Polynomial.natDegree_map_eq_of_injective hinj, hP₄,
        Polynomial.natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [h2, h4]
  obtain ⟨g, hg0, hg⟩ := LeanEval.AlphaSeries.exists_sqrt_product hmon2 hmon4 hdeg hcong
  exact ⟨d, x, P₂, P₄, g, hx, hP₂, hP₄, hg0, hg⟩

end LeanEval.AlphaPolys

end

-- ArithContradiction.lean
section





/-!
# The arithmetic contradiction

Assembling the arithmetic side: if the integer series `g = √(P₂P₄)` is **rational**, then `α` is a
root of unity. Everything here is transport — `ℤ → ℚ` for the polynomial algebra, `ℤ → ℂ` for the
roots — around the three real steps proved elsewhere (`Endgame.eq_of_rational`,
`Endgame.exists_pow_eq_one`, `RootOfUnity.isOfFinOrder_of_root_pow_eq_one`).
-/

open Polynomial PowerSeries

namespace LeanEval.ArithContradiction

/-- `reverse` commutes with a ring map on monic polynomials. -/
theorem map_reverse_of_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R →+* S} {P : R[X]}
    (hP : P.Monic) : (P.reverse).map f = (P.map f).reverse := by
  have hdeg : (P.map f).natDegree = P.natDegree := hP.natDegree_map f
  rw [Polynomial.reverse, Polynomial.reverse, hdeg]
  ext i
  simp [Polynomial.coeff_reflect, Polynomial.coeff_map]

/-- The constant coefficient of `∏ (X − aᵢ)` is nonzero when the `aᵢ` are. -/
theorem prod_coeff_zero_ne_zero {d : ℕ} {a : Fin d → ℂ} (ha : ∀ i, a i ≠ 0) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
  exact ha i

variable {K : Type*} [Field K] [NumberField K]

/-- **Rationality of the series forces `α` to be a root of unity.** -/
theorem isOfFinOrder_of_rational {α : K} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0)
    {d : ℕ} (hd : 0 < d) {x : Fin d → ℂ} {P₂ P₄ : ℤ[X]} {g : ℤ⟦X⟧}
    (hmp : (minpoly ℤ α).map (Int.castRingHom ℂ)
      = ∏ i, (Polynomial.X - Polynomial.C (x i)))
    (hP₂ : P₂.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 2)))
    (hP₄ : P₄.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 4)))
    (h2m : P₂.Monic) (h4m : P₄.Monic) (hdeg : P₄.natDegree = P₂.natDegree)
    (hg2 : g ^ 2 = (P₂.reverse : ℤ⟦X⟧) * (P₄.reverse : ℤ⟦X⟧))
    (hirr : Irreducible (P₂.map (Int.castRingHom ℚ)))
    {U V : ℚ[X]} (hV : V ≠ 0)
    (hUV : (PowerSeries.map (Int.castRingHom ℚ) g) * (V : PowerSeries ℚ)
      = (U : PowerSeries ℚ)) :
    IsOfFinOrder α := by
  classical
  -- the roots are nonzero
  have hroot : ∀ i, ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval (x i) = 0 := by
    intro i
    rw [hmp, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp
  have hxne : ∀ i, x i ≠ 0 := fun i =>
    LeanEval.RootOfUnity.root_ne_zero hα hα0 (hroot i)
  -- transport to `ℚ`
  set P₂q : ℚ[X] := P₂.map (Int.castRingHom ℚ) with hP₂q
  set P₄q : ℚ[X] := P₄.map (Int.castRingHom ℚ) with hP₄q
  have h2mq : P₂q.Monic := h2m.map _
  have h4mq : P₄q.Monic := h4m.map _
  have hdegq : P₄q.natDegree = P₂q.natDegree := by
    rw [hP₂q, hP₄q, h2m.natDegree_map, h4m.natDegree_map]
    exact hdeg
  -- the square identity over `ℚ`
  have hg2q : (PowerSeries.map (Int.castRingHom ℚ) g) ^ 2
      = ((P₂q.reverse * P₄q.reverse : ℚ[X]) : PowerSeries ℚ) := by
    have hmapped := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hg2
    rw [map_pow, map_mul] at hmapped
    rw [hmapped]
    push_cast
    rw [← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe,
      map_reverse_of_monic h2m, map_reverse_of_monic h4m]
  -- the constant coefficients are nonzero
  have hc2 : P₂q.coeff 0 ≠ 0 := by
    intro hzero
    have hq0 : ((P₂.coeff 0 : ℤ) : ℚ) = 0 := by
      have h := hzero
      rwa [hP₂q, Polynomial.coeff_map] at h
    have hint : P₂.coeff 0 = 0 := by exact_mod_cast hq0
    have : (P₂.map (Int.castRingHom ℂ)).coeff 0 = 0 := by
      simp [Polynomial.coeff_map, hint]
    rw [hP₂] at this
    exact prod_coeff_zero_ne_zero (fun i => pow_ne_zero 2 (hxne i)) this
  have hc4 : P₄q.coeff 0 ≠ 0 := by
    intro hzero
    have hq0 : ((P₄.coeff 0 : ℤ) : ℚ) = 0 := by
      have h := hzero
      rwa [hP₄q, Polynomial.coeff_map] at h
    have hint : P₄.coeff 0 = 0 := by exact_mod_cast hq0
    have : (P₄.map (Int.castRingHom ℂ)).coeff 0 = 0 := by
      simp [Polynomial.coeff_map, hint]
    rw [hP₄] at this
    exact prod_coeff_zero_ne_zero (fun i => pow_ne_zero 4 (hxne i)) this
  -- rationality forces `P₄ = P₂`
  have heqq : P₄q = P₂q :=
    LeanEval.Endgame.eq_of_rational h2mq h4mq hirr hdegq hc2 hc4 hg2q hV hUV
  have heqZ : P₄ = P₂ := by
    have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
      Polynomial.map_injective _ fun a b hab => Int.cast_injective hab
    exact hinj heqq
  -- hence the two products agree, and the roots are roots of unity
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (x i ^ 4)))
      = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 2)) := by
    rw [← hP₄, ← hP₂, heqZ]
  obtain ⟨k, hk, hxk⟩ := LeanEval.Endgame.exists_pow_eq_one (P₂ := ∏ i,
      (Polynomial.X - Polynomial.C (x i ^ 2))) (P₄ := ∏ i,
      (Polynomial.X - Polynomial.C (x i ^ 4))) rfl rfl hprod ⟨0, hd⟩ (hxne _)
  exact LeanEval.RootOfUnity.isOfFinOrder_of_root_pow_eq_one hα (hroot _) hk hxk

end LeanEval.ArithContradiction

end

-- ReversedPoly.lean
section



/-!
# The reversed polynomial on the inverted complement

The conformal-radius half of `d = R` compares a monic polynomial `p` with the Riemann map of the
hedgehog's inverted complement. In that coordinate the natural object is not `p` but its **reverse**

  `q(w) = wⁿ p(1/w)`,

which is again a polynomial, has `q(0) = 1` when `p` is monic, and — crucially — is **non-vanishing
on the whole inverted complement**: a zero of `q` at `w ≠ 0` is a zero of `p` at `w⁻¹`, and all of
`p`'s zeros lie inside the hedgehog.

That last property is what lets the maximum principle be applied to `q` and its relatives without
any zero-tracking, and Mathlib supplies both facts about `Polynomial.reverse` directly.
-/

open Polynomial LeanEval.Hedgehog LeanEval.InvertedComplement

namespace LeanEval.ReversedPoly

variable {ι : Type*} {b : ι → ℂ} {p : ℂ[X]}

/-- `q(w) = wⁿ p(1/w)`, i.e. `Polynomial.reverse p`. -/
theorem eval_reverse_mul {w : ℂ} (hw : w ≠ 0) (p : ℂ[X]) :
    (reverse p).eval w = w ^ p.natDegree * p.eval w⁻¹ := by
  haveI : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ p
  simp only [eval₂_eq_eval_map, Polynomial.map_id] at h
  rw [show (⅟(w⁻¹) : ℂ) = w from by simp [invOf_eq_inv]] at h
  have h2 : (eval w (reverse p) * w⁻¹ ^ p.natDegree) * w ^ p.natDegree
      = eval w⁻¹ p * w ^ p.natDegree := by rw [h]
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hw, one_pow, mul_one] at h2
  rw [h2, mul_comm]

/-- A monic polynomial's reverse has constant term `1`. -/
theorem eval_reverse_zero (hp : p.Monic) : (reverse p).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]

/-- **The reverse is zero-free on the inverted complement.** -/
theorem eval_reverse_ne_zero (hp : p.Monic) (hroots : ∀ z : ℂ, p.eval z = 0 → z ∈ hedgehog b)
    {w : ℂ} (hw : w ∈ invCompl b) : (reverse p).eval w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [eval_reverse_zero hp]; exact one_ne_zero
  · have hnot : w⁻¹ ∉ hedgehog b := hw.resolve_left hw0
    intro hzero
    haveI : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw0)
    rw [eval_reverse_mul hw0 p, mul_eq_zero] at hzero
    rcases hzero with h | h
    · exact hw0 (pow_eq_zero_iff'.mp h).1
    · exact hnot (hroots _ h)

/-! ### Properties of the Riemann map needed by the maximum-principle step

The comparison function is `G(ω) = q(ω) · (f ω / ω)ⁿ`. Before it can be assembled one needs that
`f` vanishes **only** at `0` on the inverted complement, and that `|f| < 1` there — both immediate
from the Riemann map's bijectivity onto the open unit disc, and both consumed when showing `G` is
zero-free. -/

theorem riemann_map_ne_zero {f : ℂ → ℂ} {b : ι → ℂ}
    (hbij : Set.BijOn f (invCompl b) (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {ω : ℂ} (hω : ω ∈ invCompl b) (hne : ω ≠ 0) : f ω ≠ 0 := by
  intro hzero
  exact hne (hbij.injOn hω zero_mem_invCompl (by rw [hzero, hf0]))

theorem riemann_map_norm_lt_one {f : ℂ → ℂ} {b : ι → ℂ}
    (hbij : Set.BijOn f (invCompl b) (Metric.ball 0 1))
    {ω : ℂ} (hω : ω ∈ invCompl b) : ‖f ω‖ < 1 := by
  have := hbij.mapsTo hω
  simpa [Metric.mem_ball, dist_zero_right] using this

end LeanEval.ReversedPoly

end

-- MainChain.lean
section






/-!
# The main chain: conformal radius below one forces a root of unity

Everything assembled. Given `α` and its integer data (`AlphaPolys`), the hedgehog of its conjugate
squares and fourth powers, and a Riemann map of the inverted complement with conformal radius
`< 1`:

* the reversed product `P₂ᵣ·P₄ᵣ` is zero-free on the inverted complement (`ReversedPoly`), so
  `PolyaSeries` continues `√(P₂P₄)` there with integer Taylor coefficients;
* `PolyaInstance` turns the conformal bound into a linear recurrence on those coefficients;
* `PolyaEndgame` puts the recurrence in rational form, and `ArithContradiction` concludes that `α`
  is a root of unity.

That is Dimitrov's argument, end to end, with the single remaining input being the conformal bound
itself — Dubinin's theorem.
-/

open Polynomial PowerSeries Set Metric
open scoped Topology

namespace LeanEval.MainChain

open LeanEval.Hedgehog LeanEval.InvertedComplement LeanEval.ReversedPoly

variable {K : Type*} [Field K] [NumberField K]

/-- The spikes: the squares and fourth powers of the conjugates. -/
noncomputable def spikes {d : ℕ} (x : Fin d → ℂ) : Fin d ⊕ Fin d → ℂ :=
  Sum.elim (fun i => x i ^ 2) (fun i => x i ^ 4)

theorem mem_hedgehog_spikes {d : ℕ} (x : Fin d → ℂ) (j : Fin d ⊕ Fin d) :
    spikes x j ∈ hedgehog (spikes x) := by
  refine mem_hedgehog.mpr ⟨j, ?_⟩
  exact right_mem_segment ℝ 0 (spikes x j)

/-- **The main chain.** -/
theorem isOfFinOrder_of_conformal {α : K} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0)
    {d : ℕ} (hd : 0 < d) {x : Fin d → ℂ} {P₂ P₄ : ℤ[X]} {gs : ℤ⟦X⟧}
    (hmp : (minpoly ℤ α).map (Int.castRingHom ℂ)
      = ∏ i, (Polynomial.X - Polynomial.C (x i)))
    (hP₂ : P₂.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 2)))
    (hP₄ : P₄.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 4)))
    (h2m : P₂.Monic) (h4m : P₄.Monic) (hdegeq : P₄.natDegree = P₂.natDegree)
    (hg0 : constantCoeff gs = 1)
    (hg2 : gs ^ 2 = (P₂.reverse : ℤ⟦X⟧) * (P₄.reverse : ℤ⟦X⟧))
    (hirr : Irreducible (P₂.map (Int.castRingHom ℚ)))
    {Mb : ℝ} (hMb : 0 < Mb) (hbb : ∀ j, ‖spikes x j‖ ≤ Mb)
    {U : Set ℂ} (hUsub : U ⊆ invCompl (spikes x)) (hUo : IsOpen U) (hUcon : IsPreconnected U)
    (hU0 : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f U) (hbij : Set.BijOn f U (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0) (hc1 : ‖deriv f 0‖ < 1) :
    IsOfFinOrder α := by
  classical
  set b : Fin d ⊕ Fin d → ℂ := spikes x with hb
  set Qz : ℤ[X] := P₂.reverse * P₄.reverse with hQz
  -- the constant coefficient is `1`
  have hrev0 : ∀ P : ℤ[X], P.Monic → P.reverse.coeff 0 = 1 := by
    intro P hP
    rw [Polynomial.coeff_zero_reverse, hP.leadingCoeff]
  have hQ0 : Qz.coeff 0 = 1 := by
    rw [hQz, Polynomial.mul_coeff_zero, hrev0 _ h2m, hrev0 _ h4m, one_mul]
  -- zero-freeness on the inverted complement
  have hmapmul : Qz.map (Int.castRingHom ℂ)
      = ((P₂.map (Int.castRingHom ℂ)).reverse) * ((P₄.map (Int.castRingHom ℂ)).reverse) := by
    rw [hQz, Polynomial.map_mul, LeanEval.ArithContradiction.map_reverse_of_monic h2m,
      LeanEval.ArithContradiction.map_reverse_of_monic h4m]
  have hroot2 : ∀ z : ℂ, (P₂.map (Int.castRingHom ℂ)).eval z = 0 → z ∈ hedgehog b := by
    intro z hz
    rw [hP₂, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    rw [hi, hb]
    exact mem_hedgehog_spikes x (Sum.inl i)
  have hroot4 : ∀ z : ℂ, (P₄.map (Int.castRingHom ℂ)).eval z = 0 → z ∈ hedgehog b := by
    intro z hz
    rw [hP₄, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    rw [hi, hb]
    exact mem_hedgehog_spikes x (Sum.inr i)
  have hmonic2 : (P₂.map (Int.castRingHom ℂ)).Monic := by
    rw [hP₂]; exact monic_prod_X_sub_C (fun i => x i ^ 2) Finset.univ
  have hmonic4 : (P₄.map (Int.castRingHom ℂ)).Monic := by
    rw [hP₄]; exact monic_prod_X_sub_C (fun i => x i ^ 4) Finset.univ
  have hQne : ∀ w ∈ invCompl b, (Qz.map (Int.castRingHom ℂ)).eval w ≠ 0 := by
    intro w hw
    rw [hmapmul, Polynomial.eval_mul]
    exact mul_ne_zero (eval_reverse_ne_zero hmonic2 hroot2 hw)
      (eval_reverse_ne_zero hmonic4 hroot4 hw)
  -- the analytic continuation
  have hQcoe : (Qz : ℤ⟦X⟧) = (P₂.reverse : ℤ⟦X⟧) * (P₄.reverse : ℤ⟦X⟧) := by
    rw [hQz, Polynomial.coe_mul]
  have hg2' : gs ^ 2 = (Qz : ℤ⟦X⟧) := by rw [hQcoe]; exact hg2
  obtain ⟨S, hSd, hS0, hSsq, hScoeff⟩ :=
    LeanEval.PolyaSeries.exists_analytic_sqrt hMb hbb hQ0 hQne hg0 hg2'
  -- the recurrence, run on the *containing* domain `U` — where the conformal map is explicit
  obtain ⟨q, c, hrec⟩ := LeanEval.PolyaInstance.exists_recurrence_of_conformal_lt_one_of
    hUo hUcon hU0 hfd hbij hf0 hd0 hc1 (hSd.mono hUsub) hScoeff
  -- rationality, and the arithmetic contradiction
  obtain ⟨V, W, hWne, hVW⟩ :=
    LeanEval.PolyaEndgame.exists_rational_of_recurrence (g := gs) ⟨q, c, hrec⟩
  exact LeanEval.ArithContradiction.isOfFinOrder_of_rational hα hα0 hd hmp hP₂ hP₄ h2m h4m
    hdegeq hg2 hirr hWne hVW

end LeanEval.MainChain

end

-- P2Irreducible.lean
section


/-!
# When the squares are distinct, `P₂` is irreducible

The descent splits on whether `P₂ = ∏(X − xᵢ²)` is irreducible over `ℚ`. This file settles the
main branch: **if the squares of the conjugates are pairwise distinct, `P₂` is the minimal
polynomial of `α²`, hence irreducible.**

Both directions of the degree count are short. `α²` is a root of `P₂` (evaluate through an
embedding), so `minpoly ℚ (α²) ∣ P₂` and its degree is at most `d`. Conversely every `xᵢ²` is a root
of `minpoly ℚ (α²)` — each `xᵢ` is `σ α` for some embedding — and if the `xᵢ²` are distinct that is
`d` distinct roots, so the degree is at least `d`. Equal degrees and monicity finish it.
-/

open Polynomial

namespace LeanEval.P2Irreducible

variable {K : Type*} [Field K] [NumberField K]

/-- Every root of the minimal polynomial is the image of `α` under some embedding. -/
theorem exists_embedding_eq {α : K} (hα : IsIntegral ℤ α) {d : ℕ} {x : Fin d → ℂ}
    (hmp : (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i)))
    (i : Fin d) : ∃ σ : K →+* ℂ, σ α = x i := by
  have hint : IsIntegral ℚ α := hα.tower_top
  have hmapeq : (minpoly ℚ α).map (algebraMap ℚ ℂ)
      = ∏ i, (Polynomial.X - Polynomial.C (x i)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, Polynomial.map_map, ← hmp]
    congr 1
  have hroot : (Polynomial.aeval (x i)) (minpoly ℚ α) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmapeq, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp
  have hmem : x i ∈ (minpoly ℚ α).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hint, hroot⟩
  have hrange := NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ α
  rw [← hrange] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  exact ⟨σ, hσ⟩

/-- **The main branch of the descent.** -/
theorem irreducible_of_injective {α : K} (hα : IsIntegral ℤ α) {d : ℕ} (hd : 0 < d)
    {x : Fin d → ℂ} {P₂ : ℤ[X]}
    (hmp : (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i)))
    (hP₂ : P₂.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 2)))
    (hinj : Function.Injective fun i => x i ^ 2) :
    Irreducible (P₂.map (Int.castRingHom ℚ)) := by
  classical
  have hintα : IsIntegral ℚ α := hα.tower_top
  have hint2 : IsIntegral ℚ (α ^ 2) := hintα.pow 2
  set Q : ℚ[X] := P₂.map (Int.castRingHom ℚ) with hQ
  have hinjZC : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by simpa using hab
  have hinjZQ : Function.Injective (Int.castRingHom ℚ) := fun a b hab => by simpa using hab
  have hinjQC : Function.Injective (algebraMap ℚ ℂ) := (algebraMap ℚ ℂ).injective
  -- `Q` maps to the same product over `ℂ`
  have hQC : Q.map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ 2)) := by
    rw [hQ, Polynomial.map_map, ← hP₂]
    congr 1
  have hQmonic : Q.Monic := by
    refine (Function.Injective.monic_map_iff hinjQC).mpr ?_
    rw [hQC]
    exact monic_prod_X_sub_C (fun i => x i ^ 2) Finset.univ
  have hQdeg : Q.natDegree = d := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinjQC, hQC,
      Polynomial.natDegree_prod _ _ fun i _ => Polynomial.X_sub_C_ne_zero _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  -- `α²` is a root of `Q`
  obtain ⟨σ₀, hσ₀⟩ := exists_embedding_eq hα hmp ⟨0, hd⟩
  have hroot : (Polynomial.aeval (α ^ 2)) Q = 0 := by
    have hσ : σ₀ ((Polynomial.aeval (α ^ 2)) Q) = 0 := by
      show σ₀.toRatAlgHom ((Polynomial.aeval (α ^ 2)) Q) = 0
      rw [← Polynomial.aeval_algHom_apply σ₀.toRatAlgHom]
      have : (σ₀.toRatAlgHom) (α ^ 2) = (x ⟨0, hd⟩) ^ 2 := by
        show σ₀ (α ^ 2) = (x ⟨0, hd⟩) ^ 2
        rw [map_pow, hσ₀]
      rw [this, Polynomial.aeval_def, ← Polynomial.eval_map]
      show Polynomial.eval ((x ⟨0, hd⟩) ^ 2) (Q.map (algebraMap ℚ ℂ)) = 0
      rw [hQC, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) ?_
      simp
    exact (map_eq_zero_iff σ₀ σ₀.injective).mp hσ
  -- the minimal polynomial of `α²` divides `Q`
  have hdvd : minpoly ℚ (α ^ 2) ∣ Q := minpoly.dvd ℚ (α ^ 2) hroot
  have hQne : Q ≠ 0 := hQmonic.ne_zero
  have hle : (minpoly ℚ (α ^ 2)).natDegree ≤ d := by
    rw [← hQdeg]
    exact Polynomial.natDegree_le_of_dvd hdvd hQne
  -- every `xᵢ²` is a root of the minimal polynomial, and they are distinct
  have hroots : ∀ i : Fin d, (Polynomial.aeval (x i ^ 2)) (minpoly ℚ (α ^ 2)) = 0 := by
    intro i
    obtain ⟨σ, hσ⟩ := exists_embedding_eq hα hmp i
    have hx : (σ.toRatAlgHom) (α ^ 2) = x i ^ 2 := by
      show σ (α ^ 2) = x i ^ 2
      rw [map_pow, hσ]
    rw [← hx, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hge : d ≤ (minpoly ℚ (α ^ 2)).natDegree := by
    have hsub : (Finset.univ.image fun i => x i ^ 2) ⊆
        ((minpoly ℚ (α ^ 2)).map (algebraMap ℚ ℂ)).roots.toFinset := by
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint2))]
      have h := hroots i
      rw [Polynomial.aeval_def, ← Polynomial.eval_map] at h
      exact h
    have hcard : d = (Finset.univ.image fun i => x i ^ 2).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    calc (Finset.univ.image fun i => x i ^ 2).card
        ≤ ((minpoly ℚ (α ^ 2)).map (algebraMap ℚ ℂ)).roots.toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ Multiset.card ((minpoly ℚ (α ^ 2)).map (algebraMap ℚ ℂ)).roots :=
          Multiset.toFinset_card_le _
      _ ≤ ((minpoly ℚ (α ^ 2)).map (algebraMap ℚ ℂ)).natDegree :=
          Polynomial.card_roots' _
      _ = (minpoly ℚ (α ^ 2)).natDegree :=
          Polynomial.natDegree_map_eq_of_injective hinjQC _
  -- so `Q` is the minimal polynomial
  have hdegeq : (minpoly ℚ (α ^ 2)).natDegree = Q.natDegree := by omega
  have hQeq : Q = minpoly ℚ (α ^ 2) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint2) hQmonic hdvd
      (le_of_eq hdegeq.symm))
  rw [hQeq]
  exact minpoly.irreducible hint2

end LeanEval.P2Irreducible

end

-- NegClosed.lean
section


/-!
# When one root's negative is a root, they all are

The descent case of Dimitrov's argument is the one where `P₂ = ∏(X − xᵢ²)` fails to be irreducible,
which happens exactly when two roots of the minimal polynomial share a square — that is, when some
root's negative is again a root. This file shows that a single such coincidence forces the **whole**
root set to be closed under negation.

No Galois theory: if `m` is irreducible and monic with `m(x) = m(−x) = 0`, then
`N := (−1)^{deg m}·m(−X)` is monic of the same degree and also vanishes at `x`, so `m ∣ N` (as `m`
is the minimal polynomial of `x`), hence `N = m`; and `N = m` says precisely that the roots come in
`±` pairs.
-/

open Polynomial

namespace LeanEval.NegClosed

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The reflected polynomial `(−1)^{deg m}·m(−X)`. -/
noncomputable def refl (m : F[X]) : F[X] :=
  Polynomial.C ((-1 : F) ^ m.natDegree) * m.comp (-Polynomial.X)

theorem aeval_refl (m : F[X]) (z : E) :
    Polynomial.aeval z (refl m) = (algebraMap F E ((-1) ^ m.natDegree)) * Polynomial.aeval (-z) m := by
  rw [refl, map_mul, Polynomial.aeval_C, Polynomial.aeval_comp]
  congr 1
  simp

theorem natDegree_refl {m : F[X]} (hm : m ≠ 0) : (refl m).natDegree = m.natDegree := by
  have hne : ((-1 : F) ^ m.natDegree) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcomp : (m.comp (-Polynomial.X)).natDegree = m.natDegree := by
    rw [Polynomial.natDegree_comp]
    simp
  rw [refl, Polynomial.natDegree_C_mul hne, hcomp]

theorem monic_refl {m : F[X]} (hm : m.Monic) : (refl m).Monic := by
  have hlead : (m.comp (-Polynomial.X)).leadingCoeff = m.leadingCoeff * (-1) ^ m.natDegree := by
    rw [Polynomial.leadingCoeff_comp (by simp)]
    congr 1
    simp
  rw [Polynomial.Monic, refl, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlead,
    hm.leadingCoeff, one_mul, ← mul_pow]
  simp

/-- **One coincidence forces the whole root set to be closed under negation.** -/
theorem aeval_neg_eq_zero {m : F[X]} (hirr : Irreducible m) (hmon : m.Monic)
    {x : E} (hnx : Polynomial.aeval (-x) m = 0)
    (hx : Polynomial.aeval x m = 0) {z : E} (hz : Polynomial.aeval z m = 0) :
    Polynomial.aeval (-z) m = 0 := by
  have hm0 : m ≠ 0 := hmon.ne_zero
  -- the reflected polynomial vanishes at `x`
  have hNx : Polynomial.aeval x (refl m) = 0 := by
    rw [aeval_refl, hnx, mul_zero]
  -- `m` is the minimal polynomial of `x`, so it divides the reflection
  have hmin : m = minpoly F x := minpoly.eq_of_irreducible_of_monic hirr hx hmon
  have hdvd : m ∣ refl m := (dvd_of_eq hmin).trans (minpoly.dvd F x hNx)
  have heq : refl m = m :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon (monic_refl hmon) hdvd
      (le_of_eq (natDegree_refl hm0))
  -- and that is the statement
  have hval := aeval_refl m (-z)
  rw [heq, neg_neg, hz, mul_zero] at hval
  exact hval

end LeanEval.NegClosed

end

-- SpikeCount.lean
section


/-!
# Counting the hedgehog's spikes

The benchmark states the house bound with `m`, the number of **distinct arguments** among the
complex conjugates of `α` — a sharpening of Dimitrov's Theorem 1, which uses the degree `n`.

The refinement enters through the hedgehog. Its spikes point at the `α²` and `α⁴` conjugates, so
the number of *distinct* spikes is

  `#{arg (σ α²)} ∪ {arg (σ α⁴)} ≤ 2m`,

because each of those argument sets is the image of the `m`-element set `{arg (σ α)}` under a map:
`arg (w^k)` depends on `w` only through `arg w`, the modulus contributing a positive real factor
that `arg` ignores. That inequality is exactly what makes Dubinin's bound with `N ≤ 2m` spikes
deliver `2^{1/(4m)}`.
-/

open Finset Complex

namespace LeanEval.SpikeCount

variable {K : Type*} [Field K] [NumberField K]

/-- The argument of a power depends on the argument alone. -/
theorem arg_pow_eq (w : ℂ) (hw : w ≠ 0) (k : ℕ) :
    (w ^ k).arg = ((Complex.exp ((w.arg : ℂ) * Complex.I)) ^ k).arg := by
  have habs : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have hpos : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
  calc (w ^ k).arg
      = (((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I)) ^ k).arg := by rw [← habs]
    _ = (((‖w‖ ^ k : ℝ) : ℂ) * (Complex.exp ((w.arg : ℂ) * Complex.I)) ^ k).arg := by
        rw [mul_pow]; push_cast; ring_nf
    _ = ((Complex.exp ((w.arg : ℂ) * Complex.I)) ^ k).arg :=
        Complex.arg_real_mul _ (pow_pos hpos k)

/-- The set of arguments of the `k`-th powers of the conjugates is no larger than the set of
arguments of the conjugates themselves. -/
theorem card_image_arg_pow_le (α : K) (hα : α ≠ 0) (k : ℕ) :
    (univ.image fun σ : K →+* ℂ => (σ (α ^ k)).arg).card
      ≤ (univ.image fun σ : K →+* ℂ => (σ α).arg).card := by
  classical
  have hfac : (univ.image fun σ : K →+* ℂ => (σ (α ^ k)).arg)
      = (univ.image fun σ : K →+* ℂ => (σ α).arg).image
          (fun θ : ℝ => ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k).arg) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun σ _ => ?_
    have hσ : σ α ≠ 0 := by
      simpa using fun h => hα ((map_eq_zero_iff σ σ.injective).mp h)
    rw [map_pow]
    exact arg_pow_eq (σ α) hσ k
  rw [hfac]
  exact Finset.card_image_le

/-- **At most `2m` spikes.** The hedgehog's spike directions come from the `α²` and `α⁴`
conjugates, so their number is at most twice the number of distinct arguments of `α`. -/
theorem card_spikes_le_two_mul (α : K) (hα : α ≠ 0) :
    ((univ.image fun σ : K →+* ℂ => (σ (α ^ 2)).arg)
      ∪ (univ.image fun σ : K →+* ℂ => (σ (α ^ 4)).arg)).card
      ≤ 2 * (univ.image fun σ : K →+* ℂ => (σ α).arg).card := by
  classical
  calc ((univ.image fun σ : K →+* ℂ => (σ (α ^ 2)).arg)
        ∪ (univ.image fun σ : K →+* ℂ => (σ (α ^ 4)).arg)).card
      ≤ (univ.image fun σ : K →+* ℂ => (σ (α ^ 2)).arg).card
        + (univ.image fun σ : K →+* ℂ => (σ (α ^ 4)).arg).card := Finset.card_union_le _ _
    _ ≤ (univ.image fun σ : K →+* ℂ => (σ α).arg).card
        + (univ.image fun σ : K →+* ℂ => (σ α).arg).card :=
        add_le_add (card_image_arg_pow_le α hα 2) (card_image_arg_pow_le α hα 4)
    _ = 2 * (univ.image fun σ : K →+* ℂ => (σ α).arg).card := by ring

end LeanEval.SpikeCount

end

-- ArgHalving.lean
section



/-!
# The arguments halve in the descent case

When the conjugate set is closed under negation — which is exactly the descent case — the arguments
of the squares are at most **half** as many as the arguments themselves: each argument `θ` has a
partner `arg(−w)` with the same square, and the two are distinct.

That factor of two is what makes the descent close: `Descent.rpow_le_house_of_sq` needs the bound
for `α²` at exponent `1/(2m)`, i.e. the benchmark for `α²` at `m' ≤ m/2`.
-/

open Finset Complex

namespace LeanEval.ArgHalving

variable {K : Type*} [Field K] [NumberField K]

/-- The argument of `−w` differs from that of `w`. -/
theorem arg_neg_ne {w : ℂ} (hw : w ≠ 0) : (-w).arg ≠ w.arg := by
  intro heq
  have h1 : ‖-w‖ = ‖w‖ := norm_neg w
  have h2 : -w = w := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (-w)]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [h1, heq]
  have : (2 : ℂ) * w = 0 := by linear_combination -h2
  rcases mul_eq_zero.mp this with h | h
  · norm_num at h
  · exact hw h

/-- **The arguments of the squares are at most half as many.** -/
theorem two_mul_card_image_arg_sq_le (α : K) (hα : α ≠ 0)
    (hneg : ∀ σ : K →+* ℂ, ∃ τ : K →+* ℂ, τ α = -(σ α)) :
    2 * (univ.image fun σ : K →+* ℂ => (σ (α ^ 2)).arg).card
      ≤ (univ.image fun σ : K →+* ℂ => (σ α).arg).card := by
  classical
  set A : Finset ℝ := univ.image fun σ : K →+* ℂ => (σ α).arg with hA
  set A' : Finset ℝ := univ.image fun σ : K →+* ℂ => (σ (α ^ 2)).arg with hA'
  set F : ℝ → ℝ := fun θ => ((Complex.exp ((θ : ℂ) * Complex.I)) ^ 2).arg with hF
  have hσne : ∀ σ : K →+* ℂ, σ α ≠ 0 := by
    intro σ
    simpa using fun h => hα ((map_eq_zero_iff σ σ.injective).mp h)
  -- `F` sends the arguments to the arguments of the squares
  have hmaps : ∀ θ ∈ A, F θ ∈ A' := by
    intro θ hθ
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hθ
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, ?_⟩
    rw [map_pow]
    exact LeanEval.SpikeCount.arg_pow_eq (σ α) (hσne σ) 2
  -- every fibre has at least two elements
  have hfib : ∀ β ∈ A', 2 ≤ (A.filter fun θ => F θ = β).card := by
    intro β hβ
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp hβ
    obtain ⟨τ, hτ⟩ := hneg σ
    have hmem1 : (σ α).arg ∈ A.filter fun θ => F θ = β := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩, ?_⟩
      show F ((σ α).arg) = β
      rw [← hσ, map_pow]
      exact (LeanEval.SpikeCount.arg_pow_eq (σ α) (hσne σ) 2).symm
    have hmem2 : (τ α).arg ∈ A.filter fun θ => F θ = β := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, rfl⟩, ?_⟩
      have hsq : (τ α) ^ 2 = (σ α) ^ 2 := by rw [hτ]; ring
      show F ((τ α).arg) = β
      rw [← hσ, map_pow, ← hsq]
      exact (LeanEval.SpikeCount.arg_pow_eq (τ α) (hσne τ) 2).symm
    have hne : (τ α).arg ≠ (σ α).arg := by
      rw [hτ]
      exact arg_neg_ne (hσne σ)
    exact Finset.one_lt_card.mpr ⟨(σ α).arg, hmem1, (τ α).arg, hmem2, fun h => hne h.symm⟩
  exact Finset.mul_card_image_le_card_of_maps_to hmaps 2 hfib

end LeanEval.ArgHalving

end

-- DescentBranch.lean
section





/-!
# The descent branch: when the squares collide

If `P₂` is *not* irreducible then two conjugates share a square, hence differ by a sign, and
`NegClosed` propagates that to the whole conjugate set. `ArgHalving` then halves the argument count,
which is exactly what `Descent.rpow_le_house_of_sq` consumes.

The conjugates are distinct because the minimal polynomial is separable in characteristic zero —
that is the only place separability is used in the whole development.
-/

open Polynomial

namespace LeanEval.DescentBranch

variable {K : Type*} [Field K] [NumberField K]

/-- The enumeration of the conjugates is injective. -/
theorem injective_roots {α : K} (hα : IsIntegral ℤ α) {d : ℕ} {x : Fin d → ℂ}
    (hmp : (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i))) :
    Function.Injective x := by
  classical
  have hint : IsIntegral ℚ α := hα.tower_top
  have hmapeq : (minpoly ℚ α).map (algebraMap ℚ ℂ)
      = ∏ i, (Polynomial.X - Polynomial.C (x i)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, Polynomial.map_map, ← hmp]
    congr 1
  have hsep : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).Separable :=
    ((minpoly.irreducible hint).separable).map
  have hnodup : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hprodeq : (∏ i, (Polynomial.X - Polynomial.C (x i)))
      = ((Multiset.map x Finset.univ.val).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hroots : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots
      = Multiset.map x Finset.univ.val := by
    rw [hmapeq, hprodeq, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hroots] at hnodup
  have := Multiset.nodup_map_iff_inj_on (Finset.univ.nodup) |>.mp hnodup
  intro i j hij
  exact this i (Finset.mem_univ i) j (Finset.mem_univ j) hij

/-- **The descent branch.** If two conjugates share a square, every conjugate's negative is a
conjugate. -/
theorem exists_neg_embedding {α : K} (hα : IsIntegral ℤ α) {d : ℕ} {x : Fin d → ℂ}
    (hmp : (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i)))
    (hninj : ¬ Function.Injective fun i => x i ^ 2) :
    ∀ σ : K →+* ℂ, ∃ τ : K →+* ℂ, τ α = -(σ α) := by
  classical
  have hint : IsIntegral ℚ α := hα.tower_top
  have hxinj : Function.Injective x := injective_roots hα hmp
  -- two conjugates with the same square differ by a sign
  obtain ⟨i, j, hsq, hne⟩ : ∃ i j : Fin d, x i ^ 2 = x j ^ 2 ∧ i ≠ j := by
    by_contra hcon
    push_neg at hcon
    exact hninj fun i j hij => hcon i j hij
  have hxne : x i ≠ x j := fun h => hne (hxinj h)
  have hnegj : x j = -(x i) := by
    have hfac : (x i - x j) * (x i + x j) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hxne
    · exact eq_neg_of_add_eq_zero_right h
  -- the minimal polynomial vanishes at each conjugate and at its negative
  have hmapeq : (minpoly ℚ α).map (algebraMap ℚ ℂ)
      = ∏ k, (Polynomial.X - Polynomial.C (x k)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, Polynomial.map_map, ← hmp]
    congr 1
  have hrooteq : ∀ k : Fin d, (Polynomial.aeval (x k)) (minpoly ℚ α) = 0 := by
    intro k
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmapeq, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp
  have hnegroot : ∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ α) = 0 →
      (Polynomial.aeval (-z)) (minpoly ℚ α) = 0 := by
    intro z hz
    refine LeanEval.NegClosed.aeval_neg_eq_zero (minpoly.irreducible hint) (minpoly.monic hint)
      (x := x i) ?_ (hrooteq i) hz
    rw [← hnegj]
    exact hrooteq j
  -- transport along the embeddings
  intro σ
  have hσroot : (Polynomial.aeval (σ α)) (minpoly ℚ α) = 0 := by
    have : (σ.toRatAlgHom) α = σ α := rfl
    rw [← this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hmem : -(σ α) ∈ (minpoly ℚ α).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hint, hnegroot _ hσroot⟩
  rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ α] at hmem
  obtain ⟨τ, hτ⟩ := hmem
  exact ⟨τ, hτ⟩

/-- **The halving, in the descent branch.** -/
theorem two_mul_card_le {α : K} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0) {d : ℕ} {x : Fin d → ℂ}
    (hmp : (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (x i)))
    (hninj : ¬ Function.Injective fun i => x i ^ 2) :
    2 * (Finset.univ.image fun σ : K →+* ℂ => (σ (α ^ 2)).arg).card
      ≤ (Finset.univ.image fun σ : K →+* ℂ => (σ α).arg).card :=
  LeanEval.ArgHalving.two_mul_card_image_arg_sq_le α hα0 (exists_neg_embedding hα hmp hninj)

end LeanEval.DescentBranch

end
