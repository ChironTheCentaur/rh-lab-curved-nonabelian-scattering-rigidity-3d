/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Matrix / Banach-Algebra ODEs: Peano–Baker Propagator & Non-Abelian Pseudolinearization

For any continuous curve `M : ℝ → R` in a complete real normed algebra `R` (for example
`End_ℂ(ℂ^m)` for `GL(m, ℂ)` non-Abelian parallel transport), this file constructs the global
fundamental solution (Peano–Baker / Dyson–Picard propagator) `peanoBaker M : ℝ → R` solving

  `U'(t) = -M(t) * U(t)`,   `U(0) = 1`,

and its companion inverse propagator `peanoBakerInv M : ℝ → R` solving

  `V'(t) = V(t) * M(t)`,    `V(0) = 1`,

with no boundedness assumption on `M` (only continuity) and no finite-dimensionality assumption
on `R`.

## Main results
* `twoSidedLinearODE_eq_zero`: bidirectional Grönwall uniqueness on any interval `Icc a b` for
  two-sided linear ODEs `Z'(t) = L(t) * Z(t) + Z(t) * K(t)` with `Z(t₀) = 0`.
* `peanoBaker_zero`, `peanoBaker_integral_eq`, `peanoBaker_hasDerivAt`: global existence and
  ODE satisfaction for `U'(t) = -M(t) * U(t)`, `U(0) = 1`.
* `peanoBakerInv_zero`, `peanoBakerInv_integral_eq`, `peanoBakerInv_hasDerivAt`: global
  existence and ODE satisfaction for `V'(t) = V(t) * M(t)`, `V(0) = 1`.
* `peanoBakerInv_mul_peanoBaker`, `peanoBaker_mul_peanoBakerInv`: exact two-sided invertibility
  `V(t) * U(t) = 1` and `U(t) * V(t) = 1` for all `t : ℝ`.
* `peanoBaker_cocycle`: propagator cocycle law
  `peanoBaker M (s + t) = peanoBaker (fun r => M (r + s)) t * peanoBaker M s`.
* `peanoBaker_unitary`: skew-adjoint `M` (`star (M t) = -M t`) produces unitary transport
  `star (U t) * U t = 1` and `U t * star (U t) = 1`.
* `peanoBaker_gauge_Icc`, `peanoBaker_gauge`: gauge covariance on any interval containing `0`
  (and globally on `ℝ`) — if `M₂(t) = g⁻¹(t) * g'(t) + g⁻¹(t) * M₁(t) * g(t)`, then
  `peanoBaker M₂ t = g⁻¹(t) * peanoBaker M₁ t * g(0)`.
* `peanoBaker_quotient_hasDerivAt` and `peanoBaker_quotient_sub_one_eq_integral`: exact
  non-Abelian pseudolinearization for `W(t) = U₁(t) * V₂(t)`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.ODE.LinearMatrixODE

open MeasureTheory intervalIntegral Set Filter Topology
open scoped BigOperators

section BidirectionalGronwall

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- **Bidirectional Grönwall uniqueness for two-sided linear ODEs.**
If `Z : ℝ → R` is continuous on `[a, b]`, vanishes at `t₀ ∈ [a, b]`, and satisfies
`Z'(t) = L(t) * Z(t) + Z(t) * K(t)` on `[a, b]` with `L, K` continuous on `[a, b]`,
then `Z(t) = 0` for all `t ∈ [a, b]`. -/
theorem twoSidedLinearODE_eq_zero {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {L K Z : ℝ → R} (hL : ContinuousOn L (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hZcont : ContinuousOn Z (Icc a b))
    (hZderiv : ∀ t ∈ Icc a b, HasDerivAt Z (L t * Z t + Z t * K t) t)
    (hZ0 : Z t₀ = 0) :
    ∀ t ∈ Icc a b, Z t = 0 := by
  have hne : (Icc a b).Nonempty := ⟨t₀, ht₀⟩
  obtain ⟨tL, _, htLmax⟩ := isCompact_Icc.exists_isMaxOn hne hL.norm
  obtain ⟨tK, _, htKmax⟩ := isCompact_Icc.exists_isMaxOn hne hK.norm
  set C : ℝ := ‖L tL‖ + ‖K tK‖
  have hbound : ∀ t ∈ Icc a b, ‖L t * Z t + Z t * K t‖ ≤ C * ‖Z t‖ + 0 := fun t ht => by
    have h1 : ‖L t‖ ≤ ‖L tL‖ := htLmax ht
    have h2 : ‖K t‖ ≤ ‖K tK‖ := htKmax ht
    rw [add_zero]
    calc ‖L t * Z t + Z t * K t‖
        ≤ ‖L t * Z t‖ + ‖Z t * K t‖ := norm_add_le _ _
      _ ≤ ‖L t‖ * ‖Z t‖ + ‖Z t‖ * ‖K t‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖L tL‖ * ‖Z t‖ + ‖K tK‖ * ‖Z t‖ := by
          have hz : 0 ≤ ‖Z t‖ := norm_nonneg _
          nlinarith
      _ = C * ‖Z t‖ := by ring
  intro t ht
  rcases le_total t₀ t with hle | hge
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := Z) (f' := fun s => L s * Z s + Z s * K s) (a := t₀) (b := b) (K := C) (δ := 0) (ε := 0)
      (hZcont.mono hsub)
      (fun s hs => (hZderiv s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (by simp [hZ0])
      (fun s hs => hbound s (hsub (Ico_subset_Icc_self hs)))
      t ⟨hle, ht.2⟩
    rw [gronwallBound_ε0, zero_mul] at hgron
    exact norm_le_zero_iff.mp hgron
  · set g : ℝ → R := fun s => Z (t₀ - s)
    set g' : ℝ → R := fun s => -(L (t₀ - s) * Z (t₀ - s) + Z (t₀ - s) * K (t₀ - s))
    have hmap : ∀ s ∈ Icc 0 (t₀ - a), t₀ - s ∈ Icc a b := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
    have hgcont : ContinuousOn g (Icc 0 (t₀ - a)) :=
      hZcont.comp (continuous_const.sub continuous_id).continuousOn hmap
    have hgderiv : ∀ s ∈ Ico 0 (t₀ - a), HasDerivWithinAt g (g' s) (Ici s) s := fun s hs => by
      have hm := hmap s (Ico_subset_Icc_self hs)
      have h1 := (hZderiv (t₀ - s) hm).scomp s ((hasDerivAt_id s).const_sub t₀)
      have h1' : HasDerivAt g (g' s) s := by
        refine h1.congr_deriv ?_
        simp only [g', neg_smul, one_smul]
      exact h1'.hasDerivWithinAt
    have hgbound : ∀ s ∈ Ico 0 (t₀ - a), ‖g' s‖ ≤ C * ‖g s‖ + 0 := fun s hs => by
      have hm := hmap s (Ico_subset_Icc_self hs)
      have hb := hbound (t₀ - s) hm
      simpa only [g, g', norm_neg] using hb
    have hs_mem : t₀ - t ∈ Icc 0 (t₀ - a) := ⟨by linarith, by linarith [ht.1]⟩
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := g) (f' := g') (a := 0) (b := t₀ - a) (K := C) (δ := 0) (ε := 0)
      hgcont hgderiv (by simp [g, hZ0]) hgbound (t₀ - t) hs_mem
    rw [gronwallBound_ε0, zero_mul] at hgron
    have hzt : g (t₀ - t) = Z t := by simp [g]
    rw [hzt] at hgron
    exact norm_le_zero_iff.mp hgron

/-- Global uniqueness for two-sided linear ODEs on all of `ℝ`. -/
theorem twoSidedLinearODE_eq_zero_univ {L K Z : ℝ → R}
    (hL : Continuous L) (hK : Continuous K)
    (hZderiv : ∀ t, HasDerivAt Z (L t * Z t + Z t * K t) t)
    {t₀ : ℝ} (hZ0 : Z t₀ = 0) (t : ℝ) :
    Z t = 0 := by
  have hZcont : Continuous Z := continuous_iff_continuousAt.2 fun s => (hZderiv s).continuousAt
  exact twoSidedLinearODE_eq_zero (a := min t₀ t) (b := max t₀ t)
    ⟨min_le_left _ _, le_max_left _ _⟩ hL.continuousOn hK.continuousOn hZcont.continuousOn
    (fun s _ => hZderiv s) hZ0 t ⟨min_le_right _ _, le_max_right _ _⟩

end BidirectionalGronwall

section PeanoBaker

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-! ## Peano–Baker / Dyson–Picard series for `U' = -M U` and `V' = V M` -/

/-- `n`-th term of the left Peano–Baker series for `U'(t) = -M(t) U(t)`, `U(0) = 1`. -/
noncomputable def peanoBakerTerm (M : ℝ → R) : ℕ → ℝ → R
  | 0, _ => 1
  | n + 1, t => -(∫ s in (0 : ℝ)..t, M s * peanoBakerTerm M n s)

/-- `n`-th term of the right (inverse) Peano–Baker series for `V'(t) = V(t) M(t)`, `V(0) = 1`. -/
noncomputable def peanoBakerInvTerm (M : ℝ → R) : ℕ → ℝ → R
  | 0, _ => 1
  | n + 1, t => ∫ s in (0 : ℝ)..t, peanoBakerInvTerm M n s * M s

lemma continuous_peanoBakerTerm {M : ℝ → R} (hM : Continuous M) :
    ∀ n, Continuous (peanoBakerTerm M n)
  | 0 => continuous_const
  | n + 1 => by
    have hc : Continuous (fun s => M s * peanoBakerTerm M n s) :=
      hM.mul (continuous_peanoBakerTerm hM n)
    exact (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0).neg

lemma continuous_peanoBakerInvTerm {M : ℝ → R} (hM : Continuous M) :
    ∀ n, Continuous (peanoBakerInvTerm M n)
  | 0 => continuous_const
  | n + 1 => by
    have hc : Continuous (fun s => peanoBakerInvTerm M n s * M s) :=
      (continuous_peanoBakerInvTerm hM n).mul hM
    exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

/-- Elementary integral `∫₀ᵗ s^n ds = t^(n+1) / (n+1)` via FTC. -/
private lemma integral_pow_zero (n : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, s ^ n = t ^ (n + 1) / (n + 1 : ℝ) := by
  have hd : ∀ s, HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1 : ℝ)) (s ^ n) s := fun s => by
    have h1 := ((hasDerivAt_id s).pow (n + 1)).div_const (n + 1 : ℝ)
    refine h1.congr_deriv ?_
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hpos ⊢
    field_simp [hpos]
    rfl
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((continuous_pow n).intervalIntegrable 0 t)
  simp only [zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero] at hFTC
  exact hFTC

/-- Norm bound for an interval integral from `0` to any `t : ℝ` (either sign). -/
private lemma norm_integral_zero_le_of_norm_le {f : ℝ → R} {g : ℝ → ℝ} (t : ℝ)
    (hg : IntervalIntegrable g volume 0 t)
    (hbound : ∀ s ∈ uIoc (0 : ℝ) t, ‖f s‖ ≤ g s) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ |∫ s in (0 : ℝ)..t, g s| := by
  rcases le_total 0 t with h0t | ht0
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le h0t
      (Eventually.of_forall fun s hs => hbound s (by rwa [uIoc_of_le h0t])) hg
    exact h1.trans (le_abs_self _)
  · rw [intervalIntegral.integral_symm t 0, norm_neg,
      intervalIntegral.integral_symm t 0, abs_neg]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le ht0
      (Eventually.of_forall fun s hs => hbound s (by rwa [uIoc_of_ge ht0])) hg.symm
    exact h1.trans (le_abs_self _)

/-- Elementary integral `|∫₀ᵗ |s|^n ds| = |t|^(n+1) / (n+1)`. -/
private lemma abs_integral_abs_pow_eq (n : ℕ) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, |s| ^ n| = |t| ^ (n + 1) / (n + 1 : ℝ) := by
  rcases le_total 0 t with ht | ht
  · have heq : ∫ s in (0 : ℝ)..t, |s| ^ n = ∫ s in (0 : ℝ)..t, s ^ n := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      rw [abs_of_nonneg hs.1]
    rw [heq, integral_pow_zero, abs_of_nonneg ht, abs_of_nonneg (by positivity)]
  · have hswap : ∫ s in (0 : ℝ)..t, |s| ^ n = -(∫ s in t..(0 : ℝ), |s| ^ n) :=
      intervalIntegral.integral_symm t 0
    have heq : ∫ s in t..(0 : ℝ), |s| ^ n = ∫ s in t..(0 : ℝ), (-s) ^ n := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      rw [abs_of_nonpos hs.2]
    have hcomp : ∫ s in t..(0 : ℝ), (-s) ^ n = ∫ s in (0 : ℝ)..(-t), s ^ n := by
      simpa using (intervalIntegral.integral_comp_neg (f := fun s : ℝ => s ^ n) (a := t) (b := 0))
    have ht' : 0 ≤ -t := neg_nonneg.mpr ht
    rw [hswap, abs_neg, heq, hcomp, integral_pow_zero, abs_of_nonpos ht,
      abs_of_nonneg (by positivity)]

/-- Factorial norm bound for the left Peano–Baker terms on `[-T, T]`. -/
lemma norm_peanoBakerTerm_le {M : ℝ → R} (hM : Continuous M) {T B : ℝ} (hB : 0 ≤ B)
    (hMB : ∀ s, |s| ≤ T → ‖M s‖ ≤ B) :
    ∀ n t, |t| ≤ T → ‖peanoBakerTerm M n t‖ ≤ ‖(1 : R)‖ * (B * |t|) ^ n / (n.factorial : ℝ)
  | 0, t, _ => by simp [peanoBakerTerm]
  | n + 1, t, ht => by
    have hbound : ∀ s ∈ uIoc (0 : ℝ) t,
        ‖M s * peanoBakerTerm M n s‖ ≤
          ‖(1 : R)‖ * B ^ (n + 1) / (n.factorial : ℝ) * |s| ^ n := by
      intro s hs
      have hsabs : |s| ≤ |t| := by
        rcases le_total 0 t with h0t | ht0
        · rw [uIoc_of_le h0t] at hs
          rw [abs_of_nonneg hs.1.le, abs_of_nonneg h0t]; exact hs.2
        · rw [uIoc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
      have hsT : |s| ≤ T := hsabs.trans ht
      have h1 : ‖M s‖ ≤ B := hMB s hsT
      have h2 := norm_peanoBakerTerm_le hM hB hMB n s hsT
      calc ‖M s * peanoBakerTerm M n s‖
          ≤ ‖M s‖ * ‖peanoBakerTerm M n s‖ := norm_mul_le _ _
        _ ≤ B * (‖(1 : R)‖ * (B * |s|) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) hB
        _ = ‖(1 : R)‖ * B ^ (n + 1) / (n.factorial : ℝ) * |s| ^ n := by
            rw [mul_pow, pow_succ]; ring
    have hint : IntervalIntegrable
        (fun s => ‖(1 : R)‖ * B ^ (n + 1) / (n.factorial : ℝ) * |s| ^ n) volume 0 t :=
      (continuous_const.mul (continuous_abs.pow n)).intervalIntegrable 0 t
    have hstep := norm_integral_zero_le_of_norm_le t hint hbound
    rw [peanoBakerTerm, norm_neg]
    refine hstep.trans ?_
    rw [intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖(1 : R)‖ * B ^ (n + 1) / (n.factorial : ℝ)),
      abs_integral_abs_pow_eq]
    have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
      push_cast [Nat.factorial_succ]; ring
    rw [hfac, mul_pow]
    have hpos1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hpos2 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    field_simp [hpos1.ne', hpos2.ne']
    exact le_rfl

/-- Factorial norm bound for the right (inverse) Peano–Baker terms on `[-T, T]`. -/
lemma norm_peanoBakerInvTerm_le {M : ℝ → R} (hM : Continuous M) {T B : ℝ} (hB : 0 ≤ B)
    (hMB : ∀ s, |s| ≤ T → ‖M s‖ ≤ B) :
    ∀ n t, |t| ≤ T → ‖peanoBakerInvTerm M n t‖ ≤ ‖(1 : R)‖ * (B * |t|) ^ n / (n.factorial : ℝ)
  | 0, t, _ => by simp [peanoBakerInvTerm]
  | n + 1, t, ht => by
    have hbound : ∀ s ∈ uIoc (0 : ℝ) t,
        ‖peanoBakerInvTerm M n s * M s‖ ≤
          ‖(1 : R)‖ * B ^ (n + 1) / (n.factorial : ℝ) * |s| ^ n := by
      intro s hs
      have hsabs : |s| ≤ |t| := by
        rcases le_total 0 t with h0t | ht0
        · rw [uIoc_of_le h0t] at hs
          rw [abs_of_nonneg hs.1.le, abs_of_nonneg h0t]; exact hs.2
        · rw [uIoc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
      have hsT : |s| ≤ T := hsabs.trans ht
      have h1 : ‖M s‖ ≤ B := hMB s hsT
      have h2 := norm_peanoBakerInvTerm_le hM hB hMB n s hsT
      calc ‖peanoBakerInvTerm M n s * M s‖
          ≤ ‖peanoBakerInvTerm M n s‖ * ‖M s‖ := norm_mul_le _ _
        _ ≤ (‖(1 : R)‖ * (B * |s|) ^ n / (n.factorial : ℝ)) * B :=
            mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
        _ = ‖(1 : R)‖ * B ^ (n + 1) / (n.factorial : ℝ) * |s| ^ n := by
            rw [mul_pow, pow_succ]; ring
    have hint : IntervalIntegrable
        (fun s => ‖(1 : R)‖ * B ^ (n + 1) / (n.factorial : ℝ) * |s| ^ n) volume 0 t :=
      (continuous_const.mul (continuous_abs.pow n)).intervalIntegrable 0 t
    have hstep := norm_integral_zero_le_of_norm_le t hint hbound
    rw [peanoBakerInvTerm]
    refine hstep.trans ?_
    rw [intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖(1 : R)‖ * B ^ (n + 1) / (n.factorial : ℝ)),
      abs_integral_abs_pow_eq]
    have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
      push_cast [Nat.factorial_succ]; ring
    rw [hfac, mul_pow]
    have hpos1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hpos2 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    field_simp [hpos1.ne', hpos2.ne']
    exact le_rfl

omit [NormedAlgebra ℝ R] in
/-- Local uniform bound for continuous `M` on `[-T, T]`. -/
private lemma exists_norm_bound_on_abs_le {M : ℝ → R} (hM : Continuous M) (T : ℝ) (hT : 0 ≤ T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |s| ≤ T → ‖M s‖ ≤ B := by
  have hne : (Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
  obtain ⟨s₀, _, hs₀⟩ := (isCompact_Icc (a := -T) (b := T)).exists_isMaxOn hne hM.norm.continuousOn
  exact ⟨‖M s₀‖, norm_nonneg _, fun s hs => hs₀ (abs_le.mp hs)⟩

/-- **Global Peano–Baker fundamental solution** of `U'(t) = -M(t) * U(t)`, `U(0) = 1`. -/
noncomputable def peanoBaker (M : ℝ → R) (t : ℝ) : R :=
  ∑' n, peanoBakerTerm M n t

/-- **Global inverse Peano–Baker propagator** solving `V'(t) = V(t) * M(t)`, `V(0) = 1`. -/
noncomputable def peanoBakerInv (M : ℝ → R) (t : ℝ) : R :=
  ∑' n, peanoBakerInvTerm M n t

@[simp] theorem peanoBaker_zero (M : ℝ → R) : peanoBaker M 0 = 1 := by
  unfold peanoBaker
  have hzero : ∀ n, n ≠ 0 → peanoBakerTerm M n 0 = 0 := by
    rintro (_ | n) hn
    · exact absurd rfl hn
    · simp [peanoBakerTerm]
  rw [tsum_eq_single 0 hzero]
  rfl

@[simp] theorem peanoBakerInv_zero (M : ℝ → R) : peanoBakerInv M 0 = 1 := by
  unfold peanoBakerInv
  have hzero : ∀ n, n ≠ 0 → peanoBakerInvTerm M n 0 = 0 := by
    rintro (_ | n) hn
    · exact absurd rfl hn
    · simp [peanoBakerInvTerm]
  rw [tsum_eq_single 0 hzero]
  rfl

omit [NormedAlgebra ℝ R] in
/-- Elementary finite-range continuity helper. -/
private lemma continuous_sum_range {f : ℕ → ℝ → R} (hf : ∀ n, Continuous (f n)) :
    ∀ N, Continuous (fun s => ∑ n ∈ Finset.range N, f n s)
  | 0 => by simpa using continuous_const
  | N + 1 => by
    simp_rw [Finset.sum_range_succ]
    exact (continuous_sum_range hf N).add (hf N)

/-- Elementary finite-range linearity of `intervalIntegral`. -/
private lemma integral_sum_range {f : ℕ → ℝ → R} (hf : ∀ n, Continuous (f n)) (t : ℝ) :
    ∀ N, (∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, f n s) =
      ∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.range N, f n s
  | 0 => by simp
  | N + 1 => by
    simp_rw [Finset.sum_range_succ]
    rw [integral_sum_range hf t N, ← intervalIntegral.integral_add
      ((continuous_sum_range hf N).intervalIntegrable 0 t)
      ((hf N).intervalIntegrable 0 t)]

variable [CompleteSpace R]

lemma summable_peanoBakerTerm {M : ℝ → R} (hM : Continuous M) (t : ℝ) :
    Summable (fun n => peanoBakerTerm M n t) := by
  obtain ⟨B, hB, hMB⟩ := exists_norm_bound_on_abs_le hM |t| (abs_nonneg t)
  have hsum : Summable (fun n : ℕ => ‖(1 : R)‖ * ((B * |t|) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (B * |t|)).mul_left ‖(1 : R)‖
  refine Summable.of_norm_bounded hsum fun n => ?_
  simpa [mul_div_assoc] using norm_peanoBakerTerm_le hM hB hMB n t le_rfl

lemma summable_peanoBakerInvTerm {M : ℝ → R} (hM : Continuous M) (t : ℝ) :
    Summable (fun n => peanoBakerInvTerm M n t) := by
  obtain ⟨B, hB, hMB⟩ := exists_norm_bound_on_abs_le hM |t| (abs_nonneg t)
  have hsum : Summable (fun n : ℕ => ‖(1 : R)‖ * ((B * |t|) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (B * |t|)).mul_left ‖(1 : R)‖
  refine Summable.of_norm_bounded hsum fun n => ?_
  simpa [mul_div_assoc] using norm_peanoBakerInvTerm_le hM hB hMB n t le_rfl

lemma continuous_peanoBaker {M : ℝ → R} (hM : Continuous M) : Continuous (peanoBaker M) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set T := |t₀| + 1
  obtain ⟨B, hB, hMB⟩ := exists_norm_bound_on_abs_le hM T (by positivity)
  have hsum : Summable (fun n : ℕ => ‖(1 : R)‖ * ((B * T) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (B * T)).mul_left ‖(1 : R)‖
  have hcontOn : ContinuousOn (peanoBaker M) (Icc (-T) T) := by
    refine continuousOn_tsum (fun n => (continuous_peanoBakerTerm hM n).continuousOn) hsum
      fun n s hs => ?_
    have hsT : |s| ≤ T := abs_le.mpr hs
    have h1 := norm_peanoBakerTerm_le hM hB hMB n s hsT
    refine h1.trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsT hB) n) (by positivity)
  exact hcontOn.continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀]))

lemma continuous_peanoBakerInv {M : ℝ → R} (hM : Continuous M) : Continuous (peanoBakerInv M) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set T := |t₀| + 1
  obtain ⟨B, hB, hMB⟩ := exists_norm_bound_on_abs_le hM T (by positivity)
  have hsum : Summable (fun n : ℕ => ‖(1 : R)‖ * ((B * T) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (B * T)).mul_left ‖(1 : R)‖
  have hcontOn : ContinuousOn (peanoBakerInv M) (Icc (-T) T) := by
    refine continuousOn_tsum (fun n => (continuous_peanoBakerInvTerm hM n).continuousOn) hsum
      fun n s hs => ?_
    have hsT : |s| ≤ T := abs_le.mpr hs
    have h1 := norm_peanoBakerInvTerm_le hM hB hMB n s hsT
    refine h1.trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsT hB) n) (by positivity)
  exact hcontOn.continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀]))

omit [NormedAlgebra ℝ R] in
/-- Uniform tail estimate for a series bounded by a summable majorant `a : ℕ → ℝ`. -/
private lemma norm_tsum_sub_sum_le {f : ℕ → R} {a : ℕ → ℝ} (ha : Summable a)
    (hfa : ∀ n, ‖f n‖ ≤ a n) (N : ℕ) :
    ‖(∑' n, f n) - ∑ n ∈ Finset.range N, f n‖ ≤
      (∑' n, a n) - ∑ n ∈ Finset.range N, a n := by
  have hf : Summable f := Summable.of_norm_bounded ha hfa
  have hfn : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfa ha
  have h1 : (∑' n, f n) - ∑ n ∈ Finset.range N, f n = ∑' k, f (k + N) := by
    rw [← hf.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have h2 : (∑' n, a n) - ∑ n ∈ Finset.range N, a n = ∑' k, a (k + N) := by
    rw [← ha.sum_add_tsum_nat_add N, add_sub_cancel_left]
  rw [h1, h2]
  have hfn' : Summable (fun k => ‖f (k + N)‖) := hfn.comp_injective (add_left_injective N)
  have ha' : Summable (fun k => a (k + N)) := ha.comp_injective (add_left_injective N)
  exact (norm_tsum_le_tsum_norm hfn').trans (Summable.tsum_le_tsum (fun k => hfa (k + N)) hfn' ha')

/-- Integral equation for `peanoBaker M`: `U(t) = 1 - ∫₀ᵗ M(s) U(s) ds`. -/
theorem peanoBaker_integral_eq {M : ℝ → R} (hM : Continuous M) (t : ℝ) :
    peanoBaker M t = 1 - ∫ s in (0 : ℝ)..t, M s * peanoBaker M s := by
  obtain ⟨B, hB, hMB⟩ := exists_norm_bound_on_abs_le hM |t| (abs_nonneg t)
  set a : ℕ → ℝ := fun n => ‖(1 : R)‖ * ((B * |t|) ^ n / (n.factorial : ℝ))
  have ha : Summable a := (Real.summable_pow_div_factorial (B * |t|)).mul_left ‖(1 : R)‖
  set tail : ℕ → ℝ := fun N => (∑' n, a n) - ∑ n ∈ Finset.range N, a n
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' n, a n)).sub ha.hasSum.tendsto_sum_nat
    simpa [tail] using h
  have hint_diff : ∀ N,
      ‖(∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, M s * peanoBakerTerm M n s) -
        ∫ s in (0 : ℝ)..t, M s * peanoBaker M s‖ ≤
        B * tail N * |t| := fun N => by
    rw [norm_sub_rev]
    have hsum_int :
        ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, M s * peanoBakerTerm M n s =
          ∫ s in (0 : ℝ)..t, M s * ∑ n ∈ Finset.range N, peanoBakerTerm M n s := by
      have hcf : ∀ n, Continuous (fun s => M s * peanoBakerTerm M n s) := fun n =>
        hM.mul (continuous_peanoBakerTerm hM n)
      rw [integral_sum_range hcf t N]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [Finset.mul_sum]
    have hcontU : Continuous (fun s => M s * peanoBaker M s) :=
      hM.mul (continuous_peanoBaker hM)
    have hcontN : Continuous (fun s => M s * ∑ n ∈ Finset.range N, peanoBakerTerm M n s) :=
      hM.mul (continuous_sum_range (continuous_peanoBakerTerm hM) N)
    rw [hsum_int, ← intervalIntegral.integral_sub (hcontU.intervalIntegrable 0 t)
      (hcontN.intervalIntegrable 0 t)]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) t,
        ‖M s * peanoBaker M s - M s * ∑ n ∈ Finset.range N, peanoBakerTerm M n s‖ ≤
          B * tail N := by
      intro s hs
      have hsabs : |s| ≤ |t| := by
        rcases le_total 0 t with h0t | ht0
        · rw [uIoc_of_le h0t] at hs
          rw [abs_of_nonneg hs.1.le, abs_of_nonneg h0t]; exact hs.2
        · rw [uIoc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
      rw [← mul_sub]
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul (hMB s hsabs) ?_ (norm_nonneg _) hB
      refine norm_tsum_sub_sum_le ha (fun n => ?_) N
      refine (norm_peanoBakerTerm_le hM hB hMB n s hsabs).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsabs hB) n)
          (by positivity)) (norm_nonneg _)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [sub_zero] using hnorm
  have hlim_int : Tendsto
      (fun N => ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, M s * peanoBakerTerm M n s)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, M s * peanoBaker M s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hint_diff ?_
    have h0 : Tendsto (fun N => B * tail N * |t|) atTop (𝓝 (B * 0 * |t|)) :=
      ((tendsto_const_nhds (x := B)).mul htail_lim).mul (tendsto_const_nhds (x := |t|))
    simpa using h0
  have hpartial : ∀ N,
      1 - ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, M s * peanoBakerTerm M n s =
        ∑ n ∈ Finset.range (N + 1), peanoBakerTerm M n t := fun N => by
    rw [Finset.sum_range_succ']
    simp only [peanoBakerTerm, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  have hlim1 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), peanoBakerTerm M n t) atTop
      (𝓝 (1 - ∫ s in (0 : ℝ)..t, M s * peanoBaker M s)) := by
    have h := (tendsto_const_nhds (x := (1 : R))).sub hlim_int
    simpa only [hpartial] using h
  have hlim2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), peanoBakerTerm M n t) atTop
      (𝓝 (peanoBaker M t)) :=
    (summable_peanoBakerTerm hM t).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim2 hlim1

/-- Integral equation for `peanoBakerInv M`: `V(t) = 1 + ∫₀ᵗ V(s) M(s) ds`. -/
theorem peanoBakerInv_integral_eq {M : ℝ → R} (hM : Continuous M) (t : ℝ) :
    peanoBakerInv M t = 1 + ∫ s in (0 : ℝ)..t, peanoBakerInv M s * M s := by
  obtain ⟨B, hB, hMB⟩ := exists_norm_bound_on_abs_le hM |t| (abs_nonneg t)
  set a : ℕ → ℝ := fun n => ‖(1 : R)‖ * ((B * |t|) ^ n / (n.factorial : ℝ))
  have ha : Summable a := (Real.summable_pow_div_factorial (B * |t|)).mul_left ‖(1 : R)‖
  set tail : ℕ → ℝ := fun N => (∑' n, a n) - ∑ n ∈ Finset.range N, a n
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' n, a n)).sub ha.hasSum.tendsto_sum_nat
    simpa [tail] using h
  have hint_diff : ∀ N,
      ‖(∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, peanoBakerInvTerm M n s * M s) -
        ∫ s in (0 : ℝ)..t, peanoBakerInv M s * M s‖ ≤
        tail N * B * |t| := fun N => by
    rw [norm_sub_rev]
    have hsum_int :
        ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, peanoBakerInvTerm M n s * M s =
          ∫ s in (0 : ℝ)..t, (∑ n ∈ Finset.range N, peanoBakerInvTerm M n s) * M s := by
      have hcf : ∀ n, Continuous (fun s => peanoBakerInvTerm M n s * M s) := fun n =>
        (continuous_peanoBakerInvTerm hM n).mul hM
      rw [integral_sum_range hcf t N]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [Finset.sum_mul]
    have hcontV : Continuous (fun s => peanoBakerInv M s * M s) :=
      (continuous_peanoBakerInv hM).mul hM
    have hcontN : Continuous (fun s => (∑ n ∈ Finset.range N, peanoBakerInvTerm M n s) * M s) :=
      (continuous_sum_range (continuous_peanoBakerInvTerm hM) N).mul hM
    rw [hsum_int, ← intervalIntegral.integral_sub (hcontV.intervalIntegrable 0 t)
      (hcontN.intervalIntegrable 0 t)]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) t,
        ‖peanoBakerInv M s * M s - (∑ n ∈ Finset.range N, peanoBakerInvTerm M n s) * M s‖ ≤
          tail N * B := by
      intro s hs
      have hsabs : |s| ≤ |t| := by
        rcases le_total 0 t with h0t | ht0
        · rw [uIoc_of_le h0t] at hs
          rw [abs_of_nonneg hs.1.le, abs_of_nonneg h0t]; exact hs.2
        · rw [uIoc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
      rw [← sub_mul]
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ?_ (hMB s hsabs) (norm_nonneg _) ?_
      · refine norm_tsum_sub_sum_le ha (fun n => ?_) N
        refine (norm_peanoBakerInvTerm_le hM hB hMB n s hsabs).trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsabs hB) n)
            (by positivity)) (norm_nonneg _)
      · have h0 : 0 ≤ tail N := by
          dsimp only [tail]
          have hle := ha.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
          linarith
        exact h0
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [sub_zero] using hnorm
  have hlim_int : Tendsto
      (fun N => ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, peanoBakerInvTerm M n s * M s)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, peanoBakerInv M s * M s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hint_diff ?_
    have h0 : Tendsto (fun N => tail N * B * |t|) atTop (𝓝 (0 * B * |t|)) :=
      (htail_lim.mul (tendsto_const_nhds (x := B))).mul (tendsto_const_nhds (x := |t|))
    simpa using h0
  have hpartial : ∀ N,
      1 + ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, peanoBakerInvTerm M n s * M s =
        ∑ n ∈ Finset.range (N + 1), peanoBakerInvTerm M n t := fun N => by
    rw [Finset.sum_range_succ']
    simp only [peanoBakerInvTerm, add_comm]
  have hlim1 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), peanoBakerInvTerm M n t) atTop
      (𝓝 (1 + ∫ s in (0 : ℝ)..t, peanoBakerInv M s * M s)) := by
    have h := (tendsto_const_nhds (x := (1 : R))).add hlim_int
    simpa only [hpartial] using h
  have hlim2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), peanoBakerInvTerm M n t) atTop
      (𝓝 (peanoBakerInv M t)) :=
    (summable_peanoBakerInvTerm hM t).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim2 hlim1

/-- **ODE satisfaction:** `d/dt (peanoBaker M t) = -M(t) * peanoBaker M t` for all `t : ℝ`. -/
theorem peanoBaker_hasDerivAt {M : ℝ → R} (hM : Continuous M) (t : ℝ) :
    HasDerivAt (peanoBaker M) (-M t * peanoBaker M t) t := by
  have hc : Continuous (fun s => M s * peanoBaker M s) := hM.mul (continuous_peanoBaker hM)
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t))
    hc.continuousAt
  have hsub : HasDerivAt (fun s => (1 : R) - ∫ r in (0 : ℝ)..s, M r * peanoBaker M r)
      ((0 : R) - M t * peanoBaker M t) t :=
    (hasDerivAt_const t (1 : R)).sub hFTC
  have heq : (fun s => (1 : R) - ∫ r in (0 : ℝ)..s, M r * peanoBaker M r) = peanoBaker M :=
    funext fun s => (peanoBaker_integral_eq hM s).symm
  rw [heq] at hsub
  simpa [neg_mul] using hsub

/-- **Inverse ODE satisfaction:** `d/dt (peanoBakerInv M t) = peanoBakerInv M t * M(t)`. -/
theorem peanoBakerInv_hasDerivAt {M : ℝ → R} (hM : Continuous M) (t : ℝ) :
    HasDerivAt (peanoBakerInv M) (peanoBakerInv M t * M t) t := by
  have hc : Continuous (fun s => peanoBakerInv M s * M s) := (continuous_peanoBakerInv hM).mul hM
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t))
    hc.continuousAt
  have hadd : HasDerivAt (fun s => (1 : R) + ∫ r in (0 : ℝ)..s, peanoBakerInv M r * M r)
      ((0 : R) + peanoBakerInv M t * M t) t :=
    (hasDerivAt_const t (1 : R)).add hFTC
  have heq : (fun s => (1 : R) + ∫ r in (0 : ℝ)..s, peanoBakerInv M r * M r) = peanoBakerInv M :=
    funext fun s => (peanoBakerInv_integral_eq hM s).symm
  rw [heq] at hadd
  simpa using hadd

/-! ## Exact invertibility, cocycle law, unitarity, gauge covariance & pseudolinearization -/

/-- **Left inverse:** `peanoBakerInv M t * peanoBaker M t = 1` for all `t : ℝ`. -/
theorem peanoBakerInv_mul_peanoBaker {M : ℝ → R} (hM : Continuous M) (t : ℝ) :
    peanoBakerInv M t * peanoBaker M t = 1 := by
  have hd : ∀ s, HasDerivAt (fun r => peanoBakerInv M r * peanoBaker M r) 0 s := fun s => by
    have h := (peanoBakerInv_hasDerivAt hM s).mul (peanoBaker_hasDerivAt hM s)
    refine h.congr_deriv ?_
    simp [mul_assoc, neg_mul]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [peanoBaker_zero, peanoBakerInv_zero] using hconst

/-- **Right inverse:** `peanoBaker M t * peanoBakerInv M t = 1` for all `t : ℝ`.
Proved via `twoSidedLinearODE_eq_zero_univ` on `Z(t) = U(t) V(t) - 1`. -/
theorem peanoBaker_mul_peanoBakerInv {M : ℝ → R} (hM : Continuous M) (t : ℝ) :
    peanoBaker M t * peanoBakerInv M t = 1 := by
  set Z : ℝ → R := fun s => peanoBaker M s * peanoBakerInv M s - 1
  have hZd : ∀ s, HasDerivAt Z (-M s * Z s + Z s * M s) s := fun s => by
    have h := ((peanoBaker_hasDerivAt hM s).mul (peanoBakerInv_hasDerivAt hM s)).sub
      (hasDerivAt_const s (1 : R))
    refine h.congr_deriv ?_
    simp only [Z, sub_zero, mul_sub, sub_mul, mul_one, one_mul, neg_mul, mul_assoc]
    abel
  have hZ0 : Z 0 = 0 := by simp [Z, peanoBaker_zero, peanoBakerInv_zero]
  have hZt := twoSidedLinearODE_eq_zero_univ hM.neg hM hZd hZ0 t
  exact sub_eq_zero.mp hZt

/-- **Propagator cocycle law:**
`peanoBaker M (s + t) = peanoBaker (fun r => M (r + s)) t * peanoBaker M s`. -/
theorem peanoBaker_cocycle {M : ℝ → R} (hM : Continuous M) (s t : ℝ) :
    peanoBaker M (s + t) = peanoBaker (fun r => M (r + s)) t * peanoBaker M s := by
  set Ms : ℝ → R := fun r => M (r + s)
  have hMs : Continuous Ms := hM.comp (continuous_id.add continuous_const)
  set Z : ℝ → R := fun r => peanoBaker M (s + r) - peanoBaker Ms r * peanoBaker M s
  have hZd : ∀ r, HasDerivAt Z (-Ms r * Z r + Z r * (0 : R)) r := fun r => by
    have h1 : HasDerivAt (fun r' => peanoBaker M (s + r'))
        (-M (s + r) * peanoBaker M (s + r)) r := by
      have hc : HasDerivAt (fun r' : ℝ => s + r') 1 r := (hasDerivAt_id r).const_add s
      have hcomp := (peanoBaker_hasDerivAt hM (s + r)).scomp r hc
      rw [one_smul] at hcomp
      exact hcomp
    have h2 : HasDerivAt (fun r' => peanoBaker Ms r' * peanoBaker M s)
        ((-Ms r * peanoBaker Ms r) * peanoBaker M s) r :=
      (peanoBaker_hasDerivAt hMs r).mul_const (peanoBaker M s)
    refine (h1.sub h2).congr_deriv ?_
    simp only [Z, Ms, add_comm s r, mul_zero, add_zero, mul_sub, neg_mul, mul_assoc]
  have hZ0 : Z 0 = 0 := by simp [Z, peanoBaker_zero]
  exact sub_eq_zero.mp (twoSidedLinearODE_eq_zero_univ hMs.neg continuous_const hZd hZ0 t)

/-- **Unitarity preservation:** if `M` is skew-adjoint (`star (M t) = -M t`), then
`peanoBaker M t` is unitary (`star U * U = 1` and `U * star U = 1`). -/
theorem peanoBaker_unitary [StarRing R] [ContinuousStar R] [StarModule ℝ R]
    {M : ℝ → R} (hM : Continuous M) (hskew : ∀ t, star (M t) = -M t) (t : ℝ) :
    star (peanoBaker M t) * peanoBaker M t = 1 ∧
      peanoBaker M t * star (peanoBaker M t) = 1 := by
  let starCLM : R →L[ℝ] R :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun c x => by simp [star_smul]
      cont := continuous_star }
  have hstar_deriv : ∀ s, HasDerivAt (fun r => star (peanoBaker M r))
      (star (peanoBaker M s) * M s) s := fun s => by
    have h := starCLM.hasFDerivAt.comp_hasDerivAt s (peanoBaker_hasDerivAt hM s)
    refine h.congr_deriv ?_
    change star (-M s * peanoBaker M s) = star (peanoBaker M s) * M s
    rw [star_mul, star_neg, hskew s, neg_neg]
  have hstar_eq : ∀ s, star (peanoBaker M s) = peanoBakerInv M s := fun s => by
    set Z : ℝ → R := fun r => star (peanoBaker M r) - peanoBakerInv M r
    have hZd : ∀ r, HasDerivAt Z ((0 : R) * Z r + Z r * M r) r := fun r => by
      refine ((hstar_deriv r).sub (peanoBakerInv_hasDerivAt hM r)).congr_deriv ?_
      simp [Z, sub_mul]
    have hZ0 : Z 0 = 0 := by simp [Z, peanoBaker_zero, peanoBakerInv_zero]
    exact sub_eq_zero.mp (twoSidedLinearODE_eq_zero_univ continuous_const hM hZd hZ0 s)
  rw [hstar_eq t]
  exact ⟨peanoBakerInv_mul_peanoBaker hM t, peanoBaker_mul_peanoBakerInv hM t⟩

/-- **Interval gauge covariance of the Peano–Baker propagator:**
if `0 ∈ Icc a b`, `g, gInv : ℝ → R` are inverses on `Icc a b`, `g` has derivative `g'` on
`Icc a b`, and `M₂(s) = gInv(s) * g'(s) + gInv(s) * M₁(s) * g(s)` for all `s ∈ Icc a b`,
then `peanoBaker M₂ t = gInv(t) * peanoBaker M₁ t * g(0)` for all `t ∈ Icc a b`. -/
theorem peanoBaker_gauge_Icc {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    {M₁ M₂ g gInv g' : ℝ → R} (hM₁ : Continuous M₁) (hM₂ : Continuous M₂)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hinvL : ∀ s ∈ Icc a b, gInv s * g s = 1) (hinvR : ∀ s ∈ Icc a b, g s * gInv s = 1)
    (hgauge : ∀ s ∈ Icc a b, M₂ s = gInv s * g' s + gInv s * M₁ s * g s) :
    ∀ t ∈ Icc a b, peanoBaker M₂ t = gInv t * peanoBaker M₁ t * g 0 := by
  set Z : ℝ → R := fun s => g s * peanoBaker M₂ s - peanoBaker M₁ s * g 0
  have hgcont : ContinuousOn g (Icc a b) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hZcont : ContinuousOn Z (Icc a b) :=
    (hgcont.mul (continuous_peanoBaker hM₂).continuousOn).sub
      ((continuous_peanoBaker hM₁).continuousOn.mul continuousOn_const)
  have hZd : ∀ s ∈ Icc a b, HasDerivAt Z (-M₁ s * Z s + Z s * (0 : R)) s := fun s hs => by
    have h1 := (hg s hs).mul (peanoBaker_hasDerivAt hM₂ s)
    have h2 := (peanoBaker_hasDerivAt hM₁ s).mul_const (g 0)
    refine (h1.sub h2).congr_deriv ?_
    have hcancel : g s * M₂ s = g' s + M₁ s * g s := by
      rw [hgauge s hs, mul_add, ← mul_assoc, hinvR s hs, one_mul,
        ← mul_assoc, ← mul_assoc, hinvR s hs, one_mul]
    simp only [Z, mul_zero, add_zero, mul_sub, neg_mul]
    calc g' s * peanoBaker M₂ s + g s * -(M₂ s * peanoBaker M₂ s) -
            -(M₁ s * peanoBaker M₁ s * g 0)
        = g' s * peanoBaker M₂ s - (g s * M₂ s) * peanoBaker M₂ s +
            M₁ s * (peanoBaker M₁ s * g 0) := by
          simp only [mul_neg, sub_neg_eq_add, mul_assoc]; abel
      _ = g' s * peanoBaker M₂ s - (g' s + M₁ s * g s) * peanoBaker M₂ s +
            M₁ s * (peanoBaker M₁ s * g 0) := by rw [hcancel]
      _ = -(M₁ s * (g s * peanoBaker M₂ s)) - -(M₁ s * (peanoBaker M₁ s * g 0)) := by
          rw [add_mul, mul_assoc]; abel
  have hZ0 : Z 0 = 0 := by simp [Z, peanoBaker_zero]
  intro t ht
  have hZt : g t * peanoBaker M₂ t = peanoBaker M₁ t * g 0 :=
    sub_eq_zero.mp (twoSidedLinearODE_eq_zero h0 hM₁.neg.continuousOn continuousOn_const
      hZcont hZd hZ0 t ht)
  calc peanoBaker M₂ t = (gInv t * g t) * peanoBaker M₂ t := by rw [hinvL t ht, one_mul]
    _ = gInv t * (g t * peanoBaker M₂ t) := by rw [mul_assoc]
    _ = gInv t * (peanoBaker M₁ t * g 0) := by rw [hZt]
    _ = gInv t * peanoBaker M₁ t * g 0 := by rw [← mul_assoc]

/-- **Global gauge covariance of the Peano–Baker propagator** on all of `ℝ`. -/
theorem peanoBaker_gauge {M₁ M₂ g gInv g' : ℝ → R}
    (hM₁ : Continuous M₁) (hM₂ : Continuous M₂)
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hinvL : ∀ t, gInv t * g t = 1) (hinvR : ∀ t, g t * gInv t = 1)
    (hgauge : ∀ t, M₂ t = gInv t * g' t + gInv t * M₁ t * g t) (t : ℝ) :
    peanoBaker M₂ t = gInv t * peanoBaker M₁ t * g 0 :=
  peanoBaker_gauge_Icc (a := min 0 t) (b := max 0 t) ⟨min_le_left _ _, le_max_left _ _⟩
    hM₁ hM₂ (fun s _ => hg s) (fun s _ => hinvL s) (fun s _ => hinvR s) (fun s _ => hgauge s)
    t ⟨min_le_right _ _, le_max_right _ _⟩

/-- **Exact Non-Abelian Pseudolinearization (ODE form):**
The quotient `W(t) = U₁(t) * V₂(t)` solves `W'(t) = -M₁(t) * W(t) + W(t) * M₂(t)`. -/
theorem peanoBaker_quotient_hasDerivAt {M₁ M₂ : ℝ → R}
    (hM₁ : Continuous M₁) (hM₂ : Continuous M₂) (t : ℝ) :
    HasDerivAt (fun s => peanoBaker M₁ s * peanoBakerInv M₂ s)
      (-M₁ t * (peanoBaker M₁ t * peanoBakerInv M₂ t) +
        (peanoBaker M₁ t * peanoBakerInv M₂ t) * M₂ t) t := by
  have h := (peanoBaker_hasDerivAt hM₁ t).mul (peanoBakerInv_hasDerivAt hM₂ t)
  refine h.congr_deriv ?_
  simp [neg_mul, mul_assoc]

/-- **Exact Non-Abelian Pseudolinearization (Integral / Duhamel form):**
`U₁(T) V₂(T) - 1 = -∫₀ᵀ U₁(T) V₁(s) (M₁(s) - M₂(s)) U₂(s) V₂(T) ds`. -/
theorem peanoBaker_quotient_sub_one_eq_integral {M₁ M₂ : ℝ → R}
    (hM₁ : Continuous M₁) (hM₂ : Continuous M₂) (T : ℝ) :
    peanoBaker M₁ T * peanoBakerInv M₂ T - 1 =
      -(∫ s in (0 : ℝ)..T,
        peanoBaker M₁ T * peanoBakerInv M₁ s * (M₁ s - M₂ s) *
          peanoBaker M₂ s * peanoBakerInv M₂ T) := by
  set F : ℝ → R := fun s =>
    peanoBaker M₁ T * (peanoBakerInv M₁ s * peanoBaker M₂ s) * peanoBakerInv M₂ T
  have hFd : ∀ s, HasDerivAt F
      (peanoBaker M₁ T * peanoBakerInv M₁ s * (M₁ s - M₂ s) *
        peanoBaker M₂ s * peanoBakerInv M₂ T) s := fun s => by
    have hmid := (peanoBakerInv_hasDerivAt hM₁ s).mul (peanoBaker_hasDerivAt hM₂ s)
    have hfull := (hmid.const_mul (peanoBaker M₁ T)).mul_const (peanoBakerInv M₂ T)
    refine hfull.congr_deriv ?_
    calc peanoBaker M₁ T *
            (peanoBakerInv M₁ s * M₁ s * peanoBaker M₂ s +
              peanoBakerInv M₁ s * (-M₂ s * peanoBaker M₂ s)) *
            peanoBakerInv M₂ T
        = peanoBaker M₁ T *
            (peanoBakerInv M₁ s * (M₁ s - M₂ s) * peanoBaker M₂ s) *
            peanoBakerInv M₂ T := by
          congr 2
          rw [mul_sub, sub_mul, sub_eq_add_neg, mul_assoc, mul_assoc, neg_mul, mul_neg]
      _ = peanoBaker M₁ T * peanoBakerInv M₁ s * (M₁ s - M₂ s) *
            peanoBaker M₂ s * peanoBakerInv M₂ T := by
          simp only [mul_assoc]
  have hFcont : Continuous (fun s =>
      peanoBaker M₁ T * peanoBakerInv M₁ s * (M₁ s - M₂ s) *
        peanoBaker M₂ s * peanoBakerInv M₂ T) :=
    ((((continuous_const.mul (continuous_peanoBakerInv hM₁)).mul (hM₁.sub hM₂)).mul
      (continuous_peanoBaker hM₂)).mul continuous_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hFd s) (hFcont.intervalIntegrable 0 T)
  have hF0 : F 0 = peanoBaker M₁ T * peanoBakerInv M₂ T := by
    simp [F, peanoBaker_zero, peanoBakerInv_zero]
  have hFT : F T = 1 := by
    calc F T = (peanoBaker M₁ T * peanoBakerInv M₁ T) *
            (peanoBaker M₂ T * peanoBakerInv M₂ T) := by
          simp [F, mul_assoc]
      _ = 1 * 1 := by
          rw [peanoBaker_mul_peanoBakerInv hM₁ T, peanoBaker_mul_peanoBakerInv hM₂ T]
      _ = 1 := one_mul 1
  rw [hFTC, hFT, hF0]
  abel

end PeanoBaker

end MathlibExt.Analysis.ODE.LinearMatrixODE
