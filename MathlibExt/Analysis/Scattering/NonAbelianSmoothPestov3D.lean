/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.ODE.LinearMatrixODE
public import MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
public import Mathlib.Analysis.Matrix.Normed

/-!
# Smooth (Non-Analytic) Curved 2D & 3D Non-Abelian X-Ray Gauge Equivalence via Matrix Pestov

This module establishes **Rung 3B** of the `NAX3D` program, moving completely beyond real-analytic
connections/Higgs fields (`NonAbelianGlobalAnalytic3D`) to **arbitrary `C³` smooth (non-analytic!)
matrix connections and Higgs fields `(A, Φ)` in `End(ℝ^m)`** with **no unitarity assumption** and
an **explicit closed-form smallness threshold**:

1. **Exact Matrix-Valued Curved 2D Pestov Identity (`Section 1`):**
   - `matSmInner`, `matSmNormSq`, `matSmWeightedSq`: Frobenius-inner-product Liouville energy on
     `[-L/2, L/2]² × [-π, π]` for `m × m` real matrices (`MatR m := Matrix (Fin m) (Fin m) ℝ`).
   - `matPestov_identity_2D`: exact curved-surface matrix Pestov identity
     `‖X_μ (V U)‖_F² + ‖X_μ U‖_F² - ⟪K · V U, V U⟫_F = ‖V (X_μ U)‖_F²`
     with ZERO curvature or smallness restriction (proved entrywise from `pestov_identity_2D`).

2. **Exact Algebraic Degree-≤1 Cancellation & Non-Abelian Energy Identity (`Section 2`):**
   - `matAngAvg U (x, y) := (1 / (2π)) ∫_{-π}^π U(x, y, θ) dθ` (0-th angular mode) and
     `matAngOsc U := U - matAngAvg U` (mean-zero angular fluctuation).
   - `periodic_meanZero_L2_le_deriv_L2`: elementary 1D periodic Wirtinger-Poincaré bound
     `∫_{-π}^π h(θ)² dθ ≤ (2π)² ∫_{-π}^π (h'(θ))² dθ` for any `C¹` `2π`-periodic `h` with zero mean.
   - `matPestov_deg1_cancellation`: exact algebraic cancellation of ALL mode-0 and mode-±1 gauge
     terms `F₀(x) + F₁(x, θ)` in `‖V (F₀ + F₁ + E)‖_F² - ‖F₀ + F₁ + E‖_F² = ‖V E‖_F² - ‖F₀ + E‖_F²`!
   - `naSmooth_curved_2D_energy_ineq`: for any `C³` non-Abelian transport quotient `W = 1 + U`
     (`U` Pestov-admissible, `W|_{∂Q_L} = 1`) solving
     `X_μ W = -(A₁(x, θ) + Φ₁(x)) W + W (A₂(x, θ) + Φ₂(x))`
     on a non-positively curved surface `(Q_L, e^{2μ} I₂)` (`K ≤ 0`),
     `‖X_μ (V U)‖_F² + ‖F₀ + E‖_F² ≤ M_eff² ‖V U‖_F²`
     with an explicit closed-form constant `M_eff` in terms of the Frobenius sup bounds of
     `(A₁, Φ₁, A₂, Φ₂)` and `e^{-μ}`!

3. **Unconditional Smooth (`C³`, Non-Analytic, Non-Unitary) Curved 2D & 3D Cube Gauge
   Equivalence (`Section 3`):**
   - `naSmooth_curved_2D_gaugeEquiv`: whenever `C_P * M_eff² < 1` on `(Q_L, e^{2μ} I₂)` (`K ≤ 0`),
     `V U = 0` everywhere on `Q_L × [-π, π]`, so `g(x, y) := W(x, y, 0)` is a smooth `C³`
     boundary-fixing gauge (`g|_{∂Q_L} = 1`) intertwining `(A₁, Φ₁)` and `(A₂, Φ₂)` everywhere on
     `[-L/2, L/2]²`!
   - `naSmooth_3D_cube_gaugeEquiv`: on the 3D cube `[-L/2, L/2]³`, combining horizontal `z`-slices
     and vertical `x`-slices and gluing `g_z(x, y) = h_x(y, z)` along every `y`-line via
     `LinearMatrixODE.twoSidedLinearODE_eq_zero` produces a SINGLE global 3D boundary-fixing gauge
     `g` (`g = 1` on ALL 6 faces of `∂([-L/2, L/2]³)`) intertwining all three connection components
     `(A₀, A₁, A₂)` and the Higgs field `Φ` everywhere on `[-L/2, L/2]³`!
-/

set_option autoImplicit false

@[expose] public section

open Real Metric Set Filter Topology MeasureTheory intervalIntegral Matrix
open scoped RealInnerProductSpace NNReal ENNReal BigOperators Matrix
open MathlibExt.Analysis.ODE.LinearMatrixODE
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3 e2)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov

namespace MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D

/-- Real `m × m` matrices (entrywise `C³` smooth matrix fields). -/
abbrev MatR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

/-- Frobenius inner product squared of a real `m × m` matrix: `∑_{i,j} M_{ij}²`. -/
def frobSq {m : ℕ} (M : MatR m) : ℝ := ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2

lemma frobSq_nonneg {m : ℕ} (M : MatR m) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma cont_finset_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    have hs_int := intervalIntegrable_finset_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [hfun, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs_int,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma intervalIntegral_nonpos {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, f x ≤ 0) : ∫ x in a..b, f x ≤ 0 := by
  have h := intervalIntegral.integral_nonneg (μ := volume) hab (f := fun x => -f x) fun x hx =>
    neg_nonneg.mpr (hf x hx)
  rw [intervalIntegral.integral_neg] at h
  linarith

private lemma intervalIntegral_sq_le_len_mul_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    set c : ℝ := (∫ t in a..b, f t) / (b - a)
    have hnn : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have hexp : ∫ t in a..b, (f t - c) ^ 2 =
        (∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a) := by
      have hfun : (fun t => (f t - c) ^ 2) = fun t => (f t ^ 2 - (2 * c) * f t) + c ^ 2 :=
        funext fun t => by ring
      have hi1 : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
        (hf.pow 2).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun t => (2 * c) * f t) volume a b :=
        (continuous_const.mul hf).intervalIntegrable a b
      rw [hfun, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hexp] at hnn
    have hmul := mul_nonneg hnn hlt.le
    have hsimp : ((∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a)) *
        (b - a) = (b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2 := by
      dsimp only [c]; field_simp [hlt.ne']; ring
    linarith

/-- Exact Frobenius submultiplicativity: `frobSq (A * B) ≤ frobSq A * frobSq B`. -/
lemma frobSq_mul_le {m : ℕ} (A B : MatR m) : frobSq (A * B) ≤ frobSq A * frobSq B := by
  unfold frobSq
  have hentry : ∀ i j : Fin m,
      ((A * B) i j) ^ 2 ≤ (∑ k : Fin m, (A i k) ^ 2) * (∑ k : Fin m, (B k j) ^ 2) := fun i j => by
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
  calc ∑ i : Fin m, ∑ j : Fin m, ((A * B) i j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin m,
          (∑ k : Fin m, (A i k) ^ 2) * (∑ k : Fin m, (B k j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = ∑ i : Fin m, (∑ k : Fin m, (A i k) ^ 2) * ∑ j : Fin m, ∑ k : Fin m, (B k j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
    _ = (∑ i : Fin m, ∑ k : Fin m, (A i k) ^ 2) * ∑ j : Fin m, ∑ k : Fin m, (B k j) ^ 2 := by
        rw [← Finset.sum_mul]
    _ = (∑ i : Fin m, ∑ k : Fin m, (A i k) ^ 2) * ∑ k : Fin m, ∑ j : Fin m, (B k j) ^ 2 := by
        congr 1; rw [Finset.sum_comm]

/-! ## Section 1: Exact Matrix-Valued Curved 2D Pestov Identity -/

section MatrixPestov2D

/-- Matrix Liouville inner product `∑_{i,j} smInner L μ (U · i j) (V · i j)`. -/
noncomputable def matSmInner {m : ℕ} (L : ℝ) (μ : R2 → ℝ) (U V : R3 → MatR m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, smInner L μ (fun p => U p i j) (fun p => V p i j)

/-- Matrix Liouville Frobenius `L²` norm squared `‖U‖_F² = ∑_{i,j} smNormSq L μ (U · i j)`. -/
noncomputable def matSmNormSq {m : ℕ} (L : ℝ) (μ : R2 → ℝ) (U : R3 → MatR m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, smNormSq L μ (fun p => U p i j)

/-- Curvature-weighted matrix Liouville quadratic form. -/
noncomputable def matSmWeightedSq {m : ℕ} (L : ℝ) (μ : R2 → ℝ) (w : R3 → ℝ)
    (U : R3 → MatR m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, smWeightedSq L μ w (fun p => U p i j)

/-- Entrywise vertical derivative `V U` of a matrix field on `S M₀`. -/
noncomputable def matVfV {m : ℕ} (U : R3 → MatR m) (p : R3) : MatR m :=
  fun i j => vfV (fun z => U z i j) p

/-- Entrywise geodesic derivative `X_μ U` of a matrix field on `S M₀`. -/
noncomputable def matVfX {m : ℕ} (μ : R2 → ℝ) (U : R3 → MatR m) (p : R3) : MatR m :=
  fun i j => vfX μ (fun z => U z i j) p

/-- Matrix Pestov admissibility (`2π`-periodic in `θ` and `0` on `∂([-L/2, L/2]²)` entrywise). -/
def IsMatPestovAdmissible {m : ℕ} (L : ℝ) (U : R3 → MatR m) : Prop :=
  ∀ i j : Fin m, IsPestovAdmissible L (fun p => U p i j)

/-- **Exact Matrix-Valued Curved 2D Pestov Identity (Zero Curvature Restriction!):**
On ANY conformal surface `(Q_L, e^{2μ} I₂)` and for ANY entrywise `C³` Pestov-admissible matrix
field `U : R3 → MatR m`:
`‖X_μ (V U)‖_F² + ‖X_μ U‖_F² - ⟪K · V U, V U⟫_F = ‖V (X_μ U)‖_F²`. -/
theorem matPestov_identity_2D {m : ℕ} (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {U : R3 → MatR m} (hU : ∀ i j : Fin m, ContDiff ℝ 3 (fun p => U p i j))
    (hadm : IsMatPestovAdmissible L U) :
    matSmNormSq L μ (matVfX μ (matVfV U)) + matSmNormSq L μ (matVfX μ U) -
        matSmWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (matVfV U) =
      matSmNormSq L μ (matVfV (matVfX μ U)) := by
  unfold matSmNormSq matSmWeightedSq matVfX matVfV
  have hid : ∀ i j : Fin m,
      smNormSq L μ (vfX μ (vfV (fun p => U p i j))) + smNormSq L μ (vfX μ (fun p => U p i j)) -
          smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV (fun p => U p i j)) =
        smNormSq L μ (vfV (vfX μ (fun p => U p i j))) := fun i j =>
    pestov_identity_2D L hμ (hU i j) (hadm i j)
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hid i j

end MatrixPestov2D

/-! ## Section 2: Elementary Periodic Wirtinger & Exact Algebraic Degree-≤1 Cancellation -/

section DegreeOneCancellation

/-- **Elementary 1D Periodic Wirtinger-Poincaré Bound (`12-line FTC proof`, zero Fourier series):**
for any `C¹` `2π`-periodic `h : ℝ → ℝ` with zero mean `∫_{-π}^π h(θ) dθ = 0`,
`∫_{-π}^π h(θ)² dθ ≤ (2π)² ∫_{-π}^π (h'(θ))² dθ`. -/
theorem periodic_meanZero_L2_le_deriv_L2 {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hmean : ∫ θ in (-Real.pi)..Real.pi, h θ = 0) :
    ∫ θ in (-Real.pi)..Real.pi, h θ ^ 2 ≤
      (2 * Real.pi) ^ 2 * ∫ θ in (-Real.pi)..Real.pi, deriv h θ ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhd : Continuous (deriv h) := hh.continuous_deriv (by simp)
  -- Since `∫_{-π}^π h = 0` and `h` is continuous, `∃ θ₀ ∈ [-π, π], h θ₀ = 0`:
  have hroot : ∃ θ₀ ∈ Set.Icc (-Real.pi) Real.pi, h θ₀ = 0 := by
    by_contra hno
    push Not at hno
    have hconn : IsPreconnected (Set.Icc (-Real.pi) Real.pi) := isPreconnected_Icc
    have hpos_or_neg : (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 < h θ) ∨
        (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, h θ < 0) := by
      rcases lt_or_gt_of_ne (hno 0 ⟨by linarith, hpi.le⟩) with hneg0 | hpos0
      · right
        intro θ hθ
        rcases lt_or_gt_of_ne (hno θ hθ) with hlt | hgt
        · exact hlt
        · have hmem : (0 : ℝ) ∈ Set.Icc (h 0) (h θ) := ⟨hneg0.le, hgt.le⟩
          have hsub := intermediate_value_Icc' (a := min 0 θ) (b := max 0 θ) (min_le_max)
            (hh.continuous.continuousOn)
          rcases le_total 0 θ with h0θ | hθ0
          · have hiv := intermediate_value_Icc h0θ hh.continuous.continuousOn hmem
            rcases hiv with ⟨c, hc, hc0⟩
            exact absurd hc0 (hno c ⟨by linarith [hc.1], le_trans hc.2 hθ.2⟩)
          · have hiv := intermediate_value_Icc' hθ0 hh.continuous.continuousOn hmem
            rcases hiv with ⟨c, hc, hc0⟩
            exact absurd hc0 (hno c ⟨le_trans hθ.1 hc.1, by linarith [hc.2]⟩)
      · left
        intro θ hθ
        rcases lt_or_gt_of_ne (hno θ hθ) with hlt | hgt
        · have hmem : (0 : ℝ) ∈ Set.Icc (h θ) (h 0) := ⟨hlt.le, hpos0.le⟩
          rcases le_total 0 θ with h0θ | hθ0
          · have hiv := intermediate_value_Icc' h0θ hh.continuous.continuousOn hmem
            rcases hiv with ⟨c, hc, hc0⟩
            exact absurd hc0 (hno c ⟨by linarith [hc.1], le_trans hc.2 hθ.2⟩)
          · have hiv := intermediate_value_Icc hθ0 hh.continuous.continuousOn hmem
            rcases hiv with ⟨c, hc, hc0⟩
            exact absurd hc0 (hno c ⟨le_trans hθ.1 hc.1, by linarith [hc.2]⟩)
        · exact hgt
    rcases hpos_or_neg with hpos | hneg
    · have hgt : 0 < ∫ θ in (-Real.pi)..Real.pi, h θ :=
        intervalIntegral.integral_pos (by linarith) hh.continuous.continuousOn
          (fun θ hθ => (hpos θ ⟨hθ.1.le, hθ.2⟩).le)
          ⟨0, ⟨by linarith, by linarith⟩, hpos 0 ⟨by linarith, hpi.le⟩⟩
      linarith
    · have hlt : ∫ θ in (-Real.pi)..Real.pi, h θ < 0 := by
        have hgt : 0 < ∫ θ in (-Real.pi)..Real.pi, -h θ :=
          intervalIntegral.integral_pos (by linarith) hh.continuous.neg.continuousOn
            (fun θ hθ => neg_nonneg.mpr (hneg θ ⟨hθ.1.le, hθ.2⟩).le)
            ⟨0, ⟨by linarith, by linarith⟩, neg_pos.mpr (hneg 0 ⟨by linarith, hpi.le⟩)⟩
        rw [intervalIntegral.integral_neg] at hgt; linarith
      linarith
  rcases hroot with ⟨θ₀, hθ₀, h0⟩
  -- For every `θ ∈ [-π, π]`, `h θ ^ 2 ≤ (2π) * ∫_{-π}^π (deriv h) ^ 2` by FTC + Cauchy–Schwarz:
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      h θ ^ 2 ≤ (2 * Real.pi) * ∫ t in (-Real.pi)..Real.pi, deriv h t ^ 2 := by
    intro θ hθ
    have hftc : ∫ t in θ₀..θ, deriv h t = h θ := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hh.differentiable (by simp) t).hasDerivAt) (hhd.intervalIntegrable θ₀ θ)
      linarith
    have hcs : (∫ t in θ₀..θ, deriv h t) ^ 2 ≤ |θ - θ₀| * |∫ t in θ₀..θ, deriv h t ^ 2| := by
      rcases le_total θ₀ θ with hle | hle
      · have h1 := intervalIntegral_sq_le_len_mul_sq hle hhd
        have hnn : 0 ≤ ∫ t in θ₀..θ, deriv h t ^ 2 :=
          intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
        exact h1
      · rw [intervalIntegral.integral_symm θ θ₀, neg_sq, intervalIntegral.integral_symm θ θ₀,
          abs_neg, abs_sub_comm]
        have h1 := intervalIntegral_sq_le_len_mul_sq hle hhd
        have hnn : 0 ≤ ∫ t in θ..θ₀, deriv h t ^ 2 :=
          intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
        exact h1
    have hlen_le : |θ - θ₀| ≤ 2 * Real.pi := by
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hθ₀.1, hθ₀.2]
    have hint_le : |∫ t in θ₀..θ, deriv h t ^ 2| ≤ ∫ t in (-Real.pi)..Real.pi, deriv h t ^ 2 := by
      rcases le_total θ₀ θ with hle | hle
      · have hnn : 0 ≤ ∫ t in θ₀..θ, deriv h t ^ 2 :=
          intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
        rw [abs_of_nonneg hnn]
        have h1 : ∫ t in (-Real.pi)..θ₀, deriv h t ^ 2 ≥ 0 :=
          intervalIntegral.integral_nonneg hθ₀.1 fun _ _ => sq_nonneg _
        have h2 : ∫ t in θ..Real.pi, deriv h t ^ 2 ≥ 0 :=
          intervalIntegral.integral_nonneg hθ.2 fun _ _ => sq_nonneg _
        have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hhd.pow 2).intervalIntegrable (-Real.pi) θ₀) ((hhd.pow 2).intervalIntegrable θ₀ θ)
        have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hhd.pow 2).intervalIntegrable (-Real.pi) θ) ((hhd.pow 2).intervalIntegrable θ Real.pi)
        simp only [Pi.pow_apply] at ha hb
        linarith
      · rw [intervalIntegral.integral_symm θ θ₀, abs_neg]
        have hnn : 0 ≤ ∫ t in θ..θ₀, deriv h t ^ 2 :=
          intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
        rw [abs_of_nonneg hnn]
        have h1 : ∫ t in (-Real.pi)..θ, deriv h t ^ 2 ≥ 0 :=
          intervalIntegral.integral_nonneg hθ.1 fun _ _ => sq_nonneg _
        have h2 : ∫ t in θ₀..Real.pi, deriv h t ^ 2 ≥ 0 :=
          intervalIntegral.integral_nonneg hθ₀.2 fun _ _ => sq_nonneg _
        have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hhd.pow 2).intervalIntegrable (-Real.pi) θ) ((hhd.pow 2).intervalIntegrable θ θ₀)
        have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hhd.pow 2).intervalIntegrable (-Real.pi) θ₀) ((hhd.pow 2).intervalIntegrable θ₀ Real.pi)
        simp only [Pi.pow_apply] at ha hb
        linarith
    rw [← hftc]
    have hnn_tot : 0 ≤ ∫ t in (-Real.pi)..Real.pi, deriv h t ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    calc (∫ t in θ₀..θ, deriv h t) ^ 2
        ≤ |θ - θ₀| * |∫ t in θ₀..θ, deriv h t ^ 2| := hcs
      _ ≤ (2 * Real.pi) * (∫ t in (-Real.pi)..Real.pi, deriv h t ^ 2) :=
          mul_le_mul hlen_le hint_le (abs_nonneg _) (by positivity)
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    ((hh.continuous.pow 2).intervalIntegrable (-Real.pi) Real.pi)
    (intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  calc ∫ θ in (-Real.pi)..Real.pi, h θ ^ 2
      ≤ (Real.pi - -Real.pi) * ((2 * Real.pi) * ∫ t in (-Real.pi)..Real.pi, deriv h t ^ 2) := hint
    _ = (2 * Real.pi) ^ 2 * ∫ t in (-Real.pi)..Real.pi, deriv h t ^ 2 := by ring

/-- **Exact 1D Algebraic Cancellation of Degree-≤1 Angular Modes (15-line FTC proof):**
for ANY constants `a b c : ℝ` and ANY `C¹` function `e : ℝ → ℝ` with `e π = e (-π)`,
setting `g θ = a + b cos θ + c sin θ + e θ`, all mode-0 and mode-±1 cross terms cancel
identically in `∫ (g')² - ∫ g²`:
`∫_{-π}^π (g'(θ))² dθ - ∫_{-π}^π g(θ)² dθ = ∫_{-π}^π (e'(θ))² dθ - ∫_{-π}^π (a + e(θ))² dθ`. -/
theorem periodic_deg1_cancellation (a b c : ℝ) {e : ℝ → ℝ} (he : ContDiff ℝ 1 e)
    (hper : e Real.pi = e (-Real.pi)) :
    let g : ℝ → ℝ := fun θ => a + b * Real.cos θ + c * Real.sin θ + e θ
    (∫ θ in (-Real.pi)..Real.pi, deriv g θ ^ 2) - (∫ θ in (-Real.pi)..Real.pi, g θ ^ 2) =
      (∫ θ in (-Real.pi)..Real.pi, deriv e θ ^ 2) -
        (∫ θ in (-Real.pi)..Real.pi, (a + e θ) ^ 2) := by
  intro g
  let f₁ : ℝ → ℝ := fun θ => b * Real.cos θ + c * Real.sin θ
  let f₁' : ℝ → ℝ := fun θ => -b * Real.sin θ + c * Real.cos θ
  let P : ℝ → ℝ := fun θ => f₁' θ * (f₁ θ + 2 * (a + e θ))
  have hed : Continuous (deriv e) := he.continuous_deriv (by simp)
  have hf₁ : ∀ θ : ℝ, HasDerivAt f₁ (f₁' θ) θ := fun θ => by
    have hc := (Real.hasDerivAt_cos θ).const_mul b
    have hs := (Real.hasDerivAt_sin θ).const_mul c
    exact (hc.fun_add hs).congr_deriv (by dsimp only [f₁']; ring)
  have hf₁' : ∀ θ : ℝ, HasDerivAt f₁' (-f₁ θ) θ := fun θ => by
    have hs := (Real.hasDerivAt_sin θ).const_mul (-b)
    have hc := (Real.hasDerivAt_cos θ).const_mul c
    exact (hs.fun_add hc).congr_deriv (by dsimp only [f₁]; ring)
  have hgd : ∀ θ : ℝ, HasDerivAt g (f₁' θ + deriv e θ) θ := fun θ => by
    have h1 := ((hasDerivAt_const θ a).fun_add (hf₁ θ)).fun_add
      ((he.differentiable (by simp) θ).hasDerivAt)
    have heq : (fun t : ℝ => a + f₁ t + e t) = g := funext fun t => by simp [g, f₁]; ring
    rw [heq] at h1
    exact h1.congr_deriv (by ring)
  have hderiv_g : ∀ θ : ℝ, deriv g θ = f₁' θ + deriv e θ := fun θ => (hgd θ).deriv
  have hP_deriv : ∀ θ : ℝ,
      HasDerivAt P ((deriv g θ ^ 2 - g θ ^ 2) - (deriv e θ ^ 2 - (a + e θ) ^ 2)) θ := fun θ => by
    have h2 : HasDerivAt (fun t : ℝ => f₁ t + 2 * (a + e t)) (f₁' θ + 2 * deriv e θ) θ := by
      have hae : HasDerivAt (fun t : ℝ => a + e t) (deriv e θ) θ :=
        ((hasDerivAt_const θ a).fun_add ((he.differentiable (by simp) θ).hasDerivAt)).congr_deriv
          (by ring)
      exact (hf₁ θ).fun_add (hae.const_mul 2)
    have hprod := (hf₁' θ).fun_mul h2
    convert hprod using 1
    rw [hderiv_g θ]
    simp only [g, f₁, f₁']
    ring
  have hcont_g : Continuous g := by
    change Continuous (fun θ : ℝ => a + b * Real.cos θ + c * Real.sin θ + e θ)
    have hce := he.continuous
    fun_prop
  have hcont_dg : Continuous (deriv g) := by
    have heq : deriv g = fun θ => f₁' θ + deriv e θ := funext hderiv_g
    rw [heq]
    change Continuous (fun θ : ℝ => -b * Real.sin θ + c * Real.cos θ + deriv e θ)
    fun_prop
  have hcont_rhs : Continuous (fun θ : ℝ =>
      (deriv g θ ^ 2 - g θ ^ 2) - (deriv e θ ^ 2 - (a + e θ) ^ 2)) := by
    have hce := he.continuous
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hP_deriv θ) (hcont_rhs.intervalIntegrable (-Real.pi) Real.pi)
  have hP_per : P Real.pi = P (-Real.pi) := by
    simp only [P, f₁, f₁', Real.cos_neg, Real.sin_pi, Real.sin_neg, hper]; ring
  rw [hP_per, sub_self] at hftc
  have hsplit : (∫ θ in (-Real.pi)..Real.pi,
      ((deriv g θ ^ 2 - g θ ^ 2) - (deriv e θ ^ 2 - (a + e θ) ^ 2))) =
      ((∫ θ in (-Real.pi)..Real.pi, deriv g θ ^ 2) - (∫ θ in (-Real.pi)..Real.pi, g θ ^ 2)) -
      ((∫ θ in (-Real.pi)..Real.pi, deriv e θ ^ 2) -
        (∫ θ in (-Real.pi)..Real.pi, (a + e θ) ^ 2)) := by
    have hce := he.continuous
    have hi1 : IntervalIntegrable (fun θ => deriv g θ ^ 2) volume (-Real.pi) Real.pi :=
      (hcont_dg.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => g θ ^ 2) volume (-Real.pi) Real.pi :=
      (hcont_g.pow 2).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ => deriv e θ ^ 2) volume (-Real.pi) Real.pi :=
      (hed.pow 2).intervalIntegrable _ _
    have hi4 : IntervalIntegrable (fun θ => (a + e θ) ^ 2) volume (-Real.pi) Real.pi :=
      ((continuous_const.add hce).pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1.sub hi2) (hi3.sub hi4),
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_sub hi3 hi4]
  linarith

private lemma mk3_eq_lin' (x y θ : ℝ) :
    mk3 x y θ = x • b3 0 + y • b3 1 + θ • b3 2 := by
  ext j; match j with
  | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
  | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
  | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]

private lemma mk2_eq_lin' (x y : ℝ) :
    mk2 x y = x • e2 0 + y • e2 1 := by
  ext j; match j with
  | 0 => simp [mk2, e2]
  | 1 => simp [mk2, e2]

private lemma continuous_mk3_prod' :
    Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
      fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 :=
    funext fun p => mk3_eq_lin' p.1.1 p.1.2 p.2
  rw [heq]; fun_prop

private lemma continuous_mk2_prod' :
    Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => mk2 p.1 p.2) = fun p => p.1 • e2 0 + p.2 • e2 1 :=
    funext fun p => mk2_eq_lin' p.1 p.2
  rw [heq]; fun_prop

private lemma contDiff_mk3_theta (x y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => mk3 x y θ) := by
  have heq : (fun θ : ℝ => mk3 x y θ) = fun θ => (x • b3 0 + y • b3 1) + θ • b3 2 :=
    funext fun θ => mk3_eq_lin' x y θ
  rw [heq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma hasDerivAt_mk3_theta (x y θ : ℝ) :
    HasDerivAt (fun t : ℝ => mk3 x y t) (b3 2) θ := by
  have heq : (fun t : ℝ => mk3 x y t) = fun t => (x • b3 0 + y • b3 1) + t • b3 2 :=
    funext fun t => mk3_eq_lin' x y t
  rw [heq]
  simpa using ((hasDerivAt_id θ).smul_const (b3 2)).const_add (x • b3 0 + y • b3 1)

private lemma vfV_eq_deriv_mk3 {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (x y θ : ℝ) :
    vfV f (mk3 x y θ) = deriv (fun t : ℝ => f (mk3 x y t)) θ := by
  have hd : HasDerivAt (fun t : ℝ => f (mk3 x y t)) (vfV f (mk3 x y θ)) θ :=
    (hf.differentiable (by simp) (mk3 x y θ)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_mk3_theta x y θ)
  exact hd.deriv.symm

private lemma contDiff_dR_local {n : ℕ} {u : R3 → ℝ} (hu : ContDiff ℝ (n + 1 : ℕ) u) (j : Fin 3) :
    ContDiff ℝ n (dR j u) := by
  have hf := hu.fderiv_right (m := n) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp hf

private lemma contDiff_d2_local {n : ℕ} {f : R2 → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (k : Fin 2) :
    ContDiff ℝ n (d2 k f) := by
  have hd := hf.fderiv_right (m := n) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (e2 k)).contDiff.comp hd

private lemma contDiff_vfX_one {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (vfX μ u) := by
  have hxy : ContDiff ℝ 1 xy2 := contDiff_xy2.of_le (by simp)
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by simp)
  have hμ_exp : ContDiff ℝ 1 (fun p : R3 => Real.exp (-μ (xy2 p))) :=
    ((hμ1.comp hxy).neg).exp
  have hp2 : ContDiff ℝ 1 (fun p : R3 => p 2) :=
    ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hcos : ContDiff ℝ 1 (fun p : R3 => Real.cos (p 2)) := Real.contDiff_cos.comp hp2
  have hsin : ContDiff ℝ 1 (fun p : R3 => Real.sin (p 2)) := Real.contDiff_sin.comp hp2
  have hd0 : ContDiff ℝ 1 (dR 0 u) := contDiff_dR_local hu 0
  have hd1 : ContDiff ℝ 1 (dR 1 u) := contDiff_dR_local hu 1
  have hd2 : ContDiff ℝ 1 (dR 2 u) := contDiff_dR_local hu 2
  have hm0 : ContDiff ℝ 1 (fun p : R3 => d2 0 μ (xy2 p)) := (contDiff_d2_local hμ 0).comp hxy
  have hm1 : ContDiff ℝ 1 (fun p : R3 => d2 1 μ (xy2 p)) := (contDiff_d2_local hμ 1).comp hxy
  exact hμ_exp.mul (((hcos.mul hd0).add (hsin.mul hd1)).add
    (((hm0.neg.mul hsin).add (hm1.mul hcos)).mul hd2))

/-- Angular mean (0-th Fourier mode) of a matrix field `U : R3 → MatR m`. -/
noncomputable def matAngAvg {m : ℕ} (U : R3 → MatR m) (q : R2) : MatR m :=
  fun i j => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, U (mk3 (q 0) (q 1) θ) i j

/-- Mean-zero angular fluctuation `U_osc(x, y, θ) = U(x, y, θ) - U₀(x, y)`. -/
noncomputable def matAngOsc {m : ℕ} (U : R3 → MatR m) (p : R3) : MatR m :=
  U p - matAngAvg U (xy2 p)

lemma continuous_matAngAvg_entry {m : ℕ} {U : R3 → MatR m}
    (hU : ∀ i j : Fin m, Continuous (fun p => U p i j)) (i j : Fin m) :
    Continuous (fun q : R2 => matAngAvg U q i j) := by
  unfold matAngAvg
  have hcomp : Continuous (fun p : R2 × ℝ => U (mk3 (p.1 0) (p.1 1) p.2) i j) := by
    have hmap : Continuous (fun p : R2 × ℝ => mk3 (p.1 0) (p.1 1) p.2) := by
      have heq : (fun p : R2 × ℝ => mk3 (p.1 0) (p.1 1) p.2) =
          fun p => (p.1 0) • b3 0 + (p.1 1) • b3 1 + p.2 • b3 2 :=
        funext fun p => mk3_eq_lin' (p.1 0) (p.1 1) p.2
      rw [heq]; fun_prop
    exact (hU i j).comp hmap
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcomp (-Real.pi) Real.pi)

lemma continuous_matAngOsc_entry {m : ℕ} {U : R3 → MatR m}
    (hU : ∀ i j : Fin m, Continuous (fun p => U p i j)) (i j : Fin m) :
    Continuous (fun p : R3 => matAngOsc U p i j) :=
  (hU i j).sub ((continuous_matAngAvg_entry hU i j).comp contDiff_xy2.continuous)

lemma integral_matAngOsc_eq_zero {m : ℕ} {U : R3 → MatR m}
    (hU : ∀ i j : Fin m, Continuous (fun p => U p i j)) (x y : ℝ) (i j : Fin m) :
    ∫ θ in (-Real.pi)..Real.pi, matAngOsc U (mk3 x y θ) i j = 0 := by
  have hxy : ∀ θ : ℝ, xy2 (mk3 x y θ) = mk2 x y := fun θ => by ext k; fin_cases k <;> rfl
  have hcont : Continuous (fun θ : ℝ => U (mk3 x y θ) i j) :=
    (hU i j).comp (contDiff_mk3_theta x y).continuous
  simp only [matAngOsc, Matrix.sub_apply, hxy]
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  unfold matAngAvg
  have h0 : (mk2 x y) 0 = x := rfl
  have h1 : (mk2 x y) 1 = y := rfl
  rw [h0, h1]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]
  ring

lemma matAngOsc_L2_theta_le {m : ℕ} {U : R3 → MatR m}
    (hU : ∀ i j : Fin m, ContDiff ℝ 1 (fun p => U p i j)) (x y : ℝ) (i j : Fin m) :
    ∫ θ in (-Real.pi)..Real.pi, (matAngOsc U (mk3 x y θ) i j) ^ 2 ≤
      (2 * Real.pi) ^ 2 * ∫ θ in (-Real.pi)..Real.pi, (matVfV U (mk3 x y θ) i j) ^ 2 := by
  have hxy : ∀ θ : ℝ, xy2 (mk3 x y θ) = mk2 x y := fun θ => by ext k; fin_cases k <;> rfl
  let h : ℝ → ℝ := fun θ => matAngOsc U (mk3 x y θ) i j
  have hh_eq : h = fun θ => U (mk3 x y θ) i j - matAngAvg U (mk2 x y) i j :=
    funext fun θ => by simp [h, matAngOsc, hxy]
  have hh_cd : ContDiff ℝ 1 h := by
    rw [hh_eq]
    exact ((hU i j).comp ((contDiff_mk3_theta x y).of_le (by simp))).sub contDiff_const
  have hmean : ∫ θ in (-Real.pi)..Real.pi, h θ = 0 :=
    integral_matAngOsc_eq_zero (fun a b => (hU a b).continuous) x y i j
  have hder : ∀ θ : ℝ, deriv h θ = matVfV U (mk3 x y θ) i j := fun θ => by
    rw [hh_eq]
    have h1 : DifferentiableAt ℝ (fun t : ℝ => U (mk3 x y t) i j) θ :=
      ((hU i j).comp ((contDiff_mk3_theta x y).of_le (by simp))).differentiable (by simp) θ
    have h2 : HasDerivAt (fun t : ℝ => U (mk3 x y t) i j - matAngAvg U (mk2 x y) i j)
        (deriv (fun t : ℝ => U (mk3 x y t) i j) θ) θ :=
      (h1.hasDerivAt.fun_sub (hasDerivAt_const θ (matAngAvg U (mk2 x y) i j))).congr_deriv
        (by ring)
    rw [h2.deriv]
    exact (vfV_eq_deriv_mk3 (hU i j) x y θ).symm
  have hbound := periodic_meanZero_L2_le_deriv_L2 hh_cd hmean
  simpa [h, hder] using hbound

/-- Curved 2D matrix connection + Higgs attenuation along unit vector `e^{-μ}(cos θ, sin θ)`:
`𝒜(x, y, θ) = e^{-μ(x, y)} (cos θ · A₀(x, y) + sin θ · A₁(x, y)) + Φ(x, y)`. -/
noncomputable def matConnEval2D {m : ℕ} (μ : R2 → ℝ)
    (A₀ A₁ Φ : R2 → MatR m) (p : R3) : MatR m :=
  Real.exp (-μ (xy2 p)) • (Real.cos (p 2) • A₀ (xy2 p) + Real.sin (p 2) • A₁ (xy2 p)) +
    Φ (xy2 p)

/-- Exact `θ`-derivative of `matConnEval2D`:
`∂_θ 𝒜(x, y, θ) = e^{-μ(x, y)} (-sin θ · A₀(x, y) + cos θ · A₁(x, y))`. -/
noncomputable def matConnEval2D_dθ {m : ℕ} (μ : R2 → ℝ)
    (A₀ A₁ : R2 → MatR m) (p : R3) : MatR m :=
  Real.exp (-μ (xy2 p)) • (-Real.sin (p 2) • A₀ (xy2 p) + Real.cos (p 2) • A₁ (xy2 p))

/-- Explicit closed-form effective coupling constant squared for smooth 2D non-Abelian Pestov:
`M_eff² = 8 ((2π)² + 2) M_μ² M_A² + 16 M_Φ²`. -/
noncomputable def naSmoothMeffSq (M_μ M_A M_Φ : ℝ) : ℝ :=
  8 * ((2 * Real.pi) ^ 2 + 2) * M_μ ^ 2 * M_A ^ 2 + 16 * M_Φ ^ 2

lemma frobSq_smul {m : ℕ} (c : ℝ) (M : MatR m) : frobSq (c • M) = c ^ 2 * frobSq M := by
  unfold frobSq
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma frobSq_add_le {m : ℕ} (A B : MatR m) :
    frobSq (A + B) ≤ 2 * frobSq A + 2 * frobSq B := by
  unfold frobSq
  have h : ∀ i j : Fin m, ((A + B) i j) ^ 2 ≤ 2 * (A i j) ^ 2 + 2 * (B i j) ^ 2 := fun i j => by
    simp only [Matrix.add_apply]; nlinarith [sq_nonneg (A i j - B i j)]
  calc ∑ i : Fin m, ∑ j : Fin m, ((A + B) i j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin m, (2 * (A i j) ^ 2 + 2 * (B i j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = 2 * (∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2) +
          2 * (∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

lemma frobSq_neg {m : ℕ} (M : MatR m) : frobSq (-M) = frobSq M := by
  unfold frobSq; simp

lemma frobSq_cos_sin_le {m : ℕ} (θ : ℝ) (A B : MatR m) :
    frobSq (Real.cos θ • A + Real.sin θ • B) ≤ frobSq A + frobSq B := by
  unfold frobSq
  have h : ∀ i j : Fin m,
      ((Real.cos θ • A + Real.sin θ • B) i j) ^ 2 ≤ (A i j) ^ 2 + (B i j) ^ 2 := fun i j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.sin θ * A i j - Real.cos θ * B i j)]
  calc ∑ i : Fin m, ∑ j : Fin m, ((Real.cos θ • A + Real.sin θ • B) i j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin m, ((A i j) ^ 2 + (B i j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2) + (∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2) := by
        simp only [Finset.sum_add_distrib]

lemma frobSq_neg_sin_cos_le {m : ℕ} (θ : ℝ) (A B : MatR m) :
    frobSq (-Real.sin θ • A + Real.cos θ • B) ≤ frobSq A + frobSq B := by
  unfold frobSq
  have h : ∀ i j : Fin m,
      ((-Real.sin θ • A + Real.cos θ • B) i j) ^ 2 ≤ (A i j) ^ 2 + (B i j) ^ 2 := fun i j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.cos θ * A i j + Real.sin θ * B i j)]
  calc ∑ i : Fin m, ∑ j : Fin m, ((-Real.sin θ • A + Real.cos θ • B) i j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin m, ((A i j) ^ 2 + (B i j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2) + (∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2) := by
        simp only [Finset.sum_add_distrib]

lemma frobSq_four_sum_le {m : ℕ} (T₁ T₂ T₃ T₄ : MatR m) :
    frobSq (T₁ + T₂ + T₃ + T₄) ≤
      4 * frobSq T₁ + 4 * frobSq T₂ + 4 * frobSq T₃ + 4 * frobSq T₄ := by
  have h12 := frobSq_add_le (T₁ + T₂) (T₃ + T₄)
  have h1 := frobSq_add_le T₁ T₂
  have h2 := frobSq_add_le T₃ T₄
  have heq : T₁ + T₂ + T₃ + T₄ = (T₁ + T₂) + (T₃ + T₄) := by abel
  rw [heq]; linarith

/-- **Curved 2D Non-Abelian Matrix Pestov Energy Inequality (Smooth, Non-Analytic, Non-Unitary):**
On any non-positively curved conformal surface `(Q_L, e^{2μ} I₂)` (`K ≤ 0`), for ANY entrywise
`C³` Pestov-admissible matrix field `U : R3 → MatR m` solving the curved non-Abelian transport
equation `X_μ U = -𝒜₁ (1 + U) + (1 + U) 𝒜₂`, all mode-0 and mode-±1 gauge terms cancel
identically, yielding:
`‖X_μ (V U)‖_F² ≤ naSmoothMeffSq M_μ M_A M_Φ * ‖V U‖_F²`. -/
theorem naSmooth_curved_2D_energy_ineq {m : ℕ} {L M_μ M_A M_Φ : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (_hMA : 0 ≤ M_A) (_hMΦ : 0 ≤ M_Φ)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      gaussCurv2D μ (mk2 x y) ≤ 0)
    (hμ_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      Real.exp (-μ (mk2 x y)) ≤ M_μ)
    {A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m}
    (hA₁₀ : ∀ i j, Continuous (fun q => A₁₀ q i j))
    (hA₁₁ : ∀ i j, Continuous (fun q => A₁₁ q i j))
    (hΦ₁ : ∀ i j, Continuous (fun q => Φ₁ q i j))
    (hA₂₀ : ∀ i j, Continuous (fun q => A₂₀ q i j))
    (hA₂₁ : ∀ i j, Continuous (fun q => A₂₁ q i j))
    (hΦ₂ : ∀ i j, Continuous (fun q => Φ₂ q i j))
    (hA₁_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₁₀ (mk2 x y)) + frobSq (A₁₁ (mk2 x y)) ≤ M_A ^ 2)
    (hA₂_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₂₀ (mk2 x y)) + frobSq (A₂₁ (mk2 x y)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (Φ₁ (mk2 x y)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (Φ₂ (mk2 x y)) ≤ M_Φ ^ 2)
    {U : R3 → MatR m} (hU : ∀ i j : Fin m, ContDiff ℝ 3 (fun p => U p i j))
    (hadm : IsMatPestovAdmissible L U)
    (hPDE : ∀ p : R3, matVfX μ U p =
      -(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * (1 + U p) +
        (1 + U p) * (matConnEval2D μ A₂₀ A₂₁ Φ₂ p)) :
    matSmNormSq L μ (matVfX μ (matVfV U)) ≤
      naSmoothMeffSq M_μ M_A M_Φ * matSmNormSq L μ (matVfV U) := by
  have hpestov := matPestov_identity_2D L hμ hU hadm
  -- Step 1: Curvature term `matSmWeightedSq L μ (K ∘ xy2) (matVfV U) ≤ 0` since `K ≤ 0`:
  have hcurv_nonpos : matSmWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (matVfV U) ≤ 0 := by
    unfold matSmWeightedSq
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    unfold smWeightedSq smInner
    have hVcont : Continuous (fun p => vfV (fun z => U z i j) p) :=
      (contDiff_dR_local (n := 2) (hU i j) 2).continuous
    have hKcont : Continuous (fun q : R2 => gaussCurv2D μ q) := by
      unfold gaussCurv2D
      have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
      have h00 : Continuous (d2 0 (d2 0 μ)) :=
        (contDiff_d2_local (n := 1) (contDiff_d2_local (n := 2) hμ 0) 0).continuous
      have h11 : Continuous (d2 1 (d2 1 μ)) :=
        (contDiff_d2_local (n := 1) (contDiff_d2_local (n := 2) hμ 1) 1).continuous
      have hμc := hμ2.continuous
      fun_prop
    refine intervalIntegral_nonpos (by linarith) fun x hx => ?_
    refine intervalIntegral_nonpos (by linarith) fun y hy => ?_
    refine intervalIntegral_nonpos (by linarith [Real.pi_pos]) fun θ _ => ?_
    have hxy : xy2 (mk3 x y θ) = mk2 x y := by ext k; fin_cases k <;> rfl
    dsimp only
    rw [hxy]
    have hKxy := hK x y hx hy
    have hsq : 0 ≤ matVfV U (mk3 x y θ) i j * matVfV U (mk3 x y θ) i j :=
      mul_self_nonneg _
    have hexp : 0 ≤ Real.exp (2 * μ (mk2 x y)) := (Real.exp_pos _).le
    rw [mul_assoc (gaussCurv2D μ (mk2 x y))]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hKxy hsq) hexp
  -- Step 2: Define the explicit remainder `E` and its exact `θ`-derivative `E_dθ`:
  let E : R3 → MatR m := fun p =>
    -(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * matAngOsc U p +
      matAngOsc U p * matConnEval2D μ A₂₀ A₂₁ Φ₂ p
  let E_dθ : R3 → MatR m := fun p =>
    -(matConnEval2D_dθ μ A₁₀ A₁₁ p) * matAngOsc U p +
      (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * matVfV U p) +
      (matVfV U p * matConnEval2D μ A₂₀ A₂₁ Φ₂ p) +
      (matAngOsc U p * matConnEval2D_dθ μ A₂₀ A₂₁ p)
  -- Step 3: At every `(x, y) ∈ Q_L`, apply `periodic_deg1_cancellation` & bound by `M_eff²`:
  have hθ_bound : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      ∑ i : Fin m, ∑ j : Fin m,
        ((∫ θ in (-Real.pi)..Real.pi,
            (matVfV (matVfX μ U) (mk3 x y θ) i j) ^ 2) -
          (∫ θ in (-Real.pi)..Real.pi,
            (matVfX μ U (mk3 x y θ) i j) ^ 2)) ≤
      naSmoothMeffSq M_μ M_A M_Φ *
        ∑ i : Fin m, ∑ j : Fin m,
          ∫ θ in (-Real.pi)..Real.pi, (matVfV U (mk3 x y θ) i j) ^ 2 := by
    intro x y hx hy
    set q : R2 := mk2 x y
    have hxy : ∀ θ : ℝ, xy2 (mk3 x y θ) = q := fun θ => by ext k; fin_cases k <;> rfl
    have hU1 : ∀ i j : Fin m, ContDiff ℝ 1 (fun p => U p i j) :=
      fun i j => (hU i j).of_le (by simp)
    have hU2 : ∀ i j : Fin m, ContDiff ℝ 2 (fun p => U p i j) :=
      fun i j => (hU i j).of_le (by norm_num)
    have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
    -- Entrywise cancellation at fixed `(x, y)`:
    have hcancel_ij : ∀ i j : Fin m,
        (∫ θ in (-Real.pi)..Real.pi, (matVfV (matVfX μ U) (mk3 x y θ) i j) ^ 2) -
          (∫ θ in (-Real.pi)..Real.pi, (matVfX μ U (mk3 x y θ) i j) ^ 2) ≤
        ∫ θ in (-Real.pi)..Real.pi, (E_dθ (mk3 x y θ) i j) ^ 2 := by
      intro i j
      set U₀ := 1 + matAngAvg U q
      set a := (-Φ₁ q * U₀ + U₀ * Φ₂ q) i j
      set b := (Real.exp (-μ q) • (-A₁₀ q * U₀ + U₀ * A₂₀ q)) i j
      set c := (Real.exp (-μ q) • (-A₁₁ q * U₀ + U₀ * A₂₁ q)) i j
      let e : ℝ → ℝ := fun θ => E (mk3 x y θ) i j
      -- Show `e` is `C¹` with derivative `E_dθ (mk3 x y θ) i j`:
      have hosc_hd : ∀ r s : Fin m, ∀ θ : ℝ,
          HasDerivAt (fun t : ℝ => matAngOsc U (mk3 x y t) r s)
            (matVfV U (mk3 x y θ) r s) θ := fun r s θ => by
        have heq : (fun t : ℝ => matAngOsc U (mk3 x y t) r s) =
            fun t => U (mk3 x y t) r s - matAngAvg U q r s :=
          funext fun t => by simp [matAngOsc, hxy]
        rw [heq]
        have h1 : HasDerivAt (fun t : ℝ => U (mk3 x y t) r s) (matVfV U (mk3 x y θ) r s) θ :=
          ((hU1 r s).differentiable (by simp) (mk3 x y θ)).hasFDerivAt.comp_hasDerivAt θ
            (hasDerivAt_mk3_theta x y θ)
        exact (h1.fun_sub (hasDerivAt_const θ (matAngAvg U q r s))).congr_deriv (by ring)
      have h2mk : ∀ t : ℝ, mk3 x y t 2 = t := fun _ => rfl
      have hA1_hd : ∀ r s : Fin m, ∀ θ : ℝ,
          HasDerivAt (fun t : ℝ => matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y t) r s)
            (matConnEval2D_dθ μ A₁₀ A₁₁ (mk3 x y θ) r s) θ := fun r s θ => by
        have heq : (fun t : ℝ => matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y t) r s) =
            fun t => Real.exp (-μ q) * (Real.cos t * A₁₀ q r s + Real.sin t * A₁₁ q r s) +
              Φ₁ q r s :=
          funext fun t => by
            simp only [matConnEval2D, hxy, h2mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [heq]
        have hc := (Real.hasDerivAt_cos θ).mul_const (A₁₀ q r s)
        have hs := (Real.hasDerivAt_sin θ).mul_const (A₁₁ q r s)
        have hsum :=
          ((hc.fun_add hs).const_mul (Real.exp (-μ q))).fun_add (hasDerivAt_const θ (Φ₁ q r s))
        refine hsum.congr_deriv ?_
        simp only [matConnEval2D_dθ, hxy, h2mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hA2_hd : ∀ r s : Fin m, ∀ θ : ℝ,
          HasDerivAt (fun t : ℝ => matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y t) r s)
            (matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ) r s) θ := fun r s θ => by
        have heq : (fun t : ℝ => matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y t) r s) =
            fun t => Real.exp (-μ q) * (Real.cos t * A₂₀ q r s + Real.sin t * A₂₁ q r s) +
              Φ₂ q r s :=
          funext fun t => by
            simp only [matConnEval2D, hxy, h2mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [heq]
        have hc := (Real.hasDerivAt_cos θ).mul_const (A₂₀ q r s)
        have hs := (Real.hasDerivAt_sin θ).mul_const (A₂₁ q r s)
        have hsum :=
          ((hc.fun_add hs).const_mul (Real.exp (-μ q))).fun_add (hasDerivAt_const θ (Φ₂ q r s))
        refine hsum.congr_deriv ?_
        simp only [matConnEval2D_dθ, hxy, h2mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have he_hd : ∀ θ : ℝ, HasDerivAt e (E_dθ (mk3 x y θ) i j) θ := fun θ => by
        have he_expand : e = fun t =>
            (∑ k : Fin m, -(matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y t) i k) *
              matAngOsc U (mk3 x y t) k j) +
            (∑ k : Fin m, matAngOsc U (mk3 x y t) i k *
              matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y t) k j) :=
          funext fun t => by simp [e, E, Matrix.mul_apply, neg_mul]
        rw [he_expand]
        have hd1 : HasDerivAt
            (fun t => ∑ k : Fin m, -(matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y t) i k) *
              matAngOsc U (mk3 x y t) k j)
            (∑ k : Fin m, (-(matConnEval2D_dθ μ A₁₀ A₁₁ (mk3 x y θ) i k) *
                matAngOsc U (mk3 x y θ) k j +
              -(matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y θ) i k) *
                matVfV U (mk3 x y θ) k j)) θ :=
          HasDerivAt.fun_sum fun k _ => (hA1_hd i k θ).neg.fun_mul (hosc_hd k j θ)
        have hd2 : HasDerivAt
            (fun t => ∑ k : Fin m, matAngOsc U (mk3 x y t) i k *
              matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y t) k j)
            (∑ k : Fin m, (matVfV U (mk3 x y θ) i k *
                matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ) k j +
              matAngOsc U (mk3 x y θ) i k *
                matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ) k j)) θ :=
          HasDerivAt.fun_sum fun k _ => (hosc_hd i k θ).fun_mul (hA2_hd k j θ)
        refine (hd1.fun_add hd2).congr_deriv ?_
        simp only [E_dθ, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, neg_mul,
          Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
      have he_cont_deriv : Continuous (fun θ : ℝ => E_dθ (mk3 x y θ) i j) := by
        have hmk : Continuous (fun θ : ℝ => mk3 x y θ) := (contDiff_mk3_theta x y).continuous
        have hUc : ∀ r s, Continuous (fun p => U p r s) := fun r s => (hU1 r s).continuous
        have hVc : ∀ r s, Continuous (fun p => matVfV U p r s) := fun r s =>
          (contDiff_dR_local (n := 2) (hU r s) 2).continuous
        have hOsc : ∀ r s, Continuous (fun p => matAngOsc U p r s) :=
          continuous_matAngOsc_entry hUc
        have hA1c : ∀ r s, Continuous (fun θ : ℝ => matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y θ) r s) :=
          fun r s => by
            simp only [matConnEval2D, hxy, h2mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            fun_prop
        have hA2c : ∀ r s, Continuous (fun θ : ℝ => matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ) r s) :=
          fun r s => by
            simp only [matConnEval2D, hxy, h2mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            fun_prop
        have hD1c : ∀ r s, Continuous (fun θ : ℝ => matConnEval2D_dθ μ A₁₀ A₁₁ (mk3 x y θ) r s) :=
          fun r s => by
            simp only [matConnEval2D_dθ, hxy, h2mk, Matrix.add_apply, Matrix.smul_apply,
              smul_eq_mul]
            fun_prop
        have hD2c : ∀ r s, Continuous (fun θ : ℝ => matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ) r s) :=
          fun r s => by
            simp only [matConnEval2D_dθ, hxy, h2mk, Matrix.add_apply, Matrix.smul_apply,
              smul_eq_mul]
            fun_prop
        simp only [E_dθ, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, neg_mul]
        refine ((((cont_finset_sum _ fun k _ => (hD1c i k).mul ((hOsc k j).comp hmk)).neg).add
          ((cont_finset_sum _ fun k _ => (hA1c i k).mul ((hVc k j).comp hmk)).neg)).add
          (cont_finset_sum _ fun k _ => ((hVc i k).comp hmk).mul (hA2c k j))).add
          (cont_finset_sum _ fun k _ => ((hOsc i k).comp hmk).mul (hD2c k j))
      have he_cd : ContDiff ℝ 1 e :=
        contDiff_one_iff_deriv.mpr ⟨fun θ => (he_hd θ).differentiableAt,
          by convert he_cont_deriv using 1; exact funext fun θ => (he_hd θ).deriv⟩
      have he_per : e Real.pi = e (-Real.pi) := by
        have hUper : ∀ r s : Fin m, U (mk3 x y Real.pi) r s = U (mk3 x y (-Real.pi)) r s :=
          fun r s => by
            have h := (hadm r s).1 x y (-Real.pi)
            have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
            rwa [hpi] at h
        have hOsc_per : matAngOsc U (mk3 x y Real.pi) = matAngOsc U (mk3 x y (-Real.pi)) := by
          ext r s; simp only [matAngOsc, Matrix.sub_apply, hxy, hUper r s]
        have hA1_per : matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y Real.pi) =
            matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y (-Real.pi)) := by
          ext r s
          simp [matConnEval2D, hxy, h2mk, Real.cos_neg, Real.sin_pi, Real.sin_neg]
        have hA2_per : matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y Real.pi) =
            matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y (-Real.pi)) := by
          ext r s
          simp [matConnEval2D, hxy, h2mk, Real.cos_neg, Real.sin_pi, Real.sin_neg]
        simp only [e, E, hOsc_per, hA1_per, hA2_per]
      -- Identify `matVfX μ U (mk3 x y θ) i j = a + b cos θ + c sin θ + e θ`:
      have hg_eq : (fun θ : ℝ => matVfX μ U (mk3 x y θ) i j) =
          fun θ => a + b * Real.cos θ + c * Real.sin θ + e θ := by
        funext θ
        have hpde := congrFun (congrFun (hPDE (mk3 x y θ)) i) j
        rw [hpde]
        have hsplitU : (1 : MatR m) + U (mk3 x y θ) = U₀ + matAngOsc U (mk3 x y θ) := by
          ext r s; simp [U₀, matAngOsc, hxy]
        rw [hsplitU]
        simp only [a, b, c, e, E, matConnEval2D, hxy, h2mk, Matrix.add_apply, Matrix.neg_apply,
          Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, add_mul, neg_mul, Finset.mul_sum,
          Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hdg_eq : ∀ θ : ℝ,
          matVfV (matVfX μ U) (mk3 x y θ) i j =
            deriv (fun t : ℝ => a + b * Real.cos t + c * Real.sin t + e t) θ := fun θ => by
        rw [← hg_eq]
        exact vfV_eq_deriv_mk3 (contDiff_vfX_one hμ2 (hU2 i j)) x y θ
      have hde_eq : ∀ θ : ℝ, deriv e θ = E_dθ (mk3 x y θ) i j := fun θ => (he_hd θ).deriv
      have hcan := periodic_deg1_cancellation a b c he_cd he_per
      have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, (a + e θ) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => sq_nonneg _
      have hL1 : (∫ θ in (-Real.pi)..Real.pi, (matVfV (matVfX μ U) (mk3 x y θ) i j) ^ 2) =
          ∫ θ in (-Real.pi)..Real.pi,
            (deriv (fun t : ℝ => a + b * Real.cos t + c * Real.sin t + e t) θ) ^ 2 := by
        congr 1; funext θ; rw [hdg_eq θ]
      have hL2 : (∫ θ in (-Real.pi)..Real.pi, (matVfX μ U (mk3 x y θ) i j) ^ 2) =
          ∫ θ in (-Real.pi)..Real.pi, (a + b * Real.cos θ + c * Real.sin θ + e θ) ^ 2 := by
        congr 1; exact congrArg (fun f : ℝ → ℝ => fun θ => f θ ^ 2) hg_eq
      have hR1 : (∫ θ in (-Real.pi)..Real.pi, deriv e θ ^ 2) =
          ∫ θ in (-Real.pi)..Real.pi, (E_dθ (mk3 x y θ) i j) ^ 2 := by
        congr 1; funext θ; rw [hde_eq θ]
      linarith
    -- Pointwise Frobenius bound on `E_dθ (mk3 x y θ)`:
    have hfrob_pt : ∀ θ : ℝ,
        frobSq (E_dθ (mk3 x y θ)) ≤
          8 * M_μ ^ 2 * M_A ^ 2 * frobSq (matAngOsc U (mk3 x y θ)) +
            16 * (M_μ ^ 2 * M_A ^ 2 + M_Φ ^ 2) * frobSq (matVfV U (mk3 x y θ)) := fun θ => by
      have hexp_le : Real.exp (-μ q) ^ 2 ≤ M_μ ^ 2 := by
        have h1 := hμ_bd x y hx hy
        nlinarith [Real.exp_pos (-μ q)]
      have h2mk : mk3 x y θ 2 = θ := rfl
      have hD1 : frobSq (matConnEval2D_dθ μ A₁₀ A₁₁ (mk3 x y θ)) ≤ M_μ ^ 2 * M_A ^ 2 := by
        simp only [matConnEval2D_dθ, hxy, h2mk, frobSq_smul]
        calc Real.exp (-μ q) ^ 2 * frobSq (-Real.sin θ • A₁₀ q + Real.cos θ • A₁₁ q)
            ≤ Real.exp (-μ q) ^ 2 * (frobSq (A₁₀ q) + frobSq (A₁₁ q)) :=
              mul_le_mul_of_nonneg_left (frobSq_neg_sin_cos_le θ _ _) (sq_nonneg _)
          _ ≤ M_μ ^ 2 * M_A ^ 2 :=
              mul_le_mul hexp_le (hA₁_bd x y hx hy)
                (add_nonneg (frobSq_nonneg _) (frobSq_nonneg _)) (sq_nonneg _)
      have hD2 : frobSq (matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ)) ≤ M_μ ^ 2 * M_A ^ 2 := by
        simp only [matConnEval2D_dθ, hxy, h2mk, frobSq_smul]
        calc Real.exp (-μ q) ^ 2 * frobSq (-Real.sin θ • A₂₀ q + Real.cos θ • A₂₁ q)
            ≤ Real.exp (-μ q) ^ 2 * (frobSq (A₂₀ q) + frobSq (A₂₁ q)) :=
              mul_le_mul_of_nonneg_left (frobSq_neg_sin_cos_le θ _ _) (sq_nonneg _)
          _ ≤ M_μ ^ 2 * M_A ^ 2 :=
              mul_le_mul hexp_le (hA₂_bd x y hx hy)
                (add_nonneg (frobSq_nonneg _) (frobSq_nonneg _)) (sq_nonneg _)
      have hA1 : frobSq (matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y θ)) ≤
          2 * M_μ ^ 2 * M_A ^ 2 + 2 * M_Φ ^ 2 := by
        simp only [matConnEval2D, hxy, h2mk]
        have hadd := frobSq_add_le
          (Real.exp (-μ q) • (Real.cos θ • A₁₀ q + Real.sin θ • A₁₁ q)) (Φ₁ q)
        rw [frobSq_smul] at hadd
        have hcs : Real.exp (-μ q) ^ 2 * frobSq (Real.cos θ • A₁₀ q + Real.sin θ • A₁₁ q) ≤
            M_μ ^ 2 * M_A ^ 2 :=
          calc Real.exp (-μ q) ^ 2 * frobSq (Real.cos θ • A₁₀ q + Real.sin θ • A₁₁ q)
              ≤ Real.exp (-μ q) ^ 2 * (frobSq (A₁₀ q) + frobSq (A₁₁ q)) :=
                mul_le_mul_of_nonneg_left (frobSq_cos_sin_le θ _ _) (sq_nonneg _)
            _ ≤ M_μ ^ 2 * M_A ^ 2 :=
                mul_le_mul hexp_le (hA₁_bd x y hx hy)
                  (add_nonneg (frobSq_nonneg _) (frobSq_nonneg _)) (sq_nonneg _)
        linarith [hΦ₁_bd x y hx hy]
      have hA2 : frobSq (matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ)) ≤
          2 * M_μ ^ 2 * M_A ^ 2 + 2 * M_Φ ^ 2 := by
        simp only [matConnEval2D, hxy, h2mk]
        have hadd := frobSq_add_le
          (Real.exp (-μ q) • (Real.cos θ • A₂₀ q + Real.sin θ • A₂₁ q)) (Φ₂ q)
        rw [frobSq_smul] at hadd
        have hcs : Real.exp (-μ q) ^ 2 * frobSq (Real.cos θ • A₂₀ q + Real.sin θ • A₂₁ q) ≤
            M_μ ^ 2 * M_A ^ 2 :=
          calc Real.exp (-μ q) ^ 2 * frobSq (Real.cos θ • A₂₀ q + Real.sin θ • A₂₁ q)
              ≤ Real.exp (-μ q) ^ 2 * (frobSq (A₂₀ q) + frobSq (A₂₁ q)) :=
                mul_le_mul_of_nonneg_left (frobSq_cos_sin_le θ _ _) (sq_nonneg _)
            _ ≤ M_μ ^ 2 * M_A ^ 2 :=
                mul_le_mul hexp_le (hA₂_bd x y hx hy)
                  (add_nonneg (frobSq_nonneg _) (frobSq_nonneg _)) (sq_nonneg _)
        linarith [hΦ₂_bd x y hx hy]
      have h4 := frobSq_four_sum_le
        (-(matConnEval2D_dθ μ A₁₀ A₁₁ (mk3 x y θ)) * matAngOsc U (mk3 x y θ))
        (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y θ)) * matVfV U (mk3 x y θ))
        (matVfV U (mk3 x y θ) * matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ))
        (matAngOsc U (mk3 x y θ) * matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ))
      have hm1 := frobSq_mul_le (-(matConnEval2D_dθ μ A₁₀ A₁₁ (mk3 x y θ)))
        (matAngOsc U (mk3 x y θ))
      have hm2 := frobSq_mul_le (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y θ)))
        (matVfV U (mk3 x y θ))
      have hm3 := frobSq_mul_le (matVfV U (mk3 x y θ))
        (matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ))
      have hm4 := frobSq_mul_le (matAngOsc U (mk3 x y θ))
        (matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ))
      rw [frobSq_neg] at hm1 hm2
      have hosc_nn := frobSq_nonneg (matAngOsc U (mk3 x y θ))
      have hV_nn := frobSq_nonneg (matVfV U (mk3 x y θ))
      have h1' : frobSq (-(matConnEval2D_dθ μ A₁₀ A₁₁ (mk3 x y θ)) * matAngOsc U (mk3 x y θ)) ≤
          M_μ ^ 2 * M_A ^ 2 * frobSq (matAngOsc U (mk3 x y θ)) :=
        le_trans hm1 (mul_le_mul_of_nonneg_right hD1 hosc_nn)
      have h2' : frobSq (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y θ)) * matVfV U (mk3 x y θ)) ≤
          (2 * M_μ ^ 2 * M_A ^ 2 + 2 * M_Φ ^ 2) * frobSq (matVfV U (mk3 x y θ)) :=
        le_trans hm2 (mul_le_mul_of_nonneg_right hA1 hV_nn)
      have h3' : frobSq (matVfV U (mk3 x y θ) * matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ)) ≤
          (2 * M_μ ^ 2 * M_A ^ 2 + 2 * M_Φ ^ 2) * frobSq (matVfV U (mk3 x y θ)) := by
        calc frobSq (matVfV U (mk3 x y θ) * matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ))
            ≤ frobSq (matVfV U (mk3 x y θ)) * frobSq (matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ)) := hm3
          _ ≤ frobSq (matVfV U (mk3 x y θ)) * (2 * M_μ ^ 2 * M_A ^ 2 + 2 * M_Φ ^ 2) :=
              mul_le_mul_of_nonneg_left hA2 hV_nn
          _ = (2 * M_μ ^ 2 * M_A ^ 2 + 2 * M_Φ ^ 2) * frobSq (matVfV U (mk3 x y θ)) := mul_comm _ _
      have h4' : frobSq (matAngOsc U (mk3 x y θ) * matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ)) ≤
          M_μ ^ 2 * M_A ^ 2 * frobSq (matAngOsc U (mk3 x y θ)) := by
        calc frobSq (matAngOsc U (mk3 x y θ) * matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ))
            ≤ frobSq (matAngOsc U (mk3 x y θ)) *
                frobSq (matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ)) := hm4
          _ ≤ frobSq (matAngOsc U (mk3 x y θ)) * (M_μ ^ 2 * M_A ^ 2) :=
              mul_le_mul_of_nonneg_left hD2 hosc_nn
          _ = M_μ ^ 2 * M_A ^ 2 * frobSq (matAngOsc U (mk3 x y θ)) := mul_comm _ _
      change frobSq ((-(matConnEval2D_dθ μ A₁₀ A₁₁ (mk3 x y θ)) * matAngOsc U (mk3 x y θ)) +
        (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y θ)) * matVfV U (mk3 x y θ)) +
        (matVfV U (mk3 x y θ) * matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ)) +
        (matAngOsc U (mk3 x y θ) * matConnEval2D_dθ μ A₂₀ A₂₁ (mk3 x y θ))) ≤ _
      linarith
    -- Integrate `hfrob_pt` over `θ ∈ [-π, π]` and apply `matAngOsc_L2_theta_le`:
    have hUc : ∀ r s, Continuous (fun p => U p r s) := fun r s => (hU1 r s).continuous
    have hVc : ∀ r s, Continuous (fun p => matVfV U p r s) := fun r s =>
      (contDiff_dR_local (n := 2) (hU r s) 2).continuous
    have hOsc_c : ∀ r s, Continuous (fun p => matAngOsc U p r s) := continuous_matAngOsc_entry hUc
    have hEdθ_c : ∀ r s, Continuous (fun p : R3 => E_dθ p r s) := fun r s => by
      have hμc : Continuous (fun p : R3 => Real.exp (-μ (xy2 p))) :=
        Real.continuous_exp.comp ((hμ.continuous.comp contDiff_xy2.continuous).neg)
      have hp2 : Continuous (fun p : R3 => p 2) :=
        (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
      have hcos_p : Continuous (fun p : R3 => Real.cos (p 2)) := Real.continuous_cos.comp hp2
      have hsin_p : Continuous (fun p : R3 => Real.sin (p 2)) := Real.continuous_sin.comp hp2
      have hA1c : ∀ a b, Continuous (fun p => matConnEval2D μ A₁₀ A₁₁ Φ₁ p a b) := fun a b => by
        simp only [matConnEval2D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact (hμc.mul ((hcos_p.mul ((hA₁₀ a b).comp contDiff_xy2.continuous)).add
          (hsin_p.mul ((hA₁₁ a b).comp contDiff_xy2.continuous)))).add
          ((hΦ₁ a b).comp contDiff_xy2.continuous)
      have hA2c : ∀ a b, Continuous (fun p => matConnEval2D μ A₂₀ A₂₁ Φ₂ p a b) := fun a b => by
        simp only [matConnEval2D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact (hμc.mul ((hcos_p.mul ((hA₂₀ a b).comp contDiff_xy2.continuous)).add
          (hsin_p.mul ((hA₂₁ a b).comp contDiff_xy2.continuous)))).add
          ((hΦ₂ a b).comp contDiff_xy2.continuous)
      have hD1c : ∀ a b, Continuous (fun p => matConnEval2D_dθ μ A₁₀ A₁₁ p a b) := fun a b => by
        simp only [matConnEval2D_dθ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact hμc.mul ((hsin_p.neg.mul ((hA₁₀ a b).comp contDiff_xy2.continuous)).add
          (hcos_p.mul ((hA₁₁ a b).comp contDiff_xy2.continuous)))
      have hD2c : ∀ a b, Continuous (fun p => matConnEval2D_dθ μ A₂₀ A₂₁ p a b) := fun a b => by
        simp only [matConnEval2D_dθ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact hμc.mul ((hsin_p.neg.mul ((hA₂₀ a b).comp contDiff_xy2.continuous)).add
          (hcos_p.mul ((hA₂₁ a b).comp contDiff_xy2.continuous)))
      simp only [E_dθ, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, neg_mul]
      refine ((((cont_finset_sum _ fun k _ => (hD1c r k).mul (hOsc_c k s)).neg).add
        ((cont_finset_sum _ fun k _ => (hA1c r k).mul (hVc k s)).neg)).add
        (cont_finset_sum _ fun k _ => (hVc r k).mul (hA2c k s))).add
        (cont_finset_sum _ fun k _ => (hOsc_c r k).mul (hD2c k s))
    have hmk : Continuous (fun θ : ℝ => mk3 x y θ) := (contDiff_mk3_theta x y).continuous
    have hsum_Edθ : (∑ i : Fin m, ∑ j : Fin m,
          ∫ θ in (-Real.pi)..Real.pi, (E_dθ (mk3 x y θ) i j) ^ 2) =
        ∫ θ in (-Real.pi)..Real.pi, frobSq (E_dθ (mk3 x y θ)) := by
      unfold frobSq
      rw [intervalIntegral_finset_sum (f := fun i θ => ∑ j : Fin m, (E_dθ (mk3 x y θ) i j) ^ 2)
        _ fun i _ => (cont_finset_sum _ fun j _ =>
          ((hEdθ_c i j).comp hmk).pow 2).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral_finset_sum (f := fun j θ => (E_dθ (mk3 x y θ) i j) ^ 2) _ fun j _ =>
        (((hEdθ_c i j).comp hmk).pow 2).intervalIntegrable _ _]
    have hsum_Osc : (∑ i : Fin m, ∑ j : Fin m,
          ∫ θ in (-Real.pi)..Real.pi, (matAngOsc U (mk3 x y θ) i j) ^ 2) =
        ∫ θ in (-Real.pi)..Real.pi, frobSq (matAngOsc U (mk3 x y θ)) := by
      unfold frobSq
      rw [intervalIntegral_finset_sum
        (f := fun i θ => ∑ j : Fin m, (matAngOsc U (mk3 x y θ) i j) ^ 2)
        _ fun i _ => (cont_finset_sum _ fun j _ =>
          ((hOsc_c i j).comp hmk).pow 2).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral_finset_sum (f := fun j θ => (matAngOsc U (mk3 x y θ) i j) ^ 2)
        _ fun j _ => (((hOsc_c i j).comp hmk).pow 2).intervalIntegrable _ _]
    have hsum_V : (∑ i : Fin m, ∑ j : Fin m,
          ∫ θ in (-Real.pi)..Real.pi, (matVfV U (mk3 x y θ) i j) ^ 2) =
        ∫ θ in (-Real.pi)..Real.pi, frobSq (matVfV U (mk3 x y θ)) := by
      unfold frobSq
      rw [intervalIntegral_finset_sum
        (f := fun i θ => ∑ j : Fin m, (matVfV U (mk3 x y θ) i j) ^ 2)
        _ fun i _ => (cont_finset_sum _ fun j _ =>
          ((hVc i j).comp hmk).pow 2).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral_finset_sum (f := fun j θ => (matVfV U (mk3 x y θ) i j) ^ 2)
        _ fun j _ => (((hVc i j).comp hmk).pow 2).intervalIntegrable _ _]
    have hint_Edθ : ∫ θ in (-Real.pi)..Real.pi, frobSq (E_dθ (mk3 x y θ)) ≤
        8 * M_μ ^ 2 * M_A ^ 2 * (∫ θ in (-Real.pi)..Real.pi, frobSq (matAngOsc U (mk3 x y θ))) +
          16 * (M_μ ^ 2 * M_A ^ 2 + M_Φ ^ 2) *
            (∫ θ in (-Real.pi)..Real.pi, frobSq (matVfV U (mk3 x y θ))) := by
      have hf1 : Continuous (fun θ : ℝ => frobSq (E_dθ (mk3 x y θ))) :=
        cont_finset_sum _ fun i _ =>
          cont_finset_sum _ fun j _ => ((hEdθ_c i j).comp hmk).pow 2
      have hf2 : Continuous (fun θ : ℝ => frobSq (matAngOsc U (mk3 x y θ))) :=
        cont_finset_sum _ fun i _ =>
          cont_finset_sum _ fun j _ => ((hOsc_c i j).comp hmk).pow 2
      have hf3 : Continuous (fun θ : ℝ => frobSq (matVfV U (mk3 x y θ))) :=
        cont_finset_sum _ fun i _ =>
          cont_finset_sum _ fun j _ => ((hVc i j).comp hmk).pow 2
      have h2i : IntervalIntegrable (fun θ => 8 * M_μ ^ 2 * M_A ^ 2 *
          frobSq (matAngOsc U (mk3 x y θ))) volume (-Real.pi) Real.pi :=
        (continuous_const.mul hf2).intervalIntegrable (-Real.pi) Real.pi
      have h3i : IntervalIntegrable (fun θ => 16 * (M_μ ^ 2 * M_A ^ 2 + M_Φ ^ 2) *
          frobSq (matVfV U (mk3 x y θ))) volume (-Real.pi) Real.pi :=
        (continuous_const.mul hf3).intervalIntegrable (-Real.pi) Real.pi
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add h2i h3i]
      exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hf1.intervalIntegrable (-Real.pi) Real.pi) (h2i.add h3i) (fun θ _ => hfrob_pt θ)
    have hosc_tot : ∫ θ in (-Real.pi)..Real.pi, frobSq (matAngOsc U (mk3 x y θ)) ≤
        (2 * Real.pi) ^ 2 * ∫ θ in (-Real.pi)..Real.pi, frobSq (matVfV U (mk3 x y θ)) := by
      rw [← hsum_Osc, ← hsum_V, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => matAngOsc_L2_theta_le hU1 x y i j
    have hstep1 : ∑ i : Fin m, ∑ j : Fin m,
          ((∫ θ in (-Real.pi)..Real.pi, (matVfV (matVfX μ U) (mk3 x y θ) i j) ^ 2) -
            (∫ θ in (-Real.pi)..Real.pi, (matVfX μ U (mk3 x y θ) i j) ^ 2)) ≤
        ∫ θ in (-Real.pi)..Real.pi, frobSq (E_dθ (mk3 x y θ)) := by
      rw [← hsum_Edθ]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcancel_ij i j
    have hcoeff_nn : 0 ≤ 8 * M_μ ^ 2 * M_A ^ 2 := by positivity
    calc ∑ i : Fin m, ∑ j : Fin m,
          ((∫ θ in (-Real.pi)..Real.pi, (matVfV (matVfX μ U) (mk3 x y θ) i j) ^ 2) -
            (∫ θ in (-Real.pi)..Real.pi, (matVfX μ U (mk3 x y θ) i j) ^ 2))
        ≤ 8 * M_μ ^ 2 * M_A ^ 2 *
            (∫ θ in (-Real.pi)..Real.pi, frobSq (matAngOsc U (mk3 x y θ))) +
          16 * (M_μ ^ 2 * M_A ^ 2 + M_Φ ^ 2) *
            (∫ θ in (-Real.pi)..Real.pi, frobSq (matVfV U (mk3 x y θ))) :=
          le_trans hstep1 hint_Edθ
      _ ≤ 8 * M_μ ^ 2 * M_A ^ 2 *
            ((2 * Real.pi) ^ 2 * ∫ θ in (-Real.pi)..Real.pi, frobSq (matVfV U (mk3 x y θ))) +
          16 * (M_μ ^ 2 * M_A ^ 2 + M_Φ ^ 2) *
            (∫ θ in (-Real.pi)..Real.pi, frobSq (matVfV U (mk3 x y θ))) := by
          gcongr
      _ = naSmoothMeffSq M_μ M_A M_Φ *
            ∫ θ in (-Real.pi)..Real.pi, frobSq (matVfV U (mk3 x y θ)) := by
          unfold naSmoothMeffSq; ring
      _ = naSmoothMeffSq M_μ M_A M_Φ *
            ∑ i : Fin m, ∑ j : Fin m,
              ∫ θ in (-Real.pi)..Real.pi, (matVfV U (mk3 x y θ) i j) ^ 2 := by
          rw [hsum_V]
  -- Step 4: Integrate `hθ_bound` over `(x, y) ∈ [-L/2, L/2]²` with weight `exp (2 μ(x, y))`:
  have hdiff_le : matSmNormSq L μ (matVfV (matVfX μ U)) - matSmNormSq L μ (matVfX μ U) ≤
      naSmoothMeffSq M_μ M_A M_Φ * matSmNormSq L μ (matVfV U) := by
    have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
    have hVX_c : ∀ i j, Continuous (fun p => matVfV (matVfX μ U) p i j) := fun i j =>
      (contDiff_dR_local (n := 0)
        (contDiff_vfX_one hμ2 ((hU i j).of_le (by norm_num))) 2).continuous
    have hX_c : ∀ i j, Continuous (fun p => matVfX μ U p i j) := fun i j =>
      (contDiff_vfX_one hμ2 ((hU i j).of_le (by norm_num))).continuous
    have hV_c : ∀ i j, Continuous (fun p => matVfV U p i j) := fun i j =>
      (contDiff_dR_local (n := 2) (hU i j) 2).continuous
    -- Helper to pull `exp (2 μ)` outside the `θ`-integral and commute finite sums with `∫∫`:
    have hrewrite_norm : ∀ (F : R3 → MatR m), (∀ i j, Continuous (fun p => F p i j)) →
        matSmNormSq L μ F =
          ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
            Real.exp (2 * μ (mk2 x y)) *
              (∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi, (F (mk3 x y θ) i j) ^ 2) := by
      intro F hFc
      have hθc : ∀ i j, Continuous (fun q : ℝ × ℝ =>
          Real.exp (2 * μ (mk2 q.1 q.2)) *
            ∫ θ in (-Real.pi)..Real.pi, (F (mk3 q.1 q.2 θ) i j) ^ 2) := fun i j => by
        have h1 : Continuous (fun q : ℝ × ℝ => Real.exp (2 * μ (mk2 q.1 q.2))) :=
          Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp continuous_mk2_prod'))
        have h2 : Continuous (fun q : ℝ × ℝ =>
            ∫ θ in (-Real.pi)..Real.pi, (F (mk3 q.1 q.2 θ) i j) ^ 2) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (((hFc i j).comp continuous_mk3_prod').pow 2) (-Real.pi) Real.pi
        exact h1.mul h2
      have hentry : ∀ i j : Fin m, smNormSq L μ (fun p => F p i j) =
          ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
            Real.exp (2 * μ (mk2 x y)) *
              ∫ θ in (-Real.pi)..Real.pi, (F (mk3 x y θ) i j) ^ 2 := fun i j => by
        unfold smNormSq smInner
        refine intervalIntegral.integral_congr fun x _ => ?_
        refine intervalIntegral.integral_congr fun y _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        ring
      unfold matSmNormSq
      simp only [hentry]
      have hswap : ∀ (G : Fin m → Fin m → ℝ → ℝ → ℝ),
          (∀ i j, Continuous (fun q : ℝ × ℝ => G i j q.1 q.2)) →
          (∑ i : Fin m, ∑ j : Fin m, ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
              G i j x y) =
          ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
              ∑ i : Fin m, ∑ j : Fin m, G i j x y := by
        intro G hGc
        have hint_x : ∀ i j, Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), G i j x y) :=
          fun i j => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (hGc i j) (-L / 2) (L / 2)
        have hinner : ∀ i, (∑ j : Fin m, ∫ x in (-L / 2)..(L / 2),
              ∫ y in (-L / 2)..(L / 2), G i j x y) =
            ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∑ j : Fin m, G i j x y := by
          intro i
          rw [← intervalIntegral_finset_sum (f := fun j x => ∫ y in (-L / 2)..(L / 2), G i j x y)
            _ fun j _ => (hint_x i j).intervalIntegrable _ _]
          refine intervalIntegral.integral_congr fun x _ => ?_
          rw [← intervalIntegral_finset_sum (f := fun j y => G i j x y) _ fun j _ =>
            ((hGc i j).comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable
              _ _]
        simp only [hinner]
        rw [← intervalIntegral_finset_sum
          (f := fun i x => ∫ y in (-L / 2)..(L / 2), ∑ j : Fin m, G i j x y) _ fun i _ =>
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (cont_finset_sum _ fun j _ => hGc i j) (-L / 2) (L / 2)).intervalIntegrable _ _]
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [← intervalIntegral_finset_sum (f := fun i y => ∑ j : Fin m, G i j x y) _ fun i _ =>
          ((cont_finset_sum _ fun j _ => hGc i j).comp
            ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _]
      rw [hswap _ hθc]
      refine intervalIntegral.integral_congr fun x _ =>
        intervalIntegral.integral_congr fun y _ => ?_
      simp only [Finset.mul_sum]
    rw [hrewrite_norm _ hVX_c, hrewrite_norm _ hX_c, hrewrite_norm _ hV_c]
    have hcont_blk : ∀ (F : R3 → MatR m), (∀ i j, Continuous (fun p => F p i j)) →
        Continuous (Function.uncurry fun x y : ℝ => Real.exp (2 * μ (mk2 x y)) *
          (∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi, (F (mk3 x y θ) i j) ^ 2)) :=
      fun F hFc => by
        have h1 : Continuous (fun q : ℝ × ℝ => Real.exp (2 * μ (mk2 q.1 q.2))) :=
          Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp continuous_mk2_prod'))
        have h2 : Continuous (fun q : ℝ × ℝ => ∑ i : Fin m, ∑ j : Fin m,
            ∫ θ in (-Real.pi)..Real.pi, (F (mk3 q.1 q.2 θ) i j) ^ 2) :=
          cont_finset_sum _ fun i _ => cont_finset_sum _ fun j _ =>
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (((hFc i j).comp continuous_mk3_prod').pow 2) (-Real.pi) Real.pi
        exact h1.mul h2
    have h1c := hcont_blk _ hVX_c
    have h2c := hcont_blk _ hX_c
    have h3c := hcont_blk _ hV_c
    have h1x := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      h1c (-L / 2) (L / 2)
    have h2x := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      h2c (-L / 2) (L / 2)
    have h3x := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      h3c (-L / 2) (L / 2)
    rw [← intervalIntegral.integral_sub (h1x.intervalIntegrable _ _) (h2x.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((h1x.sub h2x).intervalIntegrable _ _) ((continuous_const.mul h3x).intervalIntegrable _ _)
      fun x hx => ?_
    have h1y : Continuous (fun y : ℝ => Real.exp (2 * μ (mk2 x y)) *
        ∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi,
          (matVfV (matVfX μ U) (mk3 x y θ) i j) ^ 2) :=
      h1c.comp ((continuous_const (y := x)).prodMk continuous_id)
    have h2y : Continuous (fun y : ℝ => Real.exp (2 * μ (mk2 x y)) *
        ∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi,
          (matVfX μ U (mk3 x y θ) i j) ^ 2) :=
      h2c.comp ((continuous_const (y := x)).prodMk continuous_id)
    have h3y : Continuous (fun y : ℝ => Real.exp (2 * μ (mk2 x y)) *
        ∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi,
          (matVfV U (mk3 x y θ) i j) ^ 2) :=
      h3c.comp ((continuous_const (y := x)).prodMk continuous_id)
    rw [← intervalIntegral.integral_sub (h1y.intervalIntegrable _ _) (h2y.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((h1y.sub h2y).intervalIntegrable _ _) ((continuous_const.mul h3y).intervalIntegrable _ _)
      fun y hy => ?_
    have hpt := hθ_bound x y hx hy
    have hexp_nn : 0 ≤ Real.exp (2 * μ (mk2 x y)) := (Real.exp_pos _).le
    have hlhs : Real.exp (2 * μ (mk2 x y)) *
          (∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi,
            (matVfV (matVfX μ U) (mk3 x y θ) i j) ^ 2) -
        Real.exp (2 * μ (mk2 x y)) *
          (∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi,
            (matVfX μ U (mk3 x y θ) i j) ^ 2) =
        Real.exp (2 * μ (mk2 x y)) *
          (∑ i : Fin m, ∑ j : Fin m,
            ((∫ θ in (-Real.pi)..Real.pi, (matVfV (matVfX μ U) (mk3 x y θ) i j) ^ 2) -
              (∫ θ in (-Real.pi)..Real.pi, (matVfX μ U (mk3 x y θ) i j) ^ 2))) := by
      rw [← mul_sub]
      congr 1
      simp only [Finset.sum_sub_distrib]
    rw [hlhs]
    calc Real.exp (2 * μ (mk2 x y)) * _
        ≤ Real.exp (2 * μ (mk2 x y)) * (naSmoothMeffSq M_μ M_A M_Φ *
            ∑ i : Fin m, ∑ j : Fin m,
              ∫ θ in (-Real.pi)..Real.pi, (matVfV U (mk3 x y θ) i j) ^ 2) :=
          mul_le_mul_of_nonneg_left hpt hexp_nn
      _ = naSmoothMeffSq M_μ M_A M_Φ * (Real.exp (2 * μ (mk2 x y)) *
            ∑ i : Fin m, ∑ j : Fin m,
              ∫ θ in (-Real.pi)..Real.pi, (matVfV U (mk3 x y θ) i j) ^ 2) := by ring
  linarith

end DegreeOneCancellation

/-! ## Section 3: Unconditional Smooth Curved 2D & 3D Cube Gauge Equivalence -/

section SmoothGaugeEquiv

lemma isPestovAdmissible_vfV {L : ℝ} {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hadm : IsPestovAdmissible L u) : IsPestovAdmissible L (vfV u) := by
  refine ⟨fun x y θ => ?_, fun y θ => ⟨?_, ?_⟩, fun x θ => ⟨?_, ?_⟩⟩
  · rw [vfV_eq_deriv_mk3 hu, vfV_eq_deriv_mk3 hu]
    have hshift : (fun t : ℝ => u (mk3 x y (t + 2 * Real.pi))) = fun t => u (mk3 x y t) :=
      funext fun t => hadm.1 x y t
    have hd1 : HasDerivAt (fun t : ℝ => u (mk3 x y (t + 2 * Real.pi)))
        (deriv (fun t : ℝ => u (mk3 x y t)) (θ + 2 * Real.pi)) θ := by
      have ha : HasDerivAt (fun t : ℝ => t + 2 * Real.pi) 1 θ := by
        simpa using (hasDerivAt_id θ).add_const (2 * Real.pi)
      have hf := ((hu.comp ((contDiff_mk3_theta x y).of_le (by simp))).differentiable
        (by simp) (θ + 2 * Real.pi)).hasDerivAt
      simpa only [Function.comp_def, mul_one] using hf.comp θ ha
    rw [hshift] at hd1
    exact hd1.deriv.symm
  · rw [vfV_eq_deriv_mk3 hu]
    have hz : (fun t : ℝ => u (mk3 (L / 2) y t)) = fun _ => 0 := funext fun t => (hadm.2.1 y t).1
    rw [hz, deriv_const]
  · rw [vfV_eq_deriv_mk3 hu]
    have hz : (fun t : ℝ => u (mk3 (-L / 2) y t)) = fun _ => 0 := funext fun t => (hadm.2.1 y t).2
    rw [hz, deriv_const]
  · rw [vfV_eq_deriv_mk3 hu]
    have hz : (fun t : ℝ => u (mk3 x (L / 2) t)) = fun _ => 0 := funext fun t => (hadm.2.2 x t).1
    rw [hz, deriv_const]
  · rw [vfV_eq_deriv_mk3 hu]
    have hz : (fun t : ℝ => u (mk3 x (-L / 2) t)) = fun _ => 0 := funext fun t => (hadm.2.2 x t).2
    rw [hz, deriv_const]

lemma smNormSq_eq_zero_imp_zero {L : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : Continuous μ)
    {f : R3 → ℝ} (hf : Continuous f) (h0 : smNormSq L μ f = 0) :
    ∀ x y θ : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      θ ∈ Set.Icc (-Real.pi) Real.pi → f (mk3 x y θ) = 0 := by
  have hcont_in : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      f (mk3 p.1.1 p.1.2 p.2) * f (mk3 p.1.1 p.1.2 p.2) * Real.exp (2 * μ (mk2 p.1.1 p.1.2))) := by
    have h1 := hf.comp continuous_mk3_prod'
    have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ => Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (hμ.comp (continuous_mk2_prod'.comp continuous_fst)))
    exact (h1.mul h1).mul h2
  have hcont_θ : Continuous (fun q : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
      f (mk3 q.1 q.2 θ) * f (mk3 q.1 q.2 θ) * Real.exp (2 * μ (mk2 q.1 q.2))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont_in (-Real.pi) Real.pi
  have hcont_y : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont_θ (-L / 2) (L / 2)
  have hnn_in : ∀ x y θ : ℝ,
      0 ≤ f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := fun x y θ =>
    mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hnn_θ : ∀ x y : ℝ, 0 ≤ ∫ θ in (-Real.pi)..Real.pi,
      f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := fun x y =>
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => hnn_in x y θ
  have hnn_y : ∀ x : ℝ, 0 ≤ ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := fun x =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ => hnn_θ x y
  intro x y θ hx hy hθ
  have hx0 : (∫ y' in (-L / 2)..(L / 2), ∫ θ' in (-Real.pi)..Real.pi,
      f (mk3 x y' θ') * f (mk3 x y' θ') * Real.exp (2 * μ (mk2 x y'))) = 0 := by
    by_contra hne
    have hpos : 0 < ∫ y' in (-L / 2)..(L / 2), ∫ θ' in (-Real.pi)..Real.pi,
        f (mk3 x y' θ') * f (mk3 x y' θ') * Real.exp (2 * μ (mk2 x y')) :=
      lt_of_le_of_ne (hnn_y x) (Ne.symm hne)
    have hgt : 0 < smNormSq L μ f :=
      intervalIntegral.integral_pos (by linarith) hcont_y.continuousOn
        (fun x' _ => hnn_y x') ⟨x, hx, hpos⟩
    linarith
  have hy0 : (∫ θ' in (-Real.pi)..Real.pi,
      f (mk3 x y θ') * f (mk3 x y θ') * Real.exp (2 * μ (mk2 x y))) = 0 := by
    by_contra hne
    have hpos : 0 < ∫ θ' in (-Real.pi)..Real.pi,
        f (mk3 x y θ') * f (mk3 x y θ') * Real.exp (2 * μ (mk2 x y)) :=
      lt_of_le_of_ne (hnn_θ x y) (Ne.symm hne)
    have hgt : 0 < ∫ y' in (-L / 2)..(L / 2), ∫ θ' in (-Real.pi)..Real.pi,
        f (mk3 x y' θ') * f (mk3 x y' θ') * Real.exp (2 * μ (mk2 x y')) :=
      intervalIntegral.integral_pos (by linarith)
        (hcont_θ.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y' _ => hnn_θ x y') ⟨y, hy, hpos⟩
    linarith
  have hpt0 : f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) = 0 := by
    by_contra hne
    have hpos : 0 < f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) :=
      lt_of_le_of_ne (hnn_in x y θ) (Ne.symm hne)
    have hgt : 0 < ∫ θ' in (-Real.pi)..Real.pi,
        f (mk3 x y θ') * f (mk3 x y θ') * Real.exp (2 * μ (mk2 x y)) :=
      intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        (hcont_in.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).continuousOn
        (fun θ' _ => hnn_in x y θ') ⟨θ, hθ, hpos⟩
    linarith
  have hexp_ne : Real.exp (2 * μ (mk2 x y)) ≠ 0 := (Real.exp_pos _).ne'
  have hsq0 : f (mk3 x y θ) * f (mk3 x y θ) = 0 := (mul_eq_zero.mp hpt0).resolve_right hexp_ne
  exact mul_self_eq_zero.mp hsq0

/-- **Unconditional Smooth (`C³`, Non-Analytic, Non-Unitary) Curved 2D Non-Abelian X-Ray Gauge
Equivalence:**
On any non-positively curved conformal surface `(Q_L, e^{2μ} I₂)` (`K ≤ 0`) with geodesic flow
Poincaré constant `C_P` satisfying `C_P * naSmoothMeffSq M_μ M_A M_Φ < 1`, any `C³`
Pestov-admissible non-Abelian transport quotient `W = 1 + U` (`W|_{∂Q_L} = 1`) is **fibre-
independent** (`V U = 0`), so `g(x, y) := 1 + U(x, y, 0)` is a smooth `C³` boundary-fixing gauge
(`g|_{∂Q_L} = 1`) intertwining `(A₁₀, A₁₁, Φ₁)` and `(A₂₀, A₂₁, Φ₂)` on `[-L/2, L/2]²`! -/
theorem naSmooth_curved_2D_gaugeEquiv {m : ℕ} {L M_μ M_A M_Φ C_P : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : C_P * naSmoothMeffSq M_μ M_A M_Φ < 1)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      gaussCurv2D μ (mk2 x y) ≤ 0)
    (hμ_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      Real.exp (-μ (mk2 x y)) ≤ M_μ)
    (hPoinc : ∀ v : R3 → ℝ, ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L μ v ≤ C_P * smNormSq L μ (vfX μ v))
    {A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m}
    (hA₁₀ : ∀ i j, Continuous (fun q => A₁₀ q i j))
    (hA₁₁ : ∀ i j, Continuous (fun q => A₁₁ q i j))
    (hΦ₁ : ∀ i j, Continuous (fun q => Φ₁ q i j))
    (hA₂₀ : ∀ i j, Continuous (fun q => A₂₀ q i j))
    (hA₂₁ : ∀ i j, Continuous (fun q => A₂₁ q i j))
    (hΦ₂ : ∀ i j, Continuous (fun q => Φ₂ q i j))
    (hA₁_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₁₀ (mk2 x y)) + frobSq (A₁₁ (mk2 x y)) ≤ M_A ^ 2)
    (hA₂_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₂₀ (mk2 x y)) + frobSq (A₂₁ (mk2 x y)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (Φ₁ (mk2 x y)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (Φ₂ (mk2 x y)) ≤ M_Φ ^ 2)
    {U : R3 → MatR m} (hU : ∀ i j : Fin m, ContDiff ℝ 3 (fun p => U p i j))
    (hadm : IsMatPestovAdmissible L U)
    (hPDE : ∀ p : R3, matVfX μ U p =
      -(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * (1 + U p) +
        (1 + U p) * (matConnEval2D μ A₂₀ A₂₁ Φ₂ p)) :
    let g : R2 → MatR m := fun q => 1 + U (mk3 (q 0) (q 1) 0)
    -- 1. `g` is entrywise `C³` smooth:
    (∀ i j : Fin m, ContDiff ℝ 3 (fun q : R2 => g q i j)) ∧
    -- 2. `g = 1` identically on all four sides of `∂([-L/2, L/2]²)`:
    (∀ y : ℝ, g (mk2 (L / 2) y) = 1 ∧ g (mk2 (-L / 2) y) = 1) ∧
    (∀ x : ℝ, g (mk2 x (L / 2)) = 1 ∧ g (mk2 x (-L / 2)) = 1) ∧
    -- 3. `g` intertwines `(A₁₀, A₁₁, Φ₁)` and `(A₂₀, A₂₁, Φ₂)` everywhere on `[-L/2, L/2]²`:
    (∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      Matrix.of (fun i j => d2 0 (fun q => g q i j) (mk2 x y)) + A₁₀ (mk2 x y) * g (mk2 x y) =
        g (mk2 x y) * A₂₀ (mk2 x y) ∧
      Matrix.of (fun i j => d2 1 (fun q => g q i j) (mk2 x y)) + A₁₁ (mk2 x y) * g (mk2 x y) =
        g (mk2 x y) * A₂₁ (mk2 x y) ∧
      Φ₁ (mk2 x y) * g (mk2 x y) = g (mk2 x y) * Φ₂ (mk2 x y)) := by
  intro g
  -- Step 1: Combine energy inequality + Poincaré bound to force `matSmNormSq L μ (matVfV U) = 0`:
  have henergy := naSmooth_curved_2D_energy_ineq hL hMμ hMA hMΦ hμ hK hμ_bd
    hA₁₀ hA₁₁ hΦ₁ hA₂₀ hA₂₁ hΦ₂ hA₁_bd hA₂_bd hΦ₁_bd hΦ₂_bd hU hadm hPDE
  have hpoinc_mat : matSmNormSq L μ (matVfV U) ≤ C_P * matSmNormSq L μ (matVfX μ (matVfV U)) := by
    unfold matSmNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact hPoinc _ (contDiff_dR_local (n := 2) (hU i j) 2)
      (isPestovAdmissible_vfV ((hU i j).of_le (by simp)) (hadm i j))
  have hVnorm_nn : 0 ≤ matSmNormSq L μ (matVfV U) := by
    unfold matSmNormSq
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold smNormSq smInner
    refine intervalIntegral.integral_nonneg (by linarith) fun x _ =>
      intervalIntegral.integral_nonneg (by linarith) fun y _ =>
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ =>
          mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hXnorm_nn : 0 ≤ matSmNormSq L μ (matVfX μ (matVfV U)) := by
    unfold matSmNormSq
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold smNormSq smInner
    refine intervalIntegral.integral_nonneg (by linarith) fun x _ =>
      intervalIntegral.integral_nonneg (by linarith) fun y _ =>
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ =>
          mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hVnorm_zero : matSmNormSq L μ (matVfV U) = 0 := by
    rcases le_or_gt C_P 0 with hCP | hCP
    · have : C_P * matSmNormSq L μ (matVfX μ (matVfV U)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hCP hXnorm_nn
      linarith
    · have hmul := mul_le_mul_of_nonneg_left henergy hCP.le
      nlinarith
  -- Step 2: Every entry of `matVfV U` vanishes everywhere on `[-L/2, L/2]² × [-π, π]`:
  have hV_zero : ∀ i j : Fin m, ∀ x y θ : ℝ,
      x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      θ ∈ Set.Icc (-Real.pi) Real.pi → matVfV U (mk3 x y θ) i j = 0 := by
    intro i j x y θ hx hy hθ
    have hnn_ij : ∀ a b : Fin m, 0 ≤ smNormSq L μ (fun p => matVfV U p a b) := fun a b => by
      unfold smNormSq smInner
      refine intervalIntegral.integral_nonneg (by linarith) fun x' _ =>
        intervalIntegral.integral_nonneg (by linarith) fun y' _ =>
          intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ' _ =>
            mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
    have hij_zero : smNormSq L μ (fun p => matVfV U p i j) = 0 := by
      have hi : (∑ j' : Fin m, smNormSq L μ (fun p => matVfV U p i j')) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => hnn_ij a b).mp hVnorm_zero i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn_ij i b).mp hi j (Finset.mem_univ j)
    exact smNormSq_eq_zero_imp_zero hL hμ.continuous
      (contDiff_dR_local (n := 2) (hU i j) 2).continuous hij_zero x y θ hx hy hθ
  -- Step 3: `U(x, y, θ) = U(x, y, 0)` on `[-L/2, L/2]² × [-π, π]`, so `1 + U(x, y, θ) = g(x, y)`:
  have hU_indep : ∀ x y θ : ℝ,
      x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      θ ∈ Set.Icc (-Real.pi) Real.pi → 1 + U (mk3 x y θ) = g (mk2 x y) := by
    intro x y θ hx hy hθ
    ext i j
    have hconst : U (mk3 x y θ) i j = U (mk3 x y 0) i j := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) θ,
          HasDerivAt (fun s : ℝ => U (mk3 x y s) i j) 0 t := fun t ht => by
        have ht_in : t ∈ Set.Icc (-Real.pi) Real.pi := by
          rcases le_total 0 θ with h0θ | hθ0
          · rw [uIcc_of_le h0θ] at ht; exact ⟨by linarith [Real.pi_pos, ht.1], le_trans ht.2 hθ.2⟩
          · rw [uIcc_of_ge hθ0] at ht; exact ⟨le_trans hθ.1 ht.1, by linarith [Real.pi_pos, ht.2]⟩
        have h1 : HasDerivAt (fun s : ℝ => U (mk3 x y s) i j) (matVfV U (mk3 x y t) i j) t :=
          ((hU i j).differentiable (by norm_num) (mk3 x y t)).hasFDerivAt.comp_hasDerivAt
            t (hasDerivAt_mk3_theta x y t)
        rwa [hV_zero i j x y t hx hy ht_in] at h1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      linarith
    simp [g, hconst]
  -- Step 4: Smoothness & boundary values of `g`, plus 4-angle algebraic separation of `(A, Φ)`:
  have hmk_g : ContDiff ℝ (⊤ : ℕ∞) (fun q : R2 => mk3 (q 0) (q 1) 0) := by
    have heq : (fun q : R2 => mk3 (q 0) (q 1) 0) =
        fun q => (q 0) • b3 0 + (q 1) • b3 1 + (0 : ℝ) • b3 2 :=
      funext fun q => mk3_eq_lin' (q 0) (q 1) 0
    rw [heq]
    exact ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).smul contDiff_const).add
      (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).smul contDiff_const)).add
      contDiff_const
  refine ⟨fun i j => ?_, fun y => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun x y hx hy => ?_⟩
  · change ContDiff ℝ 3 (fun q : R2 => (1 : MatR m) i j + U (mk3 (q 0) (q 1) 0) i j)
    exact contDiff_const.add ((hU i j).comp (hmk_g.of_le (by simp)))
  · ext i j; simp [g, (hadm i j).2.1 y 0 |>.1]
  · ext i j; simp [g, (hadm i j).2.1 y 0 |>.2]
  · ext i j; simp [g, (hadm i j).2.2 x 0 |>.1]
  · ext i j; simp [g, (hadm i j).2.2 x 0 |>.2]
  · -- At `(x, y) ∈ [-L/2, L/2]²`, compute `dR 0 U`, `dR 1 U` in terms of `d2 0 g`, `d2 1 g`:
    have hd0_g : ∀ i j θ, θ ∈ Set.Icc (-Real.pi) Real.pi →
        dR 0 (fun p => U p i j) (mk3 x y θ) = d2 0 (fun q => g q i j) (mk2 x y) := by
      intro i j θ hθ
      -- Since `U(x', y, θ) = U(x', y, 0)` for all `x' ∈ [-L/2, L/2]`, their `x`-derivatives match;
      -- Wait: at boundary `x = ±L/2`, we use `HasDerivWithinAt` on `[-L/2, L/2]` which has `L > 0`
      -- so `UniqueDiffWithinAt ℝ (Icc (-L/2) (L/2)) x` holds!
      have hagree : Set.EqOn (fun t : ℝ => U (mk3 t y θ) i j)
          (fun t : ℝ => g (mk2 t y) i j - (1 : MatR m) i j) (Set.Icc (-L / 2) (L / 2)) := by
        intro t ht
        have h1 := congrFun (congrFun (hU_indep t y θ ht hy hθ) i) j
        simp only [Matrix.add_apply] at h1
        linarith
      have hline3 : HasDerivAt (fun t : ℝ => mk3 t y θ) (b3 0) x := by
        have heq : (fun t : ℝ => mk3 t y θ) = fun t => t • b3 0 + (y • b3 1 + θ • b3 2) :=
          funext fun t => by rw [mk3_eq_lin']; abel
        rw [heq]
        simpa using ((hasDerivAt_id x).smul_const (b3 0)).add_const (y • b3 1 + θ • b3 2)
      have hline2 : HasDerivAt (fun t : ℝ => mk2 t y) (e2 0) x := by
        have heq : (fun t : ℝ => mk2 t y) = fun t => t • e2 0 + y • e2 1 :=
          funext fun t => mk2_eq_lin' t y
        rw [heq]; simpa using ((hasDerivAt_id x).smul_const (e2 0)).add_const (y • e2 1)
      have hdL : HasDerivWithinAt (fun t : ℝ => U (mk3 t y θ) i j)
          (dR 0 (fun p => U p i j) (mk3 x y θ)) (Set.Icc (-L / 2) (L / 2)) x := by
        have h1 : HasDerivAt (fun t : ℝ => U (mk3 t y θ) i j)
            (dR 0 (fun p => U p i j) (mk3 x y θ)) x := by
          have hfun : (fun t : ℝ => U (mk3 t y θ) i j) =
              (fun p => U p i j) ∘ (fun t => mk3 t y θ) := rfl
          rw [hfun]
          exact ((hU i j).differentiable (by norm_num) (mk3 x y θ)).hasFDerivAt.comp_hasDerivAt
            x hline3
        exact h1.hasDerivWithinAt
      have hg_cd : ContDiff ℝ 1 (fun q : R2 => g q i j) :=
        contDiff_const.add (((hU i j).of_le (by norm_num)).comp (hmk_g.of_le (by simp)))
      have hdR : HasDerivWithinAt (fun t : ℝ => g (mk2 t y) i j - (1 : MatR m) i j)
          (d2 0 (fun q => g q i j) (mk2 x y)) (Set.Icc (-L / 2) (L / 2)) x := by
        have h1 : HasDerivAt (fun t : ℝ => g (mk2 t y) i j)
            (d2 0 (fun q => g q i j) (mk2 x y)) x := by
          have hfun : (fun t : ℝ => g (mk2 t y) i j) =
              (fun q => g q i j) ∘ (fun t => mk2 t y) := rfl
          rw [hfun]
          exact (hg_cd.differentiable (by simp) (mk2 x y)).hasFDerivAt.comp_hasDerivAt x hline2
        exact ((h1.fun_sub (hasDerivAt_const x ((1 : MatR m) i j))).congr_deriv
          (by ring)).hasDerivWithinAt
      have hud : UniqueDiffWithinAt ℝ (Set.Icc (-L / 2) (L / 2)) x :=
        uniqueDiffOn_Icc (by linarith) x hx
      exact hud.eq_deriv _ (hdL.congr (fun t ht => (hagree ht).symm) (hagree hx).symm) hdR
    have hd1_g : ∀ i j θ, θ ∈ Set.Icc (-Real.pi) Real.pi →
        dR 1 (fun p => U p i j) (mk3 x y θ) = d2 1 (fun q => g q i j) (mk2 x y) := by
      intro i j θ hθ
      have hagree : Set.EqOn (fun t : ℝ => U (mk3 x t θ) i j)
          (fun t : ℝ => g (mk2 x t) i j - (1 : MatR m) i j) (Set.Icc (-L / 2) (L / 2)) := by
        intro t ht
        have h1 := congrFun (congrFun (hU_indep x t θ hx ht hθ) i) j
        simp only [Matrix.add_apply] at h1
        linarith
      have hline3 : HasDerivAt (fun t : ℝ => mk3 x t θ) (b3 1) y := by
        have heq : (fun t : ℝ => mk3 x t θ) = fun t => t • b3 1 + (x • b3 0 + θ • b3 2) :=
          funext fun t => by rw [mk3_eq_lin']; abel
        rw [heq]
        simpa using ((hasDerivAt_id y).smul_const (b3 1)).add_const (x • b3 0 + θ • b3 2)
      have hline2 : HasDerivAt (fun t : ℝ => mk2 x t) (e2 1) y := by
        have heq : (fun t : ℝ => mk2 x t) = fun t => t • e2 1 + x • e2 0 :=
          funext fun t => by rw [mk2_eq_lin']; abel
        rw [heq]; simpa using ((hasDerivAt_id y).smul_const (e2 1)).add_const (x • e2 0)
      have hdL : HasDerivWithinAt (fun t : ℝ => U (mk3 x t θ) i j)
          (dR 1 (fun p => U p i j) (mk3 x y θ)) (Set.Icc (-L / 2) (L / 2)) y := by
        have h1 : HasDerivAt (fun t : ℝ => U (mk3 x t θ) i j)
            (dR 1 (fun p => U p i j) (mk3 x y θ)) y := by
          have hfun : (fun t : ℝ => U (mk3 x t θ) i j) =
              (fun p => U p i j) ∘ (fun t => mk3 x t θ) := rfl
          rw [hfun]
          exact ((hU i j).differentiable (by norm_num) (mk3 x y θ)).hasFDerivAt.comp_hasDerivAt
            y hline3
        exact h1.hasDerivWithinAt
      have hg_cd : ContDiff ℝ 1 (fun q : R2 => g q i j) :=
        contDiff_const.add (((hU i j).of_le (by norm_num)).comp (hmk_g.of_le (by simp)))
      have hdR : HasDerivWithinAt (fun t : ℝ => g (mk2 x t) i j - (1 : MatR m) i j)
          (d2 1 (fun q => g q i j) (mk2 x y)) (Set.Icc (-L / 2) (L / 2)) y := by
        have h1 : HasDerivAt (fun t : ℝ => g (mk2 x t) i j)
            (d2 1 (fun q => g q i j) (mk2 x y)) y := by
          have hfun : (fun t : ℝ => g (mk2 x t) i j) =
              (fun q => g q i j) ∘ (fun t => mk2 x t) := rfl
          rw [hfun]
          exact (hg_cd.differentiable (by simp) (mk2 x y)).hasFDerivAt.comp_hasDerivAt y hline2
        exact ((h1.fun_sub (hasDerivAt_const y ((1 : MatR m) i j))).congr_deriv
          (by ring)).hasDerivWithinAt
      have hud : UniqueDiffWithinAt ℝ (Set.Icc (-L / 2) (L / 2)) y :=
        uniqueDiffOn_Icc (by linarith) y hy
      exact hud.eq_deriv _ (hdL.congr (fun t ht => (hagree ht).symm) (hagree hy).symm) hdR
    -- Reduced algebraic PDE at `(x, y)` for any `θ ∈ [-π, π]`:
    set q : R2 := mk2 x y
    set c_μ : ℝ := Real.exp (-μ q)
    have hcμ_ne : c_μ ≠ 0 := (Real.exp_pos _).ne'
    have hxy : ∀ θ : ℝ, xy2 (mk3 x y θ) = q := fun θ => by ext k; fin_cases k <;> rfl
    have hred : ∀ θ : ℝ, θ ∈ Set.Icc (-Real.pi) Real.pi → ∀ i j : Fin m,
        c_μ * (Real.cos θ * d2 0 (fun z => g z i j) q +
            Real.sin θ * d2 1 (fun z => g z i j) q) =
          c_μ * Real.cos θ * (-((A₁₀ q * g q) i j) + (g q * A₂₀ q) i j) +
            c_μ * Real.sin θ * (-((A₁₁ q * g q) i j) + (g q * A₂₁ q) i j) +
            (-((Φ₁ q * g q) i j) + (g q * Φ₂ q) i j) := by
      intro θ hθ i j
      have hp := congrFun (congrFun (hPDE (mk3 x y θ)) i) j
      rw [hU_indep x y θ hx hy hθ] at hp
      have hV0 : dR 2 (fun p => U p i j) (mk3 x y θ) = 0 := hV_zero i j x y θ hx hy hθ
      have h2mk : mk3 x y θ 2 = θ := rfl
      have hLHS : matVfX μ U (mk3 x y θ) i j =
          c_μ * (Real.cos θ * d2 0 (fun z => g z i j) q +
            Real.sin θ * d2 1 (fun z => g z i j) q) := by
        simp only [matVfX, vfX, hxy, h2mk, hV0, mul_zero, add_zero, hd0_g i j θ hθ, hd1_g i j θ hθ]
        rfl
      rw [hLHS] at hp
      rw [hp]
      change (-matConnEval2D μ A₁₀ A₁₁ Φ₁ (mk3 x y θ) * g q +
        g q * matConnEval2D μ A₂₀ A₂₁ Φ₂ (mk3 x y θ)) i j = _
      simp only [matConnEval2D, hxy, h2mk, c_μ, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mul_add, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hpi : 0 < Real.pi := Real.pi_pos
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith, hpi.le⟩
    have hpi_mem : Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith, le_rfl⟩
    have hpi2_mem : (Real.pi / 2) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    have hnpi2_mem : (-(Real.pi / 2)) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have h0 := hred 0 h0_mem i j
      have hpi_eq := hred Real.pi hpi_mem i j
      simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at h0 hpi_eq
      have hmul : c_μ *
          (d2 0 (fun z => g z i j) q + (A₁₀ q * g q) i j - (g q * A₂₀ q) i j) = 0 := by
        linarith
      have hz := (mul_eq_zero.mp hmul).resolve_left hcμ_ne
      simp only [Matrix.add_apply, Matrix.of_apply]; linarith
    · ext i j
      have hp2 := hred (Real.pi / 2) hpi2_mem i j
      have hm2 := hred (-(Real.pi / 2)) hnpi2_mem i j
      simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg] at hp2 hm2
      have hmul : c_μ *
          (d2 1 (fun z => g z i j) q + (A₁₁ q * g q) i j - (g q * A₂₁ q) i j) = 0 := by
        linarith
      have hz := (mul_eq_zero.mp hmul).resolve_left hcμ_ne
      simp only [Matrix.add_apply, Matrix.of_apply]; linarith
    · ext i j
      have h0 := hred 0 h0_mem i j
      have hpi_eq := hred Real.pi hpi_mem i j
      simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at h0 hpi_eq
      linarith

/-- Linear continuous operator representation of `MatR m` on `EuclideanSpace ℝ (Fin m)`
(gives `[NormedRing]`, `[NormedAlgebra ℝ]`, `[CompleteSpace]` automatically for
`LinearMatrixODE.twoSidedLinearODE_eq_zero`). -/
abbrev MatOp (m : ℕ) := EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)

noncomputable def matToOp {m : ℕ} (M : MatR m) : MatOp m :=
  ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    ((Matrix.toLin' M).comp (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap)).toContinuousLinearMap

lemma matToOp_apply {m : ℕ} (M : MatR m) (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    matToOp M v i = ∑ j : Fin m, M i j * v j := by
  simp [matToOp, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

lemma matToOp_add {m : ℕ} (A B : MatR m) : matToOp (A + B) = matToOp A + matToOp B := by
  ext v i
  simp only [matToOp_apply, add_apply, PiLp.add_apply, Matrix.add_apply,
    add_mul, Finset.sum_add_distrib]

lemma matToOp_sub {m : ℕ} (A B : MatR m) : matToOp (A - B) = matToOp A - matToOp B := by
  ext v i
  simp only [matToOp_apply, sub_apply, PiLp.sub_apply, Matrix.sub_apply,
    sub_mul, Finset.sum_sub_distrib]

lemma matToOp_neg {m : ℕ} (A : MatR m) : matToOp (-A) = -matToOp A := by
  ext v i
  simp only [matToOp_apply, neg_apply, PiLp.neg_apply, Matrix.neg_apply,
    neg_mul, Finset.sum_neg_distrib]

lemma matToOp_smul {m : ℕ} (c : ℝ) (A : MatR m) : matToOp (c • A) = c • matToOp A := by
  ext v i
  simp only [matToOp_apply, smul_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

lemma matToOp_mul {m : ℕ} (A B : MatR m) : matToOp (A * B) = matToOp A * matToOp B := by
  ext v i
  change matToOp (A * B) v i = matToOp A (matToOp B v) i
  simp only [matToOp_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma matToOp_zero {m : ℕ} : matToOp (0 : MatR m) = 0 := by
  ext v i; simp [matToOp_apply]

lemma matToOp_sum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → MatR m) :
    matToOp (∑ i ∈ s, f i) = ∑ i ∈ s, matToOp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matToOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matToOp_add, ih]

lemma matToOp_eq_sum_single {m : ℕ} (M : MatR m) :
    matToOp M = ∑ i : Fin m, ∑ j : Fin m, M i j • matToOp (Matrix.single i j (1 : ℝ)) := by
  have hM : M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : ℝ) := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hjc; simp [hjc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro i _ hir
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hir]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  conv_lhs => rw [hM]
  rw [matToOp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matToOp_sum]
  refine Finset.sum_congr rfl fun j _ => matToOp_smul _ _

lemma matToOp_injective {m : ℕ} {A B : MatR m} (h : matToOp A = matToOp B) : A = B := by
  ext i j
  have hv := congrArg (fun T : MatOp m => T (PiLp.single 2 j (1 : ℝ)) i) h
  simp only [matToOp_apply] at hv
  have hL : (∑ k : Fin m, A i k * (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin m)) k) =
      A i j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hR : (∑ k : Fin m, B i k * (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin m)) k) =
      B i j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  linarith

private lemma matToOp_continuous_of_entries {m : ℕ} {f : ℝ → MatR m}
    (hf : ∀ i j : Fin m, Continuous (fun t => f t i j)) :
    Continuous (fun t => matToOp (f t)) := by
  have heq : (fun t : ℝ => matToOp (f t)) =
      fun t => ∑ i : Fin m, ∑ j : Fin m, f t i j • matToOp (Matrix.single i j (1 : ℝ)) :=
    funext fun t => matToOp_eq_sum_single (f t)
  rw [heq]
  exact cont_finset_sum _ fun i _ => cont_finset_sum _ fun j _ =>
    (hf i j).smul continuous_const

private lemma matToOp_hasDerivAt_of_entries {m : ℕ} {f f' : ℝ → MatR m} {t : ℝ}
    (hd : ∀ i j : Fin m, HasDerivAt (fun s => f s i j) (f' t i j) t) :
    HasDerivAt (fun s => matToOp (f s)) (matToOp (f' t)) t := by
  have heq : (fun s : ℝ => matToOp (f s)) =
      fun s => ∑ i : Fin m, ∑ j : Fin m, f s i j • matToOp (Matrix.single i j (1 : ℝ)) :=
    funext fun s => matToOp_eq_sum_single (f s)
  rw [heq, matToOp_eq_sum_single (f' t)]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hd i j).smul_const (matToOp (Matrix.single i j (1 : ℝ)))

/-- **Global 3D Smooth (`C³`, Non-Analytic, Non-Unitary) Non-Abelian X-Ray Gauge Equivalence on
`[-L/2, L/2]³`:**
Suppose two smooth 3D matrix connections + Higgs fields `(A₁₀, A₁₁, A₁₂, Φ₁)` and
`(A₂₀, A₂₁, A₂₂, Φ₂)` satisfy the slicewise `C³` non-Abelian transport equations on horizontal
`z`-slices and vertical `x`-slices of the 3D cube `[-L/2, L/2]³` with `K ≤ 0` and
`C_P * naSmoothMeffSq M_μ M_A M_Φ < 1`.
Then gluing the horizontal slice gauges `g_z(x, y)` and vertical slice gauges `h_x(y, z)` along
every `y`-line via `LinearMatrixODE.twoSidedLinearODE_eq_zero` produces a **SINGLE global 3D
matrix gauge `g(x, y, z)`** that:
1. equals `1` identically on **all 6 boundary faces** (`x = ±L/2`, `y = ±L/2`, `z = ±L/2`), and
2. satisfies **all four 3D gauge-intertwining equations**
   `∂_x g + A₁₀ g = g A₂₀`, `∂_y g + A₁₁ g = g A₂₁`, `∂_z g + A₁₂ g = g A₂₂`, `Φ₁ g = g Φ₂`
   everywhere on `[-L/2, L/2]³` (zero real-analyticity, zero unitarity)! -/
theorem naSmooth_3D_cube_gaugeEquiv {m : ℕ} {L M_μ M_A M_Φ C_P : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : C_P * naSmoothMeffSq M_μ M_A M_Φ < 1)
    {A₁₀ A₁₁ A₁₂ Φ₁ A₂₀ A₂₁ A₂₂ Φ₂ : R3 → MatR m}
    (hA₁₀ : ∀ i j, Continuous (fun p => A₁₀ p i j))
    (hA₁₁ : ∀ i j, Continuous (fun p => A₁₁ p i j))
    (hA₁₂ : ∀ i j, Continuous (fun p => A₁₂ p i j))
    (hΦ₁ : ∀ i j, Continuous (fun p => Φ₁ p i j))
    (hA₂₀ : ∀ i j, Continuous (fun p => A₂₀ p i j))
    (hA₂₁ : ∀ i j, Continuous (fun p => A₂₁ p i j))
    (hA₂₂ : ∀ i j, Continuous (fun p => A₂₂ p i j))
    (hΦ₂ : ∀ i j, Continuous (fun p => Φ₂ p i j))
    (hA₁_xy : ∀ x y z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₁₀ (mk3 x y z)) + frobSq (A₁₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_xy : ∀ x y z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₂₀ (mk3 x y z)) + frobSq (A₂₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₁_yz : ∀ x y z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₁₁ (mk3 x y z)) + frobSq (A₁₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_yz : ∀ x y z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₂₁ (mk3 x y z)) + frobSq (A₂₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x y z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) → frobSq (Φ₁ (mk3 x y z)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x y z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) → frobSq (Φ₂ (mk3 x y z)) ≤ M_Φ ^ 2)
    {μz νx : ℝ → R2 → ℝ}
    (hμz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ContDiff ℝ 3 (μz z))
    (hνx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ContDiff ℝ 3 (νx x))
    (hKz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ x y : ℝ,
      x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      gaussCurv2D (μz z) (mk2 x y) ≤ 0)
    (hKx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y z : ℝ,
      y ∈ Set.Icc (-L / 2) (L / 2) → z ∈ Set.Icc (-L / 2) (L / 2) →
      gaussCurv2D (νx x) (mk2 y z) ≤ 0)
    (hμz_bd : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ x y : ℝ,
      x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      Real.exp (-μz z (mk2 x y)) ≤ M_μ)
    (hνx_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y z : ℝ,
      y ∈ Set.Icc (-L / 2) (L / 2) → z ∈ Set.Icc (-L / 2) (L / 2) →
      Real.exp (-νx x (mk2 y z)) ≤ M_μ)
    (hPz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ v : R3 → ℝ,
      ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L (μz z) v ≤ C_P * smNormSq L (μz z) (vfX (μz z) v))
    (hPx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ v : R3 → ℝ,
      ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L (νx x) v ≤ C_P * smNormSq L (νx x) (vfX (νx x) v))
    {Uz Vx : ℝ → R3 → MatR m}
    (hUz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ i j : Fin m, ContDiff ℝ 3 (fun p => Uz z p i j))
    (hVx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ i j : Fin m, ContDiff ℝ 3 (fun p => Vx x p i j))
    (hadm_z : ∀ z ∈ Set.Icc (-L / 2) (L / 2), IsMatPestovAdmissible L (Uz z))
    (hadm_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2), IsMatPestovAdmissible L (Vx x))
    (hPDE_z : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ p : R3,
      matVfX (μz z) (Uz z) p =
        -(matConnEval2D (μz z) (fun q => A₁₀ (mk3 (q 0) (q 1) z))
            (fun q => A₁₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₁ (mk3 (q 0) (q 1) z)) p) *
            (1 + Uz z p) +
          (1 + Uz z p) * (matConnEval2D (μz z) (fun q => A₂₀ (mk3 (q 0) (q 1) z))
            (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)) p))
    (hPDE_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ p : R3,
      matVfX (νx x) (Vx x) p =
        -(matConnEval2D (νx x) (fun q => A₁₁ (mk3 x (q 0) (q 1)))
            (fun q => A₁₂ (mk3 x (q 0) (q 1))) (fun q => Φ₁ (mk3 x (q 0) (q 1))) p) *
            (1 + Vx x p) +
          (1 + Vx x p) * (matConnEval2D (νx x) (fun q => A₂₁ (mk3 x (q 0) (q 1)))
            (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1))) p)) :
    let g : R3 → MatR m := fun p => 1 + Uz (p 2) (mk3 (p 0) (p 1) 0)
    -- 1. Exact 3D gluing: horizontal `z`-slice gauge = vertical `x`-slice gauge on `[-L/2, L/2]³`:
    (∀ x y z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) → g (mk3 x y z) = 1 + Vx x (mk3 y z 0)) ∧
    -- 2. `g = 1` on ALL 6 boundary faces of `∂([-L/2, L/2]³)`:
    (∀ y z : ℝ, y ∈ Set.Icc (-L / 2) (L / 2) → z ∈ Set.Icc (-L / 2) (L / 2) →
      g (mk3 (L / 2) y z) = 1 ∧ g (mk3 (-L / 2) y z) = 1) ∧
    (∀ x z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → z ∈ Set.Icc (-L / 2) (L / 2) →
      g (mk3 x (L / 2) z) = 1 ∧ g (mk3 x (-L / 2) z) = 1) ∧
    (∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      g (mk3 x y (L / 2)) = 1 ∧ g (mk3 x y (-L / 2)) = 1) ∧
    -- 3. Global 3D gauge intertwining for all 3 connection components `(A₀, A₁, A₂)` and Higgs `Φ`:
    (∀ x y z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) →
      Matrix.of (fun i j => deriv (fun t => g (mk3 t y z) i j) x) +
          A₁₀ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₀ (mk3 x y z) ∧
      Matrix.of (fun i j => deriv (fun t => g (mk3 x t z) i j) y) +
          A₁₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₁ (mk3 x y z) ∧
      Matrix.of (fun i j => derivWithin (fun t => g (mk3 x y t) i j)
          (Set.Icc (-L / 2) (L / 2)) z) +
          A₁₂ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₂ (mk3 x y z) ∧
      Φ₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * Φ₂ (mk3 x y z)) := by
  intro g
  have hmk_xy : ∀ z : ℝ, Continuous (fun q : R2 => mk3 (q 0) (q 1) z) := fun z => by
    have heq : (fun q : R2 => mk3 (q 0) (q 1) z) =
        fun q => (q 0) • b3 0 + (q 1) • b3 1 + z • b3 2 :=
      funext fun q => mk3_eq_lin' (q 0) (q 1) z
    rw [heq]; fun_prop
  have hmk_yz : ∀ x : ℝ, Continuous (fun q : R2 => mk3 x (q 0) (q 1)) := fun x => by
    have heq : (fun q : R2 => mk3 x (q 0) (q 1)) =
        fun q => x • b3 0 + (q 0) • b3 1 + (q 1) • b3 2 :=
      funext fun q => mk3_eq_lin' x (q 0) (q 1)
    rw [heq]; fun_prop
  -- Invoke `naSmooth_curved_2D_gaugeEquiv` on every horizontal `z`-slice and vertical `x`-slice:
  have hslice_z : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      let gz : R2 → MatR m := fun q => 1 + Uz z (mk3 (q 0) (q 1) 0)
      (∀ i j : Fin m, ContDiff ℝ 3 (fun q : R2 => gz q i j)) ∧
      (∀ y : ℝ, gz (mk2 (L / 2) y) = 1 ∧ gz (mk2 (-L / 2) y) = 1) ∧
      (∀ x : ℝ, gz (mk2 x (L / 2)) = 1 ∧ gz (mk2 x (-L / 2)) = 1) ∧
      (∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
        Matrix.of (fun i j => d2 0 (fun q => gz q i j) (mk2 x y)) +
          A₁₀ (mk3 x y z) * gz (mk2 x y) = gz (mk2 x y) * A₂₀ (mk3 x y z) ∧
        Matrix.of (fun i j => d2 1 (fun q => gz q i j) (mk2 x y)) +
          A₁₁ (mk3 x y z) * gz (mk2 x y) = gz (mk2 x y) * A₂₁ (mk3 x y z) ∧
        Φ₁ (mk3 x y z) * gz (mk2 x y) = gz (mk2 x y) * Φ₂ (mk3 x y z)) := fun z hz =>
    naSmooth_curved_2D_gaugeEquiv hL hMμ hMA hMΦ hsmall (hμz z hz) (hKz z hz) (hμz_bd z hz)
      (hPz z hz) (fun i j => (hA₁₀ i j).comp (hmk_xy z)) (fun i j => (hA₁₁ i j).comp (hmk_xy z))
      (fun i j => (hΦ₁ i j).comp (hmk_xy z)) (fun i j => (hA₂₀ i j).comp (hmk_xy z))
      (fun i j => (hA₂₁ i j).comp (hmk_xy z)) (fun i j => (hΦ₂ i j).comp (hmk_xy z))
      (fun x y hx hy => hA₁_xy x y z hx hy hz) (fun x y hx hy => hA₂_xy x y z hx hy hz)
      (fun x y hx hy => hΦ₁_bd x y z hx hy hz) (fun x y hx hy => hΦ₂_bd x y z hx hy hz)
      (hUz z hz) (hadm_z z hz) (hPDE_z z hz)
  have hslice_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      let hx_g : R2 → MatR m := fun q => 1 + Vx x (mk3 (q 0) (q 1) 0)
      (∀ i j : Fin m, ContDiff ℝ 3 (fun q : R2 => hx_g q i j)) ∧
      (∀ z : ℝ, hx_g (mk2 (L / 2) z) = 1 ∧ hx_g (mk2 (-L / 2) z) = 1) ∧
      (∀ y : ℝ, hx_g (mk2 y (L / 2)) = 1 ∧ hx_g (mk2 y (-L / 2)) = 1) ∧
      (∀ y z : ℝ, y ∈ Set.Icc (-L / 2) (L / 2) → z ∈ Set.Icc (-L / 2) (L / 2) →
        Matrix.of (fun i j => d2 0 (fun q => hx_g q i j) (mk2 y z)) +
          A₁₁ (mk3 x y z) * hx_g (mk2 y z) = hx_g (mk2 y z) * A₂₁ (mk3 x y z) ∧
        Matrix.of (fun i j => d2 1 (fun q => hx_g q i j) (mk2 y z)) +
          A₁₂ (mk3 x y z) * hx_g (mk2 y z) = hx_g (mk2 y z) * A₂₂ (mk3 x y z) ∧
        Φ₁ (mk3 x y z) * hx_g (mk2 y z) = hx_g (mk2 y z) * Φ₂ (mk3 x y z)) := fun x hx =>
    naSmooth_curved_2D_gaugeEquiv hL hMμ hMA hMΦ hsmall (hνx x hx) (hKx x hx) (hνx_bd x hx)
      (hPx x hx) (fun i j => (hA₁₁ i j).comp (hmk_yz x)) (fun i j => (hA₁₂ i j).comp (hmk_yz x))
      (fun i j => (hΦ₁ i j).comp (hmk_yz x)) (fun i j => (hA₂₁ i j).comp (hmk_yz x))
      (fun i j => (hA₂₂ i j).comp (hmk_yz x)) (fun i j => (hΦ₂ i j).comp (hmk_yz x))
      (fun y z hy hz => hA₁_yz x y z hx hy hz) (fun y z hy hz => hA₂_yz x y z hx hy hz)
      (fun y z hy hz => hΦ₁_bd x y z hx hy hz) (fun y z hy hz => hΦ₂_bd x y z hx hy hz)
      (hVx x hx) (hadm_x x hx) (hPDE_x x hx)
  -- Glue `g(x, y, z) = 1 + Vx x (mk3 y z 0)` on `[-L/2, L/2]³` via `twoSidedLinearODE_eq_zero`:
  have hglue : ∀ x y z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      z ∈ Set.Icc (-L / 2) (L / 2) → g (mk3 x y z) = 1 + Vx x (mk3 y z 0) := by
    intro x y z hx hy hz
    set gz : R2 → MatR m := fun q => 1 + Uz z (mk3 (q 0) (q 1) 0)
    set hx_g : R2 → MatR m := fun q => 1 + Vx x (mk3 (q 0) (q 1) 0)
    have hsz := hslice_z z hz
    have hsx := hslice_x x hx
    let D : ℝ → MatR m := fun t => gz (mk2 x t) - hx_g (mk2 t z)
    let M_L : ℝ → MatOp m := fun t => -matToOp (A₁₁ (mk3 x t z))
    let M_R : ℝ → MatOp m := fun t => matToOp (A₂₁ (mk3 x t z))
    have hline_y : Continuous (fun t : ℝ => mk3 x t z) := by
      have heq : (fun t : ℝ => mk3 x t z) = fun t => x • b3 0 + t • b3 1 + z • b3 2 :=
        funext fun t => mk3_eq_lin' x t z
      rw [heq]; fun_prop
    have hML_c : ContinuousOn M_L (Set.Icc (-L / 2) (L / 2)) :=
      (matToOp_continuous_of_entries fun i j => (hA₁₁ i j).comp hline_y).neg.continuousOn
    have hMR_c : ContinuousOn M_R (Set.Icc (-L / 2) (L / 2)) :=
      (matToOp_continuous_of_entries fun i j => (hA₂₁ i j).comp hline_y).continuousOn
    have hD_c : ContinuousOn (fun t => matToOp (D t)) (Set.Icc (-L / 2) (L / 2)) := by
      refine (matToOp_continuous_of_entries fun i j => ?_).continuousOn
      have h1 : Continuous (fun t : ℝ => gz (mk2 x t) i j) :=
        (hsz.1 i j).continuous.comp
          (continuous_mk2_prod'.comp (continuous_const.prodMk continuous_id))
      have h2 : Continuous (fun t : ℝ => hx_g (mk2 t z) i j) :=
        (hsx.1 i j).continuous.comp
          (continuous_mk2_prod'.comp (continuous_id.prodMk continuous_const))
      exact h1.sub h2
    have hD_hd : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
        HasDerivAt (fun s => matToOp (D s))
          (M_L t * matToOp (D t) + matToOp (D t) * M_R t) t := by
      intro t ht
      have hode_z := (hsz.2.2.2 x t hx ht).2.1
      have hode_x := (hsx.2.2.2 t z ht hz).1
      have hline_gz : HasDerivAt (fun s : ℝ => mk2 x s) (e2 1) t := by
        have heq : (fun s : ℝ => mk2 x s) = fun s => s • e2 1 + x • e2 0 :=
          funext fun s => by rw [mk2_eq_lin']; abel
        rw [heq]; simpa using ((hasDerivAt_id t).smul_const (e2 1)).add_const (x • e2 0)
      have hline_hx : HasDerivAt (fun s : ℝ => mk2 s z) (e2 0) t := by
        have heq : (fun s : ℝ => mk2 s z) = fun s => s • e2 0 + z • e2 1 :=
          funext fun s => mk2_eq_lin' s z
        rw [heq]; simpa using ((hasDerivAt_id t).smul_const (e2 0)).add_const (z • e2 1)
      have hent : ∀ i j : Fin m, HasDerivAt (fun s => D s i j)
          ((-A₁₁ (mk3 x t z) * D t + D t * A₂₁ (mk3 x t z)) i j) t := fun i j => by
        have h1 : HasDerivAt (fun s => gz (mk2 x s) i j)
            (d2 1 (fun q => gz q i j) (mk2 x t)) t := by
          have hfun : (fun s => gz (mk2 x s) i j) = (fun q => gz q i j) ∘ (fun s => mk2 x s) := rfl
          rw [hfun]
          exact ((hsz.1 i j).differentiable (by norm_num) (mk2 x t)).hasFDerivAt.comp_hasDerivAt
            t hline_gz
        have h2 : HasDerivAt (fun s => hx_g (mk2 s z) i j)
            (d2 0 (fun q => hx_g q i j) (mk2 t z)) t := by
          have hfun : (fun s => hx_g (mk2 s z) i j) =
              (fun q => hx_g q i j) ∘ (fun s => mk2 s z) := rfl
          rw [hfun]
          exact ((hsx.1 i j).differentiable (by norm_num) (mk2 t z)).hasFDerivAt.comp_hasDerivAt
            t hline_hx
        have hsub := h1.fun_sub h2
        have hdz := congrFun (congrFun hode_z i) j
        have hdx := congrFun (congrFun hode_x i) j
        simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply] at hdz hdx
        refine hsub.congr_deriv ?_
        have hdz' : d2 1 (fun q => gz q i j) (mk2 x t) =
            (∑ k, gz (mk2 x t) i k * A₂₁ (mk3 x t z) k j) -
              (∑ k, A₁₁ (mk3 x t z) i k * gz (mk2 x t) k j) := by
          change d2 1 (fun q => gz q i j) (mk2 x t) +
            ∑ k, A₁₁ (mk3 x t z) i k * gz (mk2 x t) k j =
            ∑ k, gz (mk2 x t) i k * A₂₁ (mk3 x t z) k j at hdz
          linarith
        have hdx' : d2 0 (fun q => hx_g q i j) (mk2 t z) =
            (∑ k, hx_g (mk2 t z) i k * A₂₁ (mk3 x t z) k j) -
              (∑ k, A₁₁ (mk3 x t z) i k * hx_g (mk2 t z) k j) := by
          change d2 0 (fun q => hx_g q i j) (mk2 t z) +
            ∑ k, A₁₁ (mk3 x t z) i k * hx_g (mk2 t z) k j =
            ∑ k, hx_g (mk2 t z) i k * A₂₁ (mk3 x t z) k j at hdx
          linarith
        rw [hdz', hdx']
        simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hd_op := matToOp_hasDerivAt_of_entries (f := D)
        (f' := fun s => -A₁₁ (mk3 x s z) * D s + D s * A₂₁ (mk3 x s z)) hent
      rw [matToOp_add, matToOp_mul, matToOp_neg, matToOp_mul] at hd_op
      exact hd_op
    have hD_init : matToOp (D (-L / 2)) = 0 := by
      have h1 : gz (mk2 x (-L / 2)) = 1 := (hsz.2.2.1 x).2
      have h2 : hx_g (mk2 (-L / 2) z) = 1 := (hsx.2.1 z).2
      simp only [D, h1, h2, sub_self, matToOp_zero]
    have hzero := twoSidedLinearODE_eq_zero (a := -L / 2) (b := L / 2) (t₀ := -L / 2)
      ⟨le_rfl, by linarith⟩ hML_c hMR_c hD_c hD_hd hD_init y hy
    have hDy : D y = 0 := matToOp_injective (by rwa [matToOp_zero])
    exact sub_eq_zero.mp hDy
  -- Assemble all 4 conclusions of `naSmooth_3D_cube_gaugeEquiv`:
  refine ⟨hglue, fun y z _ hz => ?_, fun x z _ hz => ?_, fun x y hx hy => ?_,
    fun x y z hx hy hz => ?_⟩
  · exact (hslice_z z hz).2.1 y
  · exact (hslice_z z hz).2.2.1 x
  · constructor
    · rw [hglue x y (L / 2) hx hy ⟨by linarith, le_rfl⟩]
      exact ((hslice_x x hx).2.2.1 y).1
    · rw [hglue x y (-L / 2) hx hy ⟨le_rfl, by linarith⟩]
      exact ((hslice_x x hx).2.2.1 y).2
  · have hsz := hslice_z z hz
    have hsx := hslice_x x hx
    have hline_x : HasDerivAt (fun t : ℝ => mk2 t y) (e2 0) x := by
      have heq : (fun t : ℝ => mk2 t y) = fun t => t • e2 0 + y • e2 1 :=
        funext fun t => mk2_eq_lin' t y
      rw [heq]; simpa using ((hasDerivAt_id x).smul_const (e2 0)).add_const (y • e2 1)
    have hline_y : HasDerivAt (fun t : ℝ => mk2 x t) (e2 1) y := by
      have heq : (fun t : ℝ => mk2 x t) = fun t => t • e2 1 + x • e2 0 :=
        funext fun t => by rw [mk2_eq_lin']; abel
      rw [heq]; simpa using ((hasDerivAt_id y).smul_const (e2 1)).add_const (x • e2 0)
    have hline_z : HasDerivAt (fun t : ℝ => mk2 y t) (e2 1) z := by
      have heq : (fun t : ℝ => mk2 y t) = fun t => t • e2 1 + y • e2 0 :=
        funext fun t => by rw [mk2_eq_lin']; abel
      rw [heq]; simpa using ((hasDerivAt_id z).smul_const (e2 1)).add_const (y • e2 0)
    have hdx_eq : Matrix.of (fun i j => deriv (fun t => g (mk3 t y z) i j) x) =
        Matrix.of (fun i j => d2 0 (fun q => (1 + Uz z (mk3 (q 0) (q 1) 0)) i j) (mk2 x y)) := by
      ext i j
      have hd : HasDerivAt (fun t => g (mk3 t y z) i j)
          (d2 0 (fun q => (1 + Uz z (mk3 (q 0) (q 1) 0)) i j) (mk2 x y)) x := by
        have h := ((hsz.1 i j).differentiable (by norm_num) (mk2 x y)).hasFDerivAt.comp_hasDerivAt
          x hline_x
        have hfun : (fun t => g (mk3 t y z) i j) =
            (fun q => (1 + Uz z (mk3 (q 0) (q 1) 0)) i j) ∘ (fun t => mk2 t y) := rfl
        rw [hfun]; exact h
      exact hd.deriv
    have hdy_eq : Matrix.of (fun i j => deriv (fun t => g (mk3 x t z) i j) y) =
        Matrix.of (fun i j => d2 1 (fun q => (1 + Uz z (mk3 (q 0) (q 1) 0)) i j) (mk2 x y)) := by
      ext i j
      have hd : HasDerivAt (fun t => g (mk3 x t z) i j)
          (d2 1 (fun q => (1 + Uz z (mk3 (q 0) (q 1) 0)) i j) (mk2 x y)) y := by
        have h := ((hsz.1 i j).differentiable (by norm_num) (mk2 x y)).hasFDerivAt.comp_hasDerivAt
          y hline_y
        have hfun : (fun t => g (mk3 x t z) i j) =
            (fun q => (1 + Uz z (mk3 (q 0) (q 1) 0)) i j) ∘ (fun t => mk2 x t) := rfl
        rw [hfun]; exact h
      exact hd.deriv
    have hdz_eq : Matrix.of (fun i j => derivWithin (fun t => g (mk3 x y t) i j)
          (Set.Icc (-L / 2) (L / 2)) z) =
        Matrix.of (fun i j => d2 1 (fun q => (1 + Vx x (mk3 (q 0) (q 1) 0)) i j) (mk2 y z)) := by
      ext i j
      have hagree : Set.EqOn (fun t : ℝ => g (mk3 x y t) i j)
          (fun t : ℝ => (1 + Vx x (mk3 y t 0)) i j) (Set.Icc (-L / 2) (L / 2)) :=
        fun t ht => congrFun (congrFun (hglue x y t hx hy ht) i) j
      have hd : HasDerivWithinAt (fun t : ℝ => (1 + Vx x (mk3 y t 0)) i j)
          (d2 1 (fun q => (1 + Vx x (mk3 (q 0) (q 1) 0)) i j) (mk2 y z))
          (Set.Icc (-L / 2) (L / 2)) z := by
        have h1 : HasDerivAt (fun t : ℝ => (1 + Vx x (mk3 y t 0)) i j)
            (d2 1 (fun q => (1 + Vx x (mk3 (q 0) (q 1) 0)) i j) (mk2 y z)) z := by
          have h := ((hsx.1 i j).differentiable (by norm_num) (mk2 y z)).hasFDerivAt.comp_hasDerivAt
            z hline_z
          have hfun : (fun t : ℝ => (1 + Vx x (mk3 y t 0)) i j) =
              (fun q => (1 + Vx x (mk3 (q 0) (q 1) 0)) i j) ∘ (fun t => mk2 y t) := rfl
          rw [hfun]; exact h
        exact h1.hasDerivWithinAt
      have hd_g : HasDerivWithinAt (fun t : ℝ => g (mk3 x y t) i j)
          (d2 1 (fun q => (1 + Vx x (mk3 (q 0) (q 1) 0)) i j) (mk2 y z))
          (Set.Icc (-L / 2) (L / 2)) z :=
        hd.congr hagree (hagree hz)
      exact hd_g.derivWithin (uniqueDiffOn_Icc (by linarith) z hz)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdx_eq]; exact (hsz.2.2.2 x y hx hy).1
    · rw [hdy_eq]; exact (hsz.2.2.2 x y hx hy).2.1
    · rw [hdz_eq, hglue x y z hx hy hz]; exact (hsx.2.2.2 y z hy hz).2.1
    · exact (hsz.2.2.2 x y hx hy).2.2

end SmoothGaugeEquiv

end MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D
