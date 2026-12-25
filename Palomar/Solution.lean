/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.NonAbelianCurvedScatteringRigidity3D

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace CurvedNonAbelianScatteringRigidity3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace NNReal

abbrev R2 := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev MatR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)
def frobSq {m : ℕ} (M : MatR m) : ℝ := ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2

noncomputable def hypConfFactor (ε : ℝ) (q : R2) : ℝ :=
  ε * Real.log (1 + (q 0) ^ 2 + (q 1) ^ 2)

noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)

noncomputable def matConnEval2D {m : ℕ} (μ : R2 → ℝ) (A₀ A₁ Φ : R2 → MatR m) (p : R3) : MatR m :=
  Real.exp (-μ (xy2 p)) • (Real.cos (p 2) • A₀ (xy2 p) + Real.sin (p 2) • A₁ (xy2 p)) + Φ (xy2 p)

noncomputable def naSmoothMeffSq (M_μ M_A M_Φ : ℝ) : ℝ :=
  8 * ((2 * Real.pi) ^ 2 + 2) * M_μ ^ 2 * M_A ^ 2 + 16 * M_Φ ^ 2

noncomputable def geodesicVecField (μ : R2 → ℝ) (p : R3) : R3 :=
  mk3
    (Real.exp (-μ (xy2 p)) * Real.cos (p 2))
    (Real.exp (-μ (xy2 p)) * Real.sin (p 2))
    (Real.exp (-μ (xy2 p)) * (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)))

noncomputable def odeFlowEps (W : R3 → R3) (t : ℝ) (p : R3) : R3 :=
  Classical.epsilon (fun γ : ℝ → R3 => γ 0 = p ∧ ∀ s, HasDerivAt γ (W (γ s)) s) t

def HasEqualNAScatteringDataEps {m : ℕ} (L T : ℝ) (μ : R2 → ℝ)
    (A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m) : Prop :=
  ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
    ∀ Y : ℝ → MatR m,
      (∀ i j, Continuous (fun t => Y t i j)) →
      (∀ t i j, HasDerivAt (fun s => Y s i j)
        ((-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (odeFlowEps (geodesicVecField μ) t p)) * Y t +
          Y t * matConnEval2D μ A₂₀ A₂₁ Φ₂ (odeFlowEps (geodesicVecField μ) t p)) i j) t) →
      Y (-T) = 1 → Y T = 1

def so3Gen0 : MatR 3 := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
def so3Gen1 : MatR 3 := !![0, 0, 0; 0, 0, 1; 0, -1, 0]

section Bridge

private lemma geoFlowEps_eq {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ))
    (t : ℝ) (p : R3) :
    odeFlowEps (geodesicVecField μ) t p =
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicFlow2D hM hK t p := by
  have hex : ∃ γ : ℝ → R3, γ 0 = p ∧ ∀ s, HasDerivAt γ (geodesicVecField μ (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicFlow2D hM hK s p,
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_zero hM hK p,
      fun s => MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_hasDerivAt hM hK p s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_unique hM hK hspec.1 hspec.2 t

private lemma toExtScat {m : ℕ} {L T : ℝ} {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ))
    {A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m}
    (h : HasEqualNAScatteringDataEps L T μ A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂) :
    MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D.HasEqualNAScatteringData
      L T hM hK A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ := by
  intro p hp0 hp1 Y hYc hYd hYm
  exact h p hp0 hp1 Y hYc (fun t i j => by
    have hfl := geoFlowEps_eq hM hK t p
    have hd := hYd t i j
    rw [← hfl] at hd
    exact hd) hYm

end Bridge

theorem naScattering_curved_2d_zero_hyp {m : ℕ} {ε L M_A M_Φ : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hL : 0 < L) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall :
      (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) ^ 2 *
        naSmoothMeffSq 1 M_A M_Φ < 1)
    {A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m}
    (hA₁₀ : ∀ i j, ContDiff ℝ 3 (fun q => A₁₀ q i j)) (hA₁₁ : ∀ i j, ContDiff ℝ 3 (fun q => A₁₁ q i j))
    (hΦ₁ : ∀ i j, ContDiff ℝ 3 (fun q => Φ₁ q i j)) (hA₂₀ : ∀ i j, ContDiff ℝ 3 (fun q => A₂₀ q i j))
    (hA₂₁ : ∀ i j, ContDiff ℝ 3 (fun q => A₂₁ q i j)) (hΦ₂ : ∀ i j, ContDiff ℝ 3 (fun q => Φ₂ q i j))
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) →
      A₁₀ q = 0 ∧ A₁₁ q = 0 ∧ Φ₁ q = 0 ∧ A₂₀ q = 0 ∧ A₂₁ q = 0 ∧ Φ₂ q = 0)
    (hA₁_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) →
      frobSq (A₁₀ (mk2 x y)) + frobSq (A₁₁ (mk2 x y)) ≤ M_A ^ 2)
    (hA₂_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) →
      frobSq (A₂₀ (mk2 x y)) + frobSq (A₂₁ (mk2 x y)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → frobSq (Φ₁ (mk2 x y)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → frobSq (Φ₂ (mk2 x y)) ≤ M_Φ ^ 2)
    (hscat : HasEqualNAScatteringDataEps L
      (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1)
      (hypConfFactor ε) A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂) :
    ∃ g : R2 → MatR m,
      (∀ i j : Fin m, ContDiff ℝ 3 (fun q : R2 => g q i j)) ∧
      (∀ y : ℝ, g (mk2 (L / 2) y) = 1 ∧ g (mk2 (-L / 2) y) = 1) ∧
      (∀ x : ℝ, g (mk2 x (L / 2)) = 1 ∧ g (mk2 x (-L / 2)) = 1) ∧
      (∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) →
        Matrix.of (fun i j => d2 0 (fun q => g q i j) (mk2 x y)) + A₁₀ (mk2 x y) * g (mk2 x y) =
          g (mk2 x y) * A₂₀ (mk2 x y) ∧
        Matrix.of (fun i j => d2 1 (fun q => g q i j) (mk2 x y)) + A₁₁ (mk2 x y) * g (mk2 x y) =
          g (mk2 x y) * A₂₁ (mk2 x y) ∧
        Φ₁ (mk2 x y) * g (mk2 x y) = g (mk2 x y) * Φ₂ (mk2 x y)) := by
  obtain ⟨M₀, K₀, hM₀, hK₀, _, _, _, _⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.hypConfFactor_satisfies_flow_hypotheses
      hε hε_le hL
  exact MathlibExt.Analysis.Scattering.NonAbelianCurvedScatteringRigidity3D.naScattering_curved_2D_gaugeEquiv_zeroHyp
    hε hε_le hL hMA hMΦ hsmall hM₀ hK₀ hA₁₀ hA₁₁ hΦ₁ hA₂₀ hA₂₁ hΦ₂ hsupp
    hA₁_bd hA₂_bd hΦ₁_bd hΦ₂_bd (toExtScat hM₀ hK₀ hscat)

theorem naScattering_curved_3d_cube_zero_hyp {m : ℕ} {ε L M_A M_Φ : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hL : 0 < L) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall :
      (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) ^ 2 *
        naSmoothMeffSq 1 M_A M_Φ < 1)
    {A₁₀ A₁₁ A₁₂ Φ₁ A₂₀ A₂₁ A₂₂ Φ₂ : R3 → MatR m}
    (hA₁₀ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₀ p i j)) (hA₁₁ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₁ p i j))
    (hA₁₂ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₂ p i j)) (hΦ₁ : ∀ i j, ContDiff ℝ 3 (fun p => Φ₁ p i j))
    (hA₂₀ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₀ p i j)) (hA₂₁ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₁ p i j))
    (hA₂₂ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₂ p i j)) (hΦ₂ : ∀ i j, ContDiff ℝ 3 (fun p => Φ₂ p i j))
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) →
      A₁₀ p = 0 ∧ A₁₁ p = 0 ∧ A₁₂ p = 0 ∧ Φ₁ p = 0 ∧ A₂₀ p = 0 ∧ A₂₁ p = 0 ∧ A₂₂ p = 0 ∧ Φ₂ p = 0)
    (hA₁_xy : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
      frobSq (A₁₀ (mk3 x y z)) + frobSq (A₁₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_xy : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
      frobSq (A₂₀ (mk3 x y z)) + frobSq (A₂₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₁_yz : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
      frobSq (A₁₁ (mk3 x y z)) + frobSq (A₁₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_yz : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
      frobSq (A₂₁ (mk3 x y z)) + frobSq (A₂₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
      frobSq (Φ₁ (mk3 x y z)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
      frobSq (Φ₂ (mk3 x y z)) ≤ M_Φ ^ 2)
    (hscat_z : ∀ z ∈ Icc (-L / 2) (L / 2),
      HasEqualNAScatteringDataEps L
        (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) (hypConfFactor ε)
        (fun q => A₁₀ (mk3 (q 0) (q 1) z)) (fun q => A₁₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₁ (mk3 (q 0) (q 1) z))
        (fun q => A₂₀ (mk3 (q 0) (q 1) z)) (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)))
    (hscat_x : ∀ x ∈ Icc (-L / 2) (L / 2),
      HasEqualNAScatteringDataEps L
        (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) (hypConfFactor ε)
        (fun q => A₁₁ (mk3 x (q 0) (q 1))) (fun q => A₁₂ (mk3 x (q 0) (q 1))) (fun q => Φ₁ (mk3 x (q 0) (q 1)))
        (fun q => A₂₁ (mk3 x (q 0) (q 1))) (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1)))) :
    ∃ g : R3 → MatR m,
      (∀ y z : ℝ, y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
        g (mk3 (L / 2) y z) = 1 ∧ g (mk3 (-L / 2) y z) = 1) ∧
      (∀ x z : ℝ, x ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
        g (mk3 x (L / 2) z) = 1 ∧ g (mk3 x (-L / 2) z) = 1) ∧
      (∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) →
        g (mk3 x y (L / 2)) = 1 ∧ g (mk3 x y (-L / 2)) = 1) ∧
      (∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
        Matrix.of (fun i j => deriv (fun t => g (mk3 t y z) i j) x) +
          A₁₀ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₀ (mk3 x y z) ∧
        Matrix.of (fun i j => deriv (fun t => g (mk3 x t z) i j) y) +
          A₁₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₁ (mk3 x y z) ∧
        Matrix.of (fun i j => derivWithin (fun t => g (mk3 x y t) i j) (Icc (-L / 2) (L / 2)) z) +
          A₁₂ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₂ (mk3 x y z) ∧
        Φ₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * Φ₂ (mk3 x y z)) := by
  obtain ⟨M₀, K₀, hM₀, hK₀, _, _, _, _⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.hypConfFactor_satisfies_flow_hypotheses
      hε hε_le hL
  exact MathlibExt.Analysis.Scattering.NonAbelianCurvedScatteringRigidity3D.naScattering_curved_3D_cube_gaugeEquiv_zeroHyp
    hε hε_le hL hMA hMΦ hsmall hM₀ hK₀ hA₁₀ hA₁₁ hA₁₂ hΦ₁ hA₂₀ hA₂₁ hA₂₂ hΦ₂ hsupp
    hA₁_xy hA₂_xy hA₁_yz hA₂_yz hΦ₁_bd hΦ₂_bd
    (fun z hz => toExtScat hM₀ hK₀ (hscat_z z hz))
    (fun x hx => toExtScat hM₀ hK₀ (hscat_x x hx))

theorem naScattering_orthogonal_preservation_3d {m : ℕ} {L : ℝ} (hL : 0 < L)
    {A₁₀ A₂₀ g : R3 → MatR m}
    (hA₁_skew : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
      (A₁₀ (mk3 x y z)).transpose = -A₁₀ (mk3 x y z))
    (hA₂_skew : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
      (A₂₀ (mk3 x y z)).transpose = -A₂₀ (mk3 x y z))
    (hg : ∀ z ∈ Icc (-L / 2) (L / 2), ∀ i j, ContDiff ℝ 1 (fun q : R2 => g (mk3 (q 0) (q 1) z) i j))
    (hg_bdry : ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2), g (mk3 (-L / 2) y z) = 1)
    (hint0 : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
      Matrix.of (fun i j => d2 0 (fun q => g (mk3 (q 0) (q 1) z) i j) (mk2 x y)) +
        A₁₀ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₀ (mk3 x y z)) :
    ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
      (g (mk3 x y z)).transpose * g (mk3 x y z) = 1 ∧ g (mk3 x y z) * (g (mk3 x y z)).transpose = 1 :=
  MathlibExt.Analysis.Scattering.NonAbelianCurvedScatteringRigidity3D.naScattering_orthogonal_preservation_3D
    hL hA₁_skew hA₂_skew hg hg_bdry hint0

theorem concrete_curved_nonabelian_so3_witness_3d :
    let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
    let ψ : R3 → ℝ := fun p => b (p 0) * b (p 1) * b (p 2)
    let A₀ : R3 → MatR 3 := fun p => ((1 / 1000 : ℝ) * ψ p) • so3Gen0
    let A₁ : R3 → MatR 3 := fun p => ((1 / 1000 : ℝ) * ψ p) • so3Gen1
    (A₀ (mk3 0 0 0) * A₁ (mk3 0 0 0) - A₁ (mk3 0 0 0) * A₀ (mk3 0 0 0) ≠ 0) ∧
    (∀ p : R3, (A₀ p).transpose = -A₀ p ∧ (A₁ p).transpose = -A₁ p) ∧
    (∀ x ∈ Icc (-(1 : ℝ) / 2) ((1 : ℝ) / 2), ∀ y ∈ Icc (-(1 : ℝ) / 2) ((1 : ℝ) / 2),
      gaussCurv2D (hypConfFactor (1 / 4)) (mk2 x y) < 0) ∧
    ((Real.sqrt (16 * (1 : ℝ) ^ 2 * Real.exp (2 * (1 / 4 : ℝ) * Real.log (1 + 2 * (1 : ℝ) ^ 2)))
        + 1) ^ 2 * naSmoothMeffSq 1 (1 / 500) 0 < 1) ∧
    (∀ p : R3, ¬ (|p 0| < (1 : ℝ) / 2 ∧ |p 1| < (1 : ℝ) / 2 ∧ |p 2| < (1 : ℝ) / 2) →
      A₀ p = 0 ∧ A₁ p = 0) ∧
    (∀ x y z : ℝ, frobSq (A₀ (mk3 x y z)) + frobSq (A₁ (mk3 x y z)) ≤ (1 / 500 : ℝ) ^ 2) ∧
    (∀ i j : Fin 3, ContDiff ℝ 3 (fun p => A₀ p i j) ∧ ContDiff ℝ 3 (fun p => A₁ p i j)) := by
  have hw := MathlibExt.Analysis.Scattering.NonAbelianCurvedScatteringRigidity3D.concrete_curved_nonabelian_scattering_witness_3D
  obtain ⟨_, _, _, _, _, hKcurv, _, _⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.hypConfFactor_satisfies_flow_hypotheses
      (by norm_num : (0 : ℝ) < 1 / 4) le_rfl zero_lt_one
  exact ⟨hw.1, hw.2.1, hKcurv, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2⟩

end CurvedNonAbelianScatteringRigidity3DChallenge
end
