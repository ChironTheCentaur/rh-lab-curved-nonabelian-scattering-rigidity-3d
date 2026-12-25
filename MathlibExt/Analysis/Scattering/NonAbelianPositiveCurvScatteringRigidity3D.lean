/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonAbelianCurvedScatteringRigidity3D

/-!
# NAX3D Rung 6: Positive-Curvature 3D Non-Abelian Scattering Rigidity (`K_g ≤ κ`, `κ T² < 1`)

This module breaks the non-positive Gaussian curvature barrier (`K_g ≤ 0`) for 2D & 3D curved
non-Abelian scattering rigidity (`GL(m, ℝ)` / `SO(m)` connections and Higgs fields on curved
conformal geometry `(Q_L, e^{2μ} I₂)`):

1. **Positive-Curvature Matrix Pestov Energy Inequality (`naSmooth_posCurv_2D_energy_ineq`):**
   For ANY `C³` conformal metric `μ` with upper curvature bound `K_g ≤ κ` (`κ ≥ 0`), exact
   degree-≤1 angular cancellation yields
   `‖X_μ (V U)‖_F² ≤ (naSmoothMeffSq M_μ M_A M_Φ + κ) * ‖V U‖_F²`.
2. **Positive-Curvature 2D & 3D Smooth Gauge Equivalence (`naSmooth_posCurv_2D_gaugeEquiv`,
   `naSmooth_posCurv_3D_cube_gaugeEquiv`) & Zero-Hypothesis Flow Scattering Rigidity
   (`naScattering_posCurv_2D_gaugeEquiv_zeroHyp`,
    `naScattering_posCurv_3D_cube_gaugeEquiv_zeroHyp`):**
   Combining Rung 4's geodesic-flow transport passage and Rung 5's curved geodesic Poincaré bound
   (`C_P = T²`), equal parallel-transport scattering data forces smooth `C³` boundary-fixing gauge
   equivalence whenever `T² * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1` (requiring ONLY `κ T² < 1`,
   permitting strictly positive Gaussian curvature `K_g > 0`!).
3. **Explicit Strictly Positive-Curvature Bump Metric & Non-Abelian `SO(3)` Witness:**
   For `posBumpConfFactor(x, y) = (1/1000) log(1 + r²) + (1/50000) / (1 + 100 r²)²` on `Q₁`:
   - `K_g(0, 0) > 1 / 100 > 0` (strictly positive Gaussian curvature at the origin!),
   - `K_g(q) ≤ 2 / 125` globally on `ℝ²`,
   - strict geodesic convexity on `Q₁` and uniform escape time `T = 3` (`κ T² = 18 / 125 < 1`),
   - explicit non-commuting `𝔰𝔬(3)` matrix connections satisfying every hypothesis of
     `naScattering_posCurv_3D_cube_gaugeEquiv_zeroHyp`
     (`concrete_posCurv_nonabelian_scattering_witness_3D`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal
open MathlibExt.Analysis.ODE.LinearMatrixODE
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D
open MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D
open MathlibExt.Analysis.Scattering.NonAbelianCurvedScatteringRigidity3D

namespace MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D

/-! ## Section 1: Positive-Curvature Matrix Pestov Energy & 2D/3D Gauge Equivalence -/

section PositiveCurvNonAbelianPestov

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

private lemma posCurv_box3_integral_mono {L : ℝ} (hL : 0 < L) {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.1.2 q.2))
    (hG : Continuous (fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.1.2 q.2))
    (hFG : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, F x y θ ≤ G x y θ) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, F x y θ) ≤
    ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, G x y θ := by
  have hFy : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, F p.1 p.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF (-Real.pi) Real.pi
  have hGy : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, G p.1 p.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG (-Real.pi) Real.pi
  have hFx : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2),
      ∫ θ in (-Real.pi)..Real.pi, F x y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFy (-L / 2) (L / 2)
  have hGx : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2),
      ∫ θ in (-Real.pi)..Real.pi, G x y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGy (-L / 2) (L / 2)
  refine intervalIntegral.integral_mono_on (by linarith) (hFx.intervalIntegrable _ _)
    (hGx.intervalIntegrable _ _) fun x hx => ?_
  refine intervalIntegral.integral_mono_on (by linarith)
    ((hFy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hGy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) fun y hy => ?_
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((hF.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _)
    ((hG.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _)
    fun θ hθ => hFG x hx y hy θ hθ

/-- **Positive-Curvature Matrix Pestov Energy Inequality (`K_g ≤ κ`):**
breaks the `K_g ≤ 0` barrier in 2D by absorbing the positive curvature term into
`(naSmoothMeffSq M_μ M_A M_Φ + κ) * ‖V U‖_F²`. -/
theorem naSmooth_posCurv_2D_energy_ineq {m : ℕ} {L M_μ M_A M_Φ κ : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (_hMA : 0 ≤ M_A) (_hMΦ : 0 ≤ M_Φ)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      gaussCurv2D μ (mk2 x y) ≤ κ)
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
      (naSmoothMeffSq M_μ M_A M_Φ + κ) * matSmNormSq L μ (matVfV U) := by
  have hpestov := matPestov_identity_2D L hμ hU hadm
  -- Step 1: Curvature bound `matSmWeightedSq L μ (K ∘ xy2) (matVfV U) ≤ κ * ‖V U‖_F²`:
  have hcurv_le : matSmWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (matVfV U) ≤
      κ * matSmNormSq L μ (matVfV U) := by
    unfold matSmWeightedSq matSmNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold smWeightedSq smNormSq smInner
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
      exact (Real.continuous_exp.comp (continuous_const.mul hμc)).neg.mul (h00.add h11)
    have hμc : Continuous μ := hμ.continuous
    have hF_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        gaussCurv2D μ (xy2 (mk3 q.1.1 q.1.2 q.2)) * matVfV U (mk3 q.1.1 q.1.2 q.2) i j *
          matVfV U (mk3 q.1.1 q.1.2 q.2) i j * Real.exp (2 * μ (mk2 q.1.1 q.1.2))) := by
      have hmk3 : Continuous (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) :=
        continuous_mk3_prod'.comp
          (((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)).prodMk
            continuous_snd)
      have hmk2 : Continuous (fun q : (ℝ × ℝ) × ℝ => mk2 q.1.1 q.1.2) :=
        continuous_mk2_prod'.comp continuous_fst
      have hV' : Continuous (fun q : (ℝ × ℝ) × ℝ => matVfV U (mk3 q.1.1 q.1.2 q.2) i j) :=
        hVcont.comp hmk3
      exact (((hKcont.comp (contDiff_xy2.continuous.comp hmk3)).mul hV').mul hV').mul
        (Real.continuous_exp.comp (continuous_const.mul (hμc.comp hmk2)))
    have hG_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        κ * (matVfV U (mk3 q.1.1 q.1.2 q.2) i j * matVfV U (mk3 q.1.1 q.1.2 q.2) i j *
          Real.exp (2 * μ (mk2 q.1.1 q.1.2)))) := by
      have hmk3 : Continuous (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) :=
        continuous_mk3_prod'.comp
          (((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)).prodMk
            continuous_snd)
      have hmk2 : Continuous (fun q : (ℝ × ℝ) × ℝ => mk2 q.1.1 q.1.2) :=
        continuous_mk2_prod'.comp continuous_fst
      have hV' : Continuous (fun q : (ℝ × ℝ) × ℝ => matVfV U (mk3 q.1.1 q.1.2 q.2) i j) :=
        hVcont.comp hmk3
      exact continuous_const.mul ((hV'.mul hV').mul
        (Real.continuous_exp.comp (continuous_const.mul (hμc.comp hmk2))))
    simp_rw [← intervalIntegral.integral_const_mul]
    refine posCurv_box3_integral_mono hL
      (F := fun x y θ => gaussCurv2D μ (xy2 (mk3 x y θ)) * matVfV U (mk3 x y θ) i j *
        matVfV U (mk3 x y θ) i j * Real.exp (2 * μ (mk2 x y)))
      (G := fun x y θ => κ * (matVfV U (mk3 x y θ) i j * matVfV U (mk3 x y θ) i j *
        Real.exp (2 * μ (mk2 x y))))
      hF_c hG_c fun x hx y hy θ _ => ?_
    have hxy : xy2 (mk3 x y θ) = mk2 x y := by ext k; fin_cases k <;> rfl
    rw [hxy]
    have hKxy := hK x y hx hy
    have hnn : 0 ≤ matVfV U (mk3 x y θ) i j * matVfV U (mk3 x y θ) i j *
        Real.exp (2 * μ (mk2 x y)) :=
      mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right hKxy hnn
    linarith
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
    have h1x : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), Real.exp (2 * μ (mk2 x y)) *
        ∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi,
          (matVfV (matVfX μ U) (mk3 x y θ) i j) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        h1c (-L / 2) (L / 2)
    have h2x : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), Real.exp (2 * μ (mk2 x y)) *
        ∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi,
          (matVfX μ U (mk3 x y θ) i j) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        h2c (-L / 2) (L / 2)
    have h3x : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), Real.exp (2 * μ (mk2 x y)) *
        ∑ i : Fin m, ∑ j : Fin m, ∫ θ in (-Real.pi)..Real.pi,
          (matVfV U (mk3 x y θ) i j) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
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

/-- **Positive-Curvature 2D Smooth Non-Abelian Gauge Equivalence (`K_g ≤ κ`):**
whenever `C_P * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1`, any `C³` Pestov-admissible
transport solution `U` is fibre-independent and yields a `C³` boundary-fixing gauge `g`. -/
theorem naSmooth_posCurv_2D_gaugeEquiv {m : ℕ} {L M_μ M_A M_Φ C_P κ : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : C_P * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      gaussCurv2D μ (mk2 x y) ≤ κ)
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
  have henergy := naSmooth_posCurv_2D_energy_ineq hL hMμ hMA hMΦ hμ hK hμ_bd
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

/-- **Positive-Curvature 3D Cube Smooth Non-Abelian Gauge Equivalence (`K_g ≤ κ`):**
lifts positive-curvature 2D slice rigidity across all horizontal `z`- and vertical `x`-slices
with exact 3D gluing on `[-L/2, L/2]³`. -/
theorem naSmooth_posCurv_3D_cube_gaugeEquiv {m : ℕ} {L M_μ M_A M_Φ C_P κ : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : C_P * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1)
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
      gaussCurv2D (μz z) (mk2 x y) ≤ κ)
    (hKx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y z : ℝ,
      y ∈ Set.Icc (-L / 2) (L / 2) → z ∈ Set.Icc (-L / 2) (L / 2) →
      gaussCurv2D (νx x) (mk2 y z) ≤ κ)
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
    naSmooth_posCurv_2D_gaugeEquiv hL hMμ hMA hMΦ hsmall (hμz z hz) (hKz z hz) (hμz_bd z hz)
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
    naSmooth_posCurv_2D_gaugeEquiv hL hMμ hMA hMΦ hsmall (hνx x hx) (hKx x hx) (hνx_bd x hx)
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

end PositiveCurvNonAbelianPestov

/-! ## Section 2: Zero-Hypothesis Positive-Curvature 2D & 3D Flow Scattering Rigidity -/

section PositiveCurvFlowScatteringRigidity

/-- **Zero-Hypothesis 2D Positive-Curvature Non-Abelian Scattering Rigidity (`K_g ≤ κ`,
`κ T² < 1`):** for ANY `C³` conformal metric `μ` on `Q_L` with upper Gaussian curvature bound
`K_g ≤ κ`, strict geodesic square convexity, and uniform escape time `T` satisfying
`T² * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1`, equal non-Abelian parallel-transport scattering
data along the geodesic flow (`HasEqualNAScatteringData`) forces a smooth `C³` boundary-fixing
gauge `g` (`g|_{∂Q_L} = 1`) intertwining `(A₁₀, A₁₁, Φ₁)` and `(A₂₀, A₂₁, Φ₂)` everywhere on
`[-L/2, L/2]²` (zero `K_g ≤ 0` assumption, zero black-box transport or Poincaré hypotheses!). -/
theorem naScattering_posCurv_2D_gaugeEquiv_zeroHyp {m : ℕ} {L T M_μ M_A M_Φ κ : ℝ}
    (hL : 0 < L) (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : T ^ 2 * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      gaussCurv2D μ (mk2 x y) ≤ κ)
    (hμ_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      Real.exp (-μ (mk2 x y)) ≤ M_μ)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M)
    (hKlip : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hKlip)
    (hesc : HasUniformEscapeTime L T hM hKlip)
    {A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m}
    (hA₁₀ : ∀ i j, ContDiff ℝ 3 (fun q => A₁₀ q i j))
    (hA₁₁ : ∀ i j, ContDiff ℝ 3 (fun q => A₁₁ q i j))
    (hΦ₁ : ∀ i j, ContDiff ℝ 3 (fun q => Φ₁ q i j))
    (hA₂₀ : ∀ i j, ContDiff ℝ 3 (fun q => A₂₀ q i j))
    (hA₂₁ : ∀ i j, ContDiff ℝ 3 (fun q => A₂₁ q i j))
    (hΦ₂ : ∀ i j, ContDiff ℝ 3 (fun q => Φ₂ q i j))
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) →
      A₁₀ q = 0 ∧ A₁₁ q = 0 ∧ Φ₁ q = 0 ∧ A₂₀ q = 0 ∧ A₂₁ q = 0 ∧ Φ₂ q = 0)
    (hA₁_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₁₀ (mk2 x y)) + frobSq (A₁₁ (mk2 x y)) ≤ M_A ^ 2)
    (hA₂_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (A₂₀ (mk2 x y)) + frobSq (A₂₁ (mk2 x y)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (Φ₁ (mk2 x y)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      frobSq (Φ₂ (mk2 x y)) ≤ M_Φ ^ 2)
    (hscat : HasEqualNAScatteringData L T hM hKlip A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂) :
    ∃ g : R2 → MatR m,
      (∀ i j : Fin m, ContDiff ℝ 3 (fun q : R2 => g q i j)) ∧
      (∀ y : ℝ, g (mk2 (L / 2) y) = 1 ∧ g (mk2 (-L / 2) y) = 1) ∧
      (∀ x : ℝ, g (mk2 x (L / 2)) = 1 ∧ g (mk2 x (-L / 2)) = 1) ∧
      (∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
        Matrix.of (fun i j => d2 0 (fun q => g q i j) (mk2 x y)) + A₁₀ (mk2 x y) * g (mk2 x y) =
          g (mk2 x y) * A₂₀ (mk2 x y) ∧
        Matrix.of (fun i j => d2 1 (fun q => g q i j) (mk2 x y)) + A₁₁ (mk2 x y) * g (mk2 x y) =
          g (mk2 x y) * A₂₁ (mk2 x y) ∧
        Φ₁ (mk2 x y) * g (mk2 x y) = g (mk2 x y) * Φ₂ (mk2 x y)) := by
  obtain ⟨U, hU, hadm, hPDE⟩ := naFlow_transport_solution_of_equal_scattering_2D hL hMμ hMA hMΦ
    hμ hμ_bd hM hKlip hW_c3 hconv hesc hA₁₀ hA₁₁ hΦ₁ hA₂₀ hA₂₁ hΦ₂ hsupp
    hA₁_bd hA₂_bd hΦ₁_bd hΦ₂_bd hscat
  have hW_c1 : IsBoundedContDiff 1 (geodesicVecField μ) :=
    ⟨hW_c3.1.of_le (by norm_num), fun k hk => hW_c3.2 k (by omega)⟩
  have hPoinc : ∀ v : R3 → ℝ, ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L μ v ≤ T ^ 2 * smNormSq L μ (vfX μ v) := fun v hv hadm_v =>
    curved_geodesic_poincare_2D hL (hμ.of_le (by norm_num)) hM hKlip hW_c1 hesc hv hadm_v
  exact ⟨fun q => 1 + U (mk3 (q 0) (q 1) 0),
    naSmooth_posCurv_2D_gaugeEquiv hL hMμ hMA hMΦ hsmall hμ hK hμ_bd hPoinc
      (fun i j => (hA₁₀ i j).continuous) (fun i j => (hA₁₁ i j).continuous)
      (fun i j => (hΦ₁ i j).continuous) (fun i j => (hA₂₀ i j).continuous)
      (fun i j => (hA₂₁ i j).continuous) (fun i j => (hΦ₂ i j).continuous)
      hA₁_bd hA₂_bd hΦ₁_bd hΦ₂_bd hU hadm hPDE⟩

/-- **Zero-Hypothesis 3D Cube Positive-Curvature Non-Abelian Scattering Rigidity (`K_g ≤ κ`,
`κ T² < 1`):** for ANY `C³` conformal slice metric `μ` with `K_g ≤ κ`, strict geodesic square
convexity, and uniform escape time `T` satisfying `T² * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1`,
equal non-Abelian parallel-transport scattering data on all horizontal `z`-slices and vertical
`x`-slices forces a smooth boundary-fixing 3D gauge `g` (`g|_{∂Q_L³} = 1`) intertwining all
three connection components `(A₀, A₁, A₂)` and Higgs fields `Φ` across `[-L/2, L/2]³`! -/
theorem naScattering_posCurv_3D_cube_gaugeEquiv_zeroHyp {m : ℕ} {L T M_μ M_A M_Φ κ : ℝ}
    (hL : 0 < L) (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : T ^ 2 * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      gaussCurv2D μ (mk2 x y) ≤ κ)
    (hμ_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      Real.exp (-μ (mk2 x y)) ≤ M_μ)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M)
    (hKlip : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hKlip)
    (hesc : HasUniformEscapeTime L T hM hKlip)
    {A₁₀ A₁₁ A₁₂ Φ₁ A₂₀ A₂₁ A₂₂ Φ₂ : R3 → MatR m}
    (hA₁₀ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₀ p i j))
    (hA₁₁ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₁ p i j))
    (hA₁₂ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₂ p i j))
    (hΦ₁ : ∀ i j, ContDiff ℝ 3 (fun p => Φ₁ p i j))
    (hA₂₀ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₀ p i j))
    (hA₂₁ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₁ p i j))
    (hA₂₂ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₂ p i j))
    (hΦ₂ : ∀ i j, ContDiff ℝ 3 (fun p => Φ₂ p i j))
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) →
      A₁₀ p = 0 ∧ A₁₁ p = 0 ∧ A₁₂ p = 0 ∧ Φ₁ p = 0 ∧
      A₂₀ p = 0 ∧ A₂₁ p = 0 ∧ A₂₂ p = 0 ∧ Φ₂ p = 0)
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
    (hscat_z : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      HasEqualNAScatteringData L T hM hKlip
        (fun q => A₁₀ (mk3 (q 0) (q 1) z)) (fun q => A₁₁ (mk3 (q 0) (q 1) z))
        (fun q => Φ₁ (mk3 (q 0) (q 1) z))
        (fun q => A₂₀ (mk3 (q 0) (q 1) z)) (fun q => A₂₁ (mk3 (q 0) (q 1) z))
        (fun q => Φ₂ (mk3 (q 0) (q 1) z)))
    (hscat_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      HasEqualNAScatteringData L T hM hKlip
        (fun q => A₁₁ (mk3 x (q 0) (q 1))) (fun q => A₁₂ (mk3 x (q 0) (q 1)))
        (fun q => Φ₁ (mk3 x (q 0) (q 1)))
        (fun q => A₂₁ (mk3 x (q 0) (q 1))) (fun q => A₂₂ (mk3 x (q 0) (q 1)))
        (fun q => Φ₂ (mk3 x (q 0) (q 1)))) :
    ∃ g : R3 → MatR m,
      (∀ y z : ℝ, y ∈ Set.Icc (-L / 2) (L / 2) → z ∈ Set.Icc (-L / 2) (L / 2) →
        g (mk3 (L / 2) y z) = 1 ∧ g (mk3 (-L / 2) y z) = 1) ∧
      (∀ x z : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → z ∈ Set.Icc (-L / 2) (L / 2) →
        g (mk3 x (L / 2) z) = 1 ∧ g (mk3 x (-L / 2) z) = 1) ∧
      (∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
        g (mk3 x y (L / 2)) = 1 ∧ g (mk3 x y (-L / 2)) = 1) ∧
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
  have hW_c1 : IsBoundedContDiff 1 (geodesicVecField μ) :=
    ⟨hW_c3.1.of_le (by norm_num), fun k hk => hW_c3.2 k (by omega)⟩
  have hlinZ : ∀ z : ℝ, ContDiff ℝ 3 (fun q : R2 => mk3 (q 0) (q 1) z) := fun z => by
    have heq : (fun q : R2 => mk3 (q 0) (q 1) z) = fun q => q 0 • b3 0 + q 1 • b3 1 + z • b3 2 :=
      funext fun q => by ext j; fin_cases j <;> simp [mk3, b3]
    rw [heq]
    exact ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
        contDiff_const).of_le le_top
  have hlinX : ∀ x : ℝ, ContDiff ℝ 3 (fun q : R2 => mk3 x (q 0) (q 1)) := fun x => by
    have heq : (fun q : R2 => mk3 x (q 0) (q 1)) = fun q => x • b3 0 + q 0 • b3 1 + q 1 • b3 2 :=
      funext fun q => by ext j; fin_cases j <;> simp [mk3, b3]
    rw [heq]
    exact ((contDiff_const.add
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).of_le le_top
  have hex_z : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∃ U : R3 → MatR m,
      (∀ i j : Fin m, ContDiff ℝ 3 (fun p => U p i j)) ∧
      IsMatPestovAdmissible L U ∧
      ∀ p : R3, matVfX μ U p =
        -(matConnEval2D μ (fun q => A₁₀ (mk3 (q 0) (q 1) z))
            (fun q => A₁₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₁ (mk3 (q 0) (q 1) z)) p) * (1 + U p) +
          (1 + U p) * (matConnEval2D μ (fun q => A₂₀ (mk3 (q 0) (q 1) z))
            (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)) p) := by
    intro z hz
    refine naFlow_transport_solution_of_equal_scattering_2D hL hMμ hMA hMΦ hμ hμ_bd hM hKlip hW_c3
      hconv hesc
      (fun i j => (hA₁₀ i j).comp (hlinZ z)) (fun i j => (hA₁₁ i j).comp (hlinZ z))
      (fun i j => (hΦ₁ i j).comp (hlinZ z))
      (fun i j => (hA₂₀ i j).comp (hlinZ z)) (fun i j => (hA₂₁ i j).comp (hlinZ z))
      (fun i j => (hΦ₂ i j).comp (hlinZ z))
      (fun q hq => by
        have h3 := hsupp (mk3 (q 0) (q 1) z)
          (by simp only [mk3]; intro ⟨h0, h1, _⟩; exact hq ⟨h0, h1⟩)
        exact ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩)
      (fun x y hx hy => by simpa [mk2] using hA₁_xy x y z hx hy hz)
      (fun x y hx hy => by simpa [mk2] using hA₂_xy x y z hx hy hz)
      (fun x y hx hy => by simpa [mk2] using hΦ₁_bd x y z hx hy hz)
      (fun x y hx hy => by simpa [mk2] using hΦ₂_bd x y z hx hy hz)
      (hscat_z z hz)
  have hex_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∃ V : R3 → MatR m,
      (∀ i j : Fin m, ContDiff ℝ 3 (fun p => V p i j)) ∧
      IsMatPestovAdmissible L V ∧
      ∀ p : R3, matVfX μ V p =
        -(matConnEval2D μ (fun q => A₁₁ (mk3 x (q 0) (q 1)))
            (fun q => A₁₂ (mk3 x (q 0) (q 1))) (fun q => Φ₁ (mk3 x (q 0) (q 1))) p) * (1 + V p) +
          (1 + V p) * (matConnEval2D μ (fun q => A₂₁ (mk3 x (q 0) (q 1)))
            (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1))) p) := by
    intro x hx
    refine naFlow_transport_solution_of_equal_scattering_2D hL hMμ hMA hMΦ hμ hμ_bd hM hKlip hW_c3
      hconv hesc
      (fun i j => (hA₁₁ i j).comp (hlinX x)) (fun i j => (hA₁₂ i j).comp (hlinX x))
      (fun i j => (hΦ₁ i j).comp (hlinX x))
      (fun i j => (hA₂₁ i j).comp (hlinX x)) (fun i j => (hA₂₂ i j).comp (hlinX x))
      (fun i j => (hΦ₂ i j).comp (hlinX x))
      (fun q hq => by
        have h3 := hsupp (mk3 x (q 0) (q 1))
          (by simp only [mk3]; intro ⟨_, h1, h2⟩; exact hq ⟨h1, h2⟩)
        exact ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩)
      (fun y z hy hz => by simpa [mk2] using hA₁_yz x y z hx hy hz)
      (fun y z hy hz => by simpa [mk2] using hA₂_yz x y z hx hy hz)
      (fun y z hy hz => by simpa [mk2] using hΦ₁_bd x y z hx hy hz)
      (fun y z hy hz => by simpa [mk2] using hΦ₂_bd x y z hx hy hz)
      (hscat_x x hx)
  classical
  let Uz : ℝ → R3 → MatR m := fun z =>
    if hz : z ∈ Set.Icc (-L / 2) (L / 2) then (hex_z z hz).choose else fun _ => 0
  let Vx : ℝ → R3 → MatR m := fun x =>
    if hx : x ∈ Set.Icc (-L / 2) (L / 2) then (hex_x x hx).choose else fun _ => 0
  have hUz_spec : ∀ z (hz : z ∈ Set.Icc (-L / 2) (L / 2)),
      (∀ i j : Fin m, ContDiff ℝ 3 (fun p => Uz z p i j)) ∧
      IsMatPestovAdmissible L (Uz z) ∧
      ∀ p : R3, matVfX μ (Uz z) p =
        -(matConnEval2D μ (fun q => A₁₀ (mk3 (q 0) (q 1) z))
            (fun q => A₁₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₁ (mk3 (q 0) (q 1) z)) p) *
            (1 + Uz z p) +
          (1 + Uz z p) * (matConnEval2D μ (fun q => A₂₀ (mk3 (q 0) (q 1) z))
            (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)) p) :=
      fun z hz => by
    simp only [Uz, hz, ↓reduceDIte]; exact (hex_z z hz).choose_spec
  have hVx_spec : ∀ x (hx : x ∈ Set.Icc (-L / 2) (L / 2)),
      (∀ i j : Fin m, ContDiff ℝ 3 (fun p => Vx x p i j)) ∧
      IsMatPestovAdmissible L (Vx x) ∧
      ∀ p : R3, matVfX μ (Vx x) p =
        -(matConnEval2D μ (fun q => A₁₁ (mk3 x (q 0) (q 1)))
            (fun q => A₁₂ (mk3 x (q 0) (q 1))) (fun q => Φ₁ (mk3 x (q 0) (q 1))) p) *
            (1 + Vx x p) +
          (1 + Vx x p) * (matConnEval2D μ (fun q => A₂₁ (mk3 x (q 0) (q 1)))
            (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1))) p) :=
      fun x hx => by
    simp only [Vx, hx, ↓reduceDIte]; exact (hex_x x hx).choose_spec
  have h3D := naSmooth_posCurv_3D_cube_gaugeEquiv hL hMμ hMA hMΦ hsmall
    (fun i j => (hA₁₀ i j).continuous) (fun i j => (hA₁₁ i j).continuous)
    (fun i j => (hA₁₂ i j).continuous) (fun i j => (hΦ₁ i j).continuous)
    (fun i j => (hA₂₀ i j).continuous) (fun i j => (hA₂₁ i j).continuous)
    (fun i j => (hA₂₂ i j).continuous) (fun i j => (hΦ₂ i j).continuous)
    hA₁_xy hA₂_xy hA₁_yz hA₂_yz hΦ₁_bd hΦ₂_bd
    (μz := fun _ => μ) (νx := fun _ => μ)
    (fun _ _ => hμ) (fun _ _ => hμ)
    (fun _ _ => hK) (fun _ _ => hK)
    (fun _ _ => hμ_bd) (fun _ _ => hμ_bd)
    (fun _ _ v hv hadm => curved_geodesic_poincare_2D hL (hμ.of_le (by norm_num))
      hM hKlip hW_c1 hesc hv hadm)
    (fun _ _ v hv hadm => curved_geodesic_poincare_2D hL (hμ.of_le (by norm_num))
      hM hKlip hW_c1 hesc hv hadm)
    (fun z hz => (hUz_spec z hz).1) (fun x hx => (hVx_spec x hx).1)
    (fun z hz => (hUz_spec z hz).2.1) (fun x hx => (hVx_spec x hx).2.1)
    (fun z hz => (hUz_spec z hz).2.2) (fun x hx => (hVx_spec x hx).2.2)
  exact ⟨fun p => 1 + Uz (p 2) (mk3 (p 0) (p 1) 0), h3D.2⟩

end PositiveCurvFlowScatteringRigidity

/-! ## Section 3: Explicit Strictly Positive-Curvature Bump Metric & Non-Abelian `SO(3)` Witness -/

section ConcretePositiveCurvBumpMetric

/-- Explicit radial bump conformal factor on `ℝ²`:
`μ_bump(x, y) = (1/1000) * log(1 + r²) + (1/50000) / (1 + 100 r²)²` where `r² = x² + y²`.
It has strictly positive Gaussian curvature `K_g(0, 0) > 1 / 100 > 0` at the origin (breaking
the `K_g ≤ 0` barrier!), global upper curvature bound `K_g ≤ 2 / 125`, strict geodesic square
convexity on `(-a, a)²` for every `a ≥ 1/2`, and uniform escape time `T = 3` on `Q₁`
(`κ T² = 18 / 125 < 1`). -/
noncomputable def posBumpConfFactor (q : R2) : ℝ :=
  (1 / 1000 : ℝ) * Real.log (1 + (q 0 ^ 2 + q 1 ^ 2)) +
    (1 / 50000 : ℝ) / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2

private lemma posBump_D1_pos (q : R2) : 0 < 1 + (q 0 ^ 2 + q 1 ^ 2) := by
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

private lemma posBump_D2_pos (q : R2) : 0 < 1 + 100 * (q 0 ^ 2 + q 1 ^ 2) := by
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

lemma posBumpConfFactor_nonneg (q : R2) : 0 ≤ posBumpConfFactor q := by
  unfold posBumpConfFactor
  have h1 : 0 ≤ Real.log (1 + (q 0 ^ 2 + q 1 ^ 2)) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
  have h2 : 0 ≤ (1 / 50000 : ℝ) / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2 := by positivity
  linarith

lemma posBumpConfFactor_contDiff : ContDiff ℝ ⊤ posBumpConfFactor := by
  unfold posBumpConfFactor
  have h0 : ContDiff ℝ ⊤ (fun q : R2 => q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ⊤ (fun q : R2 => q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hr : ContDiff ℝ ⊤ (fun q : R2 => q 0 ^ 2 + q 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hD1 : ContDiff ℝ ⊤ (fun q : R2 => 1 + (q 0 ^ 2 + q 1 ^ 2)) := contDiff_const.add hr
  have hD2 : ContDiff ℝ ⊤ (fun q : R2 => (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2) :=
    (contDiff_const.add (contDiff_const.mul hr)).pow 2
  exact (contDiff_const.mul (hD1.log fun q => (posBump_D1_pos q).ne')).add
    (contDiff_const.div hD2 fun q => pow_ne_zero 2 (posBump_D2_pos q).ne')

lemma d2_posBumpConfFactor_0 (q : R2) :
    d2 0 posBumpConfFactor q =
      q 0 / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2))) -
        q 0 / (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 3) := by
  have hd_t : HasDerivAt (fun t : ℝ => posBumpConfFactor (q + t • e2 0))
      (q 0 / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2))) -
        q 0 / (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 3)) 0 := by
    have hfun : (fun t : ℝ => posBumpConfFactor (q + t • e2 0)) =
        fun t => (1 / 1000 : ℝ) * Real.log (1 + ((q 0 + t) ^ 2 + q 1 ^ 2)) +
          (1 / 50000 : ℝ) / (1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2)) ^ 2 := by
      funext t; unfold posBumpConfFactor
      have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
      have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
      rw [h0, h1]
    rw [hfun]
    have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
      by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    have hsq : HasDerivAt (fun t : ℝ => (q 0 + t) ^ 2 + q 1 ^ 2) (2 * (q 0 + 0)) 0 := by
      simpa using ((hx.pow 2).add_const (q 1 ^ 2))
    have hD1 : HasDerivAt (fun t : ℝ => 1 + ((q 0 + t) ^ 2 + q 1 ^ 2)) (2 * (q 0 + 0)) 0 := by
      simpa using hsq.const_add (1 : ℝ)
    have hlog := (hD1.log (by simpa using (posBump_D1_pos q).ne')).const_mul (1 / 1000 : ℝ)
    have hD2 : HasDerivAt (fun t : ℝ => 1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2))
        (100 * (2 * (q 0 + 0))) 0 := by
      simpa using (hsq.const_mul (100 : ℝ)).const_add (1 : ℝ)
    have hD2sq : HasDerivAt (fun t : ℝ => (1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2)) ^ 2)
        (2 * (1 + 100 * ((q 0 + 0) ^ 2 + q 1 ^ 2)) ^ 1 * (100 * (2 * (q 0 + 0)))) 0 :=
      hD2.pow 2
    have hdiv := (hasDerivAt_const 0 (1 / 50000 : ℝ)).div hD2sq
      (pow_ne_zero 2 (by simpa using (posBump_D2_pos q).ne'))
    refine (hlog.fun_add hdiv).congr_deriv ?_
    have hd1 : 1 + (q 0 ^ 2 + q 1 ^ 2) ≠ 0 := (posBump_D1_pos q).ne'
    have hd2 : 1 + 100 * (q 0 ^ 2 + q 1 ^ 2) ≠ 0 := (posBump_D2_pos q).ne'
    simp only [add_zero, pow_one, zero_mul, zero_sub]
    field_simp [hd1, hd2]; ring
  have hcomp : HasDerivAt (fun t : ℝ => posBumpConfFactor (q + t • e2 0))
      (d2 0 posBumpConfFactor q) 0 := by
    have hline : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
    have hfd : HasFDerivAt posBumpConfFactor
        (fderiv ℝ posBumpConfFactor q) (q + (0 : ℝ) • e2 0) := by
      rw [zero_smul, add_zero]
      exact (posBumpConfFactor_contDiff.differentiable (by simp) q).hasFDerivAt
    simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
  exact hcomp.unique hd_t

lemma d2_posBumpConfFactor_1 (q : R2) :
    d2 1 posBumpConfFactor q =
      q 1 / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2))) -
        q 1 / (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 3) := by
  have hd_t : HasDerivAt (fun t : ℝ => posBumpConfFactor (q + t • e2 1))
      (q 1 / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2))) -
        q 1 / (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 3)) 0 := by
    have hfun : (fun t : ℝ => posBumpConfFactor (q + t • e2 1)) =
        fun t => (1 / 1000 : ℝ) * Real.log (1 + (q 0 ^ 2 + (q 1 + t) ^ 2)) +
          (1 / 50000 : ℝ) / (1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2)) ^ 2 := by
      funext t; unfold posBumpConfFactor
      have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
      have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
      rw [h0, h1]
    rw [hfun]
    have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
      by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
    have hsq : HasDerivAt (fun t : ℝ => q 0 ^ 2 + (q 1 + t) ^ 2) (2 * (q 1 + 0)) 0 := by
      simpa using ((hy.pow 2).const_add (q 0 ^ 2))
    have hD1 : HasDerivAt (fun t : ℝ => 1 + (q 0 ^ 2 + (q 1 + t) ^ 2)) (2 * (q 1 + 0)) 0 := by
      simpa using hsq.const_add (1 : ℝ)
    have hlog := (hD1.log (by simpa using (posBump_D1_pos q).ne')).const_mul (1 / 1000 : ℝ)
    have hD2 : HasDerivAt (fun t : ℝ => 1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2))
        (100 * (2 * (q 1 + 0))) 0 := by
      simpa using (hsq.const_mul (100 : ℝ)).const_add (1 : ℝ)
    have hD2sq : HasDerivAt (fun t : ℝ => (1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2)) ^ 2)
        (2 * (1 + 100 * (q 0 ^ 2 + (q 1 + 0) ^ 2)) ^ 1 * (100 * (2 * (q 1 + 0)))) 0 :=
      hD2.pow 2
    have hdiv := (hasDerivAt_const 0 (1 / 50000 : ℝ)).div hD2sq
      (pow_ne_zero 2 (by simpa using (posBump_D2_pos q).ne'))
    refine (hlog.fun_add hdiv).congr_deriv ?_
    have hd1 : 1 + (q 0 ^ 2 + q 1 ^ 2) ≠ 0 := (posBump_D1_pos q).ne'
    have hd2 : 1 + 100 * (q 0 ^ 2 + q 1 ^ 2) ≠ 0 := (posBump_D2_pos q).ne'
    simp only [add_zero, pow_one, zero_mul, zero_sub]
    field_simp [hd1, hd2]; ring
  have hcomp : HasDerivAt (fun t : ℝ => posBumpConfFactor (q + t • e2 1))
      (d2 1 posBumpConfFactor q) 0 := by
    have hline : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
    have hfd : HasFDerivAt posBumpConfFactor
        (fderiv ℝ posBumpConfFactor q) (q + (0 : ℝ) • e2 1) := by
      rw [zero_smul, add_zero]
      exact (posBumpConfFactor_contDiff.differentiable (by simp) q).hasFDerivAt
    simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
  exact hcomp.unique hd_t

lemma gaussCurv2D_posBumpConfFactor_eq (q : R2) :
    gaussCurv2D posBumpConfFactor q =
      Real.exp (-2 * posBumpConfFactor q) *
        (2 * (1 - 200 * (q 0 ^ 2 + q 1 ^ 2)) / (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 4) -
          1 / (250 * (1 + (q 0 ^ 2 + q 1 ^ 2)) ^ 2)) := by
  have hd1 : 1 + (q 0 ^ 2 + q 1 ^ 2) ≠ 0 := (posBump_D1_pos q).ne'
  have hd2 : 1 + 100 * (q 0 ^ 2 + q 1 ^ 2) ≠ 0 := (posBump_D2_pos q).ne'
  have h00 : d2 0 (d2 0 posBumpConfFactor) q =
      (1 + (q 0 ^ 2 + q 1 ^ 2) - 2 * q 0 ^ 2) / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2)) ^ 2) -
        (1 + 100 * (q 0 ^ 2 + q 1 ^ 2) - 600 * q 0 ^ 2) /
          (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 4) := by
    have hf0 : d2 0 posBumpConfFactor = fun r : R2 =>
        r 0 / (500 * (1 + (r 0 ^ 2 + r 1 ^ 2))) -
          r 0 / (125 * (1 + 100 * (r 0 ^ 2 + r 1 ^ 2)) ^ 3) :=
      funext d2_posBumpConfFactor_0
    have hcd : ContDiff ℝ 1 (d2 0 posBumpConfFactor) :=
      contDiff_d2_local (n := 1) (posBumpConfFactor_contDiff.of_le le_top) 0
    have hcomp : HasDerivAt (fun t : ℝ => d2 0 posBumpConfFactor (q + t • e2 0))
        (d2 0 (d2 0 posBumpConfFactor) q) 0 := by
      have hline : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
      have hfd : HasFDerivAt (d2 0 posBumpConfFactor)
          (fderiv ℝ (d2 0 posBumpConfFactor) q) (q + (0 : ℝ) • e2 0) := by
        rw [zero_smul, add_zero]
        exact (hcd.differentiable (by norm_num) q).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
    have hd_t : HasDerivAt (fun t : ℝ => d2 0 posBumpConfFactor (q + t • e2 0))
        ((1 + (q 0 ^ 2 + q 1 ^ 2) - 2 * q 0 ^ 2) / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2)) ^ 2) -
          (1 + 100 * (q 0 ^ 2 + q 1 ^ 2) - 600 * q 0 ^ 2) /
            (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 4)) 0 := by
      have hfun : (fun t : ℝ => d2 0 posBumpConfFactor (q + t • e2 0)) = fun t =>
          (q 0 + t) / (500 * (1 + ((q 0 + t) ^ 2 + q 1 ^ 2))) -
            (q 0 + t) / (125 * (1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2)) ^ 3) := by
        funext t; rw [hf0]; dsimp only
        have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
        have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
      by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hsq : HasDerivAt (fun t : ℝ => (q 0 + t) ^ 2 + q 1 ^ 2) (2 * (q 0 + 0)) 0 := by
        simpa using ((hx.pow 2).add_const (q 1 ^ 2))
      have hD1 : HasDerivAt (fun t : ℝ => 500 * (1 + ((q 0 + t) ^ 2 + q 1 ^ 2)))
          (500 * (2 * (q 0 + 0))) 0 := by
        simpa using (hsq.const_add (1 : ℝ)).const_mul (500 : ℝ)
      have hD2 : HasDerivAt (fun t : ℝ => 125 * (1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2)) ^ 3)
          (125 * (3 * (1 + 100 * ((q 0 + 0) ^ 2 + q 1 ^ 2)) ^ 2 * (100 * (2 * (q 0 + 0))))) 0 := by
        have hbase : HasDerivAt (fun t : ℝ => 1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2))
            (100 * (2 * (q 0 + 0))) 0 := by
          simpa using (hsq.const_mul (100 : ℝ)).const_add (1 : ℝ)
        exact (hbase.pow 3).const_mul (125 : ℝ)
      have hq1 := hx.div hD1 (mul_ne_zero (by norm_num) (by simpa using hd1))
      have hq2 := hx.div hD2 (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by simpa using hd2)))
      refine (hq1.fun_sub hq2).congr_deriv ?_
      simp only [add_zero]; field_simp [hd1, hd2]; ring
    exact hcomp.unique hd_t
  have h11 : d2 1 (d2 1 posBumpConfFactor) q =
      (1 + (q 0 ^ 2 + q 1 ^ 2) - 2 * q 1 ^ 2) / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2)) ^ 2) -
        (1 + 100 * (q 0 ^ 2 + q 1 ^ 2) - 600 * q 1 ^ 2) /
          (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 4) := by
    have hf1 : d2 1 posBumpConfFactor = fun r : R2 =>
        r 1 / (500 * (1 + (r 0 ^ 2 + r 1 ^ 2))) -
          r 1 / (125 * (1 + 100 * (r 0 ^ 2 + r 1 ^ 2)) ^ 3) :=
      funext d2_posBumpConfFactor_1
    have hcd : ContDiff ℝ 1 (d2 1 posBumpConfFactor) :=
      contDiff_d2_local (n := 1) (posBumpConfFactor_contDiff.of_le le_top) 1
    have hcomp : HasDerivAt (fun t : ℝ => d2 1 posBumpConfFactor (q + t • e2 1))
        (d2 1 (d2 1 posBumpConfFactor) q) 0 := by
      have hline : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
      have hfd : HasFDerivAt (d2 1 posBumpConfFactor)
          (fderiv ℝ (d2 1 posBumpConfFactor) q) (q + (0 : ℝ) • e2 1) := by
        rw [zero_smul, add_zero]
        exact (hcd.differentiable (by norm_num) q).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
    have hd_t : HasDerivAt (fun t : ℝ => d2 1 posBumpConfFactor (q + t • e2 1))
        ((1 + (q 0 ^ 2 + q 1 ^ 2) - 2 * q 1 ^ 2) / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2)) ^ 2) -
          (1 + 100 * (q 0 ^ 2 + q 1 ^ 2) - 600 * q 1 ^ 2) /
            (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 4)) 0 := by
      have hfun : (fun t : ℝ => d2 1 posBumpConfFactor (q + t • e2 1)) = fun t =>
          (q 1 + t) / (500 * (1 + (q 0 ^ 2 + (q 1 + t) ^ 2))) -
            (q 1 + t) / (125 * (1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2)) ^ 3) := by
        funext t; rw [hf1]; dsimp only
        have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
        have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
      by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hsq : HasDerivAt (fun t : ℝ => q 0 ^ 2 + (q 1 + t) ^ 2) (2 * (q 1 + 0)) 0 := by
        simpa using ((hy.pow 2).const_add (q 0 ^ 2))
      have hD1 : HasDerivAt (fun t : ℝ => 500 * (1 + (q 0 ^ 2 + (q 1 + t) ^ 2)))
          (500 * (2 * (q 1 + 0))) 0 := by
        simpa using (hsq.const_add (1 : ℝ)).const_mul (500 : ℝ)
      have hD2 : HasDerivAt (fun t : ℝ => 125 * (1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2)) ^ 3)
          (125 * (3 * (1 + 100 * (q 0 ^ 2 + (q 1 + 0) ^ 2)) ^ 2 * (100 * (2 * (q 1 + 0))))) 0 := by
        have hbase : HasDerivAt (fun t : ℝ => 1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2))
            (100 * (2 * (q 1 + 0))) 0 := by
          simpa using (hsq.const_mul (100 : ℝ)).const_add (1 : ℝ)
        exact (hbase.pow 3).const_mul (125 : ℝ)
      have hq1 := hy.div hD1 (mul_ne_zero (by norm_num) (by simpa using hd1))
      have hq2 := hy.div hD2 (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by simpa using hd2)))
      refine (hq1.fun_sub hq2).congr_deriv ?_
      simp only [add_zero]; field_simp [hd1, hd2]; ring
    exact hcomp.unique hd_t
  unfold gaussCurv2D
  rw [h00, h11]
  have hsum : -(
      ((1 + (q 0 ^ 2 + q 1 ^ 2) - 2 * q 0 ^ 2) / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2)) ^ 2) -
        (1 + 100 * (q 0 ^ 2 + q 1 ^ 2) - 600 * q 0 ^ 2) /
          (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 4)) +
      ((1 + (q 0 ^ 2 + q 1 ^ 2) - 2 * q 1 ^ 2) / (500 * (1 + (q 0 ^ 2 + q 1 ^ 2)) ^ 2) -
        (1 + 100 * (q 0 ^ 2 + q 1 ^ 2) - 600 * q 1 ^ 2) /
          (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 4))) =
      2 * (1 - 200 * (q 0 ^ 2 + q 1 ^ 2)) / (125 * (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 4) -
        1 / (250 * (1 + (q 0 ^ 2 + q 1 ^ 2)) ^ 2) := by
    field_simp [hd1, hd2]; ring
  linarith [congrArg (fun z => Real.exp (-2 * posBumpConfFactor q) * z) hsum]

/-- Strictly positive Gaussian curvature at the origin: `K_g(0, 0) > 1 / 100 > 0`! -/
theorem gaussCurv2D_posBumpConfFactor_zero_pos :
    (1 / 100 : ℝ) < gaussCurv2D posBumpConfFactor (mk2 0 0) := by
  rw [gaussCurv2D_posBumpConfFactor_eq]
  have hμ0 : posBumpConfFactor (mk2 0 0) = 1 / 50000 := by
    unfold posBumpConfFactor; simp [mk2]
  rw [hμ0]
  have hval : 2 * (1 - 200 * ((mk2 0 0) 0 ^ 2 + (mk2 0 0) 1 ^ 2)) /
      (125 * (1 + 100 * ((mk2 0 0) 0 ^ 2 + (mk2 0 0) 1 ^ 2)) ^ 4) -
      1 / (250 * (1 + ((mk2 0 0) 0 ^ 2 + (mk2 0 0) 1 ^ 2)) ^ 2) = 3 / 250 := by
    simp [mk2]; norm_num
  rw [hval]
  have hexp : (24999 / 25000 : ℝ) ≤ Real.exp (-2 * (1 / 50000 : ℝ)) := by
    have := Real.add_one_le_exp (-2 * (1 / 50000 : ℝ))
    linarith
  nlinarith

/-- Global Gaussian curvature upper bound `K_g(q) ≤ 2 / 125` everywhere on `ℝ²`! -/
theorem gaussCurv2D_posBumpConfFactor_le (q : R2) :
    gaussCurv2D posBumpConfFactor q ≤ 2 / 125 := by
  rw [gaussCurv2D_posBumpConfFactor_eq]
  set r2 : ℝ := q 0 ^ 2 + q 1 ^ 2
  have hr2 : 0 ≤ r2 := by positivity
  have hD1 : 0 < 1 + r2 := by linarith
  have hD2 : 1 ≤ 1 + 100 * r2 := by linarith
  have hD2_4 : (1 : ℝ) ≤ (1 + 100 * r2) ^ 4 := one_le_pow₀ hD2
  have hterm1 : 2 * (1 - 200 * r2) / (125 * (1 + 100 * r2) ^ 4) ≤ 2 / 125 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hterm2 : 0 ≤ 1 / (250 * (1 + r2) ^ 2) := by positivity
  set A : ℝ := 2 * (1 - 200 * r2) / (125 * (1 + 100 * r2) ^ 4) - 1 / (250 * (1 + r2) ^ 2)
  have hA_le : A ≤ 2 / 125 := by linarith
  have hexp_pos : 0 < Real.exp (-2 * posBumpConfFactor q) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * posBumpConfFactor q) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [posBumpConfFactor_nonneg q])
  rcases le_or_gt A 0 with hAn | hAp
  · have : Real.exp (-2 * posBumpConfFactor q) * A ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hAn
    linarith
  · calc Real.exp (-2 * posBumpConfFactor q) * A ≤ 1 * A :=
          mul_le_mul_of_nonneg_right hexp_le hAp.le
      _ ≤ 2 / 125 := by linarith

/-! ### Bounded `C³` Regularity of `geodesicVecField posBumpConfFactor` -/

private lemma isBoundedContDiff_R2_add {n : ℕ} {f g : R2 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun q => f q + g q) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  obtain ⟨Cg, hCg⟩ := hg.2 k hk
  refine ⟨Cf + Cg, fun q => ?_⟩
  rw [show (fun x => f x + g x) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt
      (hg.1.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hCf q) (hCg q))

private lemma isBoundedContDiff_R2_const_mul {n : ℕ} (c : ℝ) {f : R2 → ℝ}
    (hf : IsBoundedContDiff n f) : IsBoundedContDiff n (fun q => c * f q) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  refine ⟨|c| * Cf, fun q => ?_⟩
  have heq : (fun x : R2 => c * f x) = c • f := funext fun _ => rfl
  rw [heq, iteratedFDeriv_const_smul_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hCf q) (abs_nonneg c)

private lemma isBoundedContDiff_R2_mul {n : ℕ} {f g : R2 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun q => f q * g q) := by
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  have hC : ∀ i : ℕ, ∃ C, i ≤ k → ∀ q : R2, ‖iteratedFDeriv ℝ i f q‖ ≤ C := fun i => by
    by_cases hi : i ≤ k
    · obtain ⟨C, hCi⟩ := hf.2 i (hi.trans hk); exact ⟨C, fun _ => hCi⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  have hD : ∀ i : ℕ, ∃ C, i ≤ k → ∀ q : R2, ‖iteratedFDeriv ℝ i g q‖ ≤ C := fun i => by
    by_cases hi : i ≤ k
    · obtain ⟨C, hCi⟩ := hg.2 i (hi.trans hk); exact ⟨C, fun _ => hCi⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose Cf hCf using hC
  choose Cg hCg using hD
  refine ⟨‖ContinuousLinearMap.mul ℝ ℝ‖ *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf i * Cg (k - i), fun q => ?_⟩
  have hbi := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear
    (hf.1.of_le (by exact_mod_cast hk)) (hg.1.of_le (by exact_mod_cast hk)) q (n := k) le_rfl
  refine hbi.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : k - i ≤ k := Nat.sub_le k i
  refine mul_le_mul (mul_le_mul_of_nonneg_left (hCf i hi' q) (Nat.cast_nonneg _))
    (hCg (k - i) hsub q) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      ((norm_nonneg _).trans (hCf i hi' q)))

private lemma isBoundedContDiff_R2_succ {n : ℕ} {f : R2 → ℝ}
    (h0 : ∃ C, ∀ q : R2, |f q| ≤ C) (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hd0 : IsBoundedContDiff n (d2 0 f)) (hd1 : IsBoundedContDiff n (d2 1 f)) :
    IsBoundedContDiff (n + 1) f := by
  refine ⟨hf, fun k hk => ?_⟩
  cases k with
  | zero =>
    obtain ⟨C, hC⟩ := h0
    refine ⟨C, fun q => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hC q
  | succ m =>
    have hm : m ≤ n := Nat.succ_le_succ_iff.mp hk
    obtain ⟨C0, hC0⟩ := hd0.2 m hm
    obtain ⟨C1, hC1⟩ := hd1.2 m hm
    refine ⟨C0 + C1, fun q => ?_⟩
    have hfd_eq : fderiv ℝ f =
        fun x => d2 0 f x • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ) +
          d2 1 f x • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ) := by
      funext x; ext v
      have hv : v = v 0 • e2 0 + v 1 • e2 1 := by ext j; fin_cases j <;> simp [e2]
      conv_lhs => rw [hv]
      simp [map_add, map_smul, d2, smul_eq_mul, mul_comm]
    have heq_norm : ‖iteratedFDeriv ℝ (m + 1) f q‖ = ‖iteratedFDeriv ℝ m (fderiv ℝ f) q‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [heq_norm, hfd_eq]
    set P0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    set P1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hsmul0 : ∀ (g : R2 → ℝ) (P : R2 →L[ℝ] ℝ), ContDiff ℝ m g →
        ‖iteratedFDeriv ℝ m (fun x => g x • P) q‖ ≤ ‖iteratedFDeriv ℝ m g q‖ * ‖P‖ := by
      intro g P hg
      set L : ℝ →L[ℝ] (R2 →L[ℝ] ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) P
      have hfun : (fun x => g x • P) = L ∘ g := funext fun x => by simp [L]
      rw [hfun, L.iteratedFDeriv_comp_left hg.contDiffAt le_rfl]
      refine (L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ m g q)).trans ?_
      have hL : ‖L‖ ≤ ‖P‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun r => by
        simp [L, norm_smul, mul_comm]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hL (norm_nonneg (iteratedFDeriv ℝ m g q))
    have hP0 : ‖P0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa [P0] using PiLp.norm_apply_le v (0 : Fin 2)
    have hP1 : ‖P1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa [P1] using PiLp.norm_apply_le v (1 : Fin 2)
    have hcd0 : ContDiff ℝ m (fun x => d2 0 f x • P0) :=
      (hd0.1.of_le (by exact_mod_cast hm)).smul contDiff_const
    have hcd1 : ContDiff ℝ m (fun x => d2 1 f x • P1) :=
      (hd1.1.of_le (by exact_mod_cast hm)).smul contDiff_const
    rw [show (fun x => d2 0 f x • P0 + d2 1 f x • P1) =
        (fun x => d2 0 f x • P0) + (fun x => d2 1 f x • P1) from rfl,
      iteratedFDeriv_add_apply hcd0.contDiffAt hcd1.contDiffAt]
    have hb0 : ‖iteratedFDeriv ℝ m (fun x => d2 0 f x • P0) q‖ ≤ C0 :=
      (hsmul0 _ _ (hd0.1.of_le (by exact_mod_cast hm))).trans
        ((mul_le_mul_of_nonneg_left hP0 (norm_nonneg _)).trans (by simpa using hC0 q))
    have hb1 : ‖iteratedFDeriv ℝ m (fun x => d2 1 f x • P1) q‖ ≤ C1 :=
      (hsmul0 _ _ (hd1.1.of_le (by exact_mod_cast hm))).trans
        ((mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)).trans (by simpa using hC1 q))
    exact (norm_add_le _ _).trans (add_le_add hb0 hb1)


private lemma isBoundedContDiff_R3_add {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p + g p) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  obtain ⟨Cg, hCg⟩ := hg.2 k hk
  refine ⟨Cf + Cg, fun p => ?_⟩
  have h : (fun q => f q + g q) = f + g := rfl
  rw [h, iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt
    (hg.1.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hCf p) (hCg p))

private lemma isBoundedContDiff_R3_const_mul {n : ℕ} (c : ℝ) {f : R3 → ℝ}
    (hf : IsBoundedContDiff n f) : IsBoundedContDiff n (fun p => c * f p) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  refine ⟨|c| * max Cf 0, fun p => ?_⟩
  have h : (fun q => c * f q) = c • f := funext fun q => by simp [smul_eq_mul]
  rw [h, iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by exact_mod_cast hk)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hCf p).trans (le_max_left _ _)) (abs_nonneg _)

private lemma isBoundedContDiff_R3_mul {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p * g p) := by
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  let Cf : ℕ → ℝ := fun i => if h : i ≤ k then (hf.2 i (h.trans hk)).choose else 0
  let Cg : ℕ → ℝ := fun i => if h : i ≤ k then (hg.2 i (h.trans hk)).choose else 0
  have hCf : ∀ i (hi : i ≤ k), ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ Cf i := by
    intro i hi p; simp only [Cf, hi, ↓reduceDIte]; exact (hf.2 i (hi.trans hk)).choose_spec p
  have hCg : ∀ i (hi : i ≤ k), ∀ p, ‖iteratedFDeriv ℝ i g p‖ ≤ Cg i := by
    intro i hi p; simp only [Cg, hi, ↓reduceDIte]; exact (hg.2 i (hi.trans hk)).choose_spec p
  set Bf : ℝ := ∑ i ∈ Finset.range (k + 1), max (Cf i) 0
  set Bg : ℝ := ∑ i ∈ Finset.range (k + 1), max (Cg i) 0
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      (‖ContinuousLinearMap.mul ℝ ℝ‖ * Bf) * Bg, fun p => ?_⟩
  have hmulL : ContDiff ℝ n (fun q : R3 => ContinuousLinearMap.mul ℝ ℝ (f q)) :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff.comp hf.1
  have hle := norm_iteratedFDeriv_clm_apply hmulL hg.1 p (by exact_mod_cast hk)
  refine hle.trans (Finset.sum_le_sum fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hki : k - i ≤ k := Nat.sub_le k i
  have h1 : ‖iteratedFDeriv ℝ i (fun q : R3 => ContinuousLinearMap.mul ℝ ℝ (f q)) p‖ ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ * Bf :=
    ((ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_comp_left (hf.1.contDiffAt (x := p))
      (by exact_mod_cast (hik.trans hk))).trans
      (mul_le_mul_of_nonneg_left (((hCf i hik p).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (fun r _ => le_max_right _ _) hi)) (norm_nonneg _))
  have h2 : ‖iteratedFDeriv ℝ (k - i) g p‖ ≤ Bg :=
    ((hCg (k - i) hki p).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun r _ => le_max_right _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hki)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (norm_nonneg (ContinuousLinearMap.mul ℝ ℝ))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)))

/-- **All 8 Generators of `geodesicVecField posBumpConfFactor`
Satisfy `IsBoundedContDiff n` for EVERY `n : ℕ`!** -/
private lemma posBump_R2_generators_boundedContDiff : ∀ (n : ℕ),
    IsBoundedContDiff n (fun q : R2 => 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) ∧
    IsBoundedContDiff n (fun q : R2 => q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2))) ∧
    IsBoundedContDiff n (fun q : R2 => q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) ∧
    IsBoundedContDiff n (fun q : R2 => Real.exp (-(1 / 1000 : ℝ) *
      Real.log (1 + (q 0 ^ 2 + q 1 ^ 2)))) ∧
    IsBoundedContDiff n (fun q : R2 => 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) ∧
    IsBoundedContDiff n (fun q : R2 => 10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) ∧
    IsBoundedContDiff n (fun q : R2 => 10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) ∧
    IsBoundedContDiff n (fun q : R2 => Real.exp (-(1 / 50000 : ℝ) /
      (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2)) := by
  have h0_cd : ContDiff ℝ ⊤ (fun q : R2 => q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have h1_cd : ContDiff ℝ ⊤ (fun q : R2 => q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hr_cd : ContDiff ℝ ⊤ (fun q : R2 => q 0 ^ 2 + q 1 ^ 2) := (h0_cd.pow 2).add (h1_cd.pow 2)
  have hD1_cd : ContDiff ℝ ⊤ (fun q : R2 => 1 + (q 0 ^ 2 + q 1 ^ 2)) := contDiff_const.add hr_cd
  have hD2_cd : ContDiff ℝ ⊤ (fun q : R2 => 1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) :=
    contDiff_const.add (contDiff_const.mul hr_cd)
  have hh0_cd : ContDiff ℝ ⊤ (fun q : R2 => 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) :=
    contDiff_const.div hD1_cd fun q => (posBump_D1_pos q).ne'
  have hv0_cd : ContDiff ℝ ⊤ (fun q : R2 => q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2))) :=
    h0_cd.div hD1_cd fun q => (posBump_D1_pos q).ne'
  have hv1_cd : ContDiff ℝ ⊤ (fun q : R2 => q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) :=
    h1_cd.div hD1_cd fun q => (posBump_D1_pos q).ne'
  have hwh_cd : ContDiff ℝ ⊤ (fun q : R2 => Real.exp (-(1 / 1000 : ℝ) *
      Real.log (1 + (q 0 ^ 2 + q 1 ^ 2)))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (hD1_cd.log fun q => (posBump_D1_pos q).ne'))
  have hb_cd : ContDiff ℝ ⊤ (fun q : R2 => 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) :=
    contDiff_const.div hD2_cd fun q => (posBump_D2_pos q).ne'
  have hu0_cd : ContDiff ℝ ⊤ (fun q : R2 => 10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) :=
    (contDiff_const.mul h0_cd).div hD2_cd fun q => (posBump_D2_pos q).ne'
  have hu1_cd : ContDiff ℝ ⊤ (fun q : R2 => 10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) :=
    (contDiff_const.mul h1_cd).div hD2_cd fun q => (posBump_D2_pos q).ne'
  have hwb_cd : ContDiff ℝ ⊤ (fun q : R2 => Real.exp (-(1 / 50000 : ℝ) /
      (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.div (hD2_cd.pow 2)
      fun q => pow_ne_zero 2 (posBump_D2_pos q).ne')
  -- Uniform C⁰ bounds (all ≤ 1):
  have hh0_0 : ∀ q : R2, |1 / (1 + (q 0 ^ 2 + q 1 ^ 2))| ≤ 1 := fun q => by
    rw [abs_of_pos (by positivity)]; exact (div_le_one (posBump_D1_pos q)).mpr (by nlinarith)
  have hv0_0 : ∀ q : R2, |q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2))| ≤ 1 := fun q => by
    rw [abs_div, abs_of_pos (posBump_D1_pos q), div_le_one (posBump_D1_pos q)]
    nlinarith [sq_nonneg (|q 0| - 1), sq_abs (q 0), sq_nonneg (q 1)]
  have hv1_0 : ∀ q : R2, |q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))| ≤ 1 := fun q => by
    rw [abs_div, abs_of_pos (posBump_D1_pos q), div_le_one (posBump_D1_pos q)]
    nlinarith [sq_nonneg (|q 1| - 1), sq_abs (q 1), sq_nonneg (q 0)]
  have hwh_0 : ∀ q : R2, |Real.exp (-(1 / 1000 : ℝ) * Real.log (1 + (q 0 ^ 2 + q 1 ^ 2)))| ≤ 1 :=
    fun q => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hlog : 0 ≤ Real.log (1 + (q 0 ^ 2 + q 1 ^ 2)) :=
      Real.log_nonneg (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
    linarith
  have hb_0 : ∀ q : R2, |1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))| ≤ 1 := fun q => by
    rw [abs_of_pos (by positivity)]; exact (div_le_one (posBump_D2_pos q)).mpr (by nlinarith)
  have hu0_0 : ∀ q : R2, |10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))| ≤ 1 := fun q => by
    rw [abs_div, abs_of_pos (posBump_D2_pos q), div_le_one (posBump_D2_pos q)]
    nlinarith [sq_nonneg (|10 * q 0| - 1), sq_abs (10 * q 0), sq_nonneg (q 1)]
  have hu1_0 : ∀ q : R2, |10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))| ≤ 1 := fun q => by
    rw [abs_div, abs_of_pos (posBump_D2_pos q), div_le_one (posBump_D2_pos q)]
    nlinarith [sq_nonneg (|10 * q 1| - 1), sq_abs (10 * q 1), sq_nonneg (q 0)]
  have hwb_0 : ∀ q : R2,
      |Real.exp (-(1 / 50000 : ℝ) / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2)| ≤ 1 := fun q => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ (1 / 50000 : ℝ) / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2 := by positivity
    rw [neg_div]; linarith
  -- Helper: compute `d2 k f q` via 1D `HasDerivAt`:
  have hd2_of : ∀ (f : R2 → ℝ) (k : Fin 2) (g : R2 → ℝ), ContDiff ℝ ⊤ f →
      (∀ q, HasDerivAt (fun t : ℝ => f (q + t • e2 k)) (g q) 0) → d2 k f = g := by
    intro f k g hf hder
    funext q
    have hline : HasDerivAt (fun t : ℝ => q + t • e2 k) (e2 k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 k)).const_add q
    have hfd : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • e2 k) := by
      rw [zero_smul, add_zero]
      exact (hf.differentiable (by simp) q).hasFDerivAt
    have hc : HasDerivAt (fun t : ℝ => f (q + t • e2 k)) (d2 k f q) 0 := by
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
    exact hc.unique (hder q)
  -- Closed-ring partial derivative identities for all 8 generators:
  have dh0_0 : d2 0 (fun q : R2 => 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (-2 : ℝ) * ((1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) * (q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 0 _ hh0_cd fun q => by
      have hfun : (fun t : ℝ => 1 / (1 + ((q + t • e2 0) 0 ^ 2 + (q + t • e2 0) 1 ^ 2))) =
          fun t => 1 / (1 + ((q 0 + t) ^ 2 + q 1 ^ 2)) := by
        funext t; have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
        have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hD : HasDerivAt (fun t : ℝ => 1 + ((q 0 + t) ^ 2 + q 1 ^ 2)) (2 * (q 0 + 0)) 0 := by
        simpa using ((hx.pow 2).add_const (q 1 ^ 2)).const_add (1 : ℝ)
      refine ((hasDerivAt_const 0 (1 : ℝ)).div hD
        (by simpa using (posBump_D1_pos q).ne')).congr_deriv ?_
      have hd1 := (posBump_D1_pos q).ne'
      simp only [add_zero, zero_mul, zero_sub]; field_simp [hd1]
  have dh0_1 : d2 1 (fun q : R2 => 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (-2 : ℝ) * ((1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) * (q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 1 _ hh0_cd fun q => by
      have hfun : (fun t : ℝ => 1 / (1 + ((q + t • e2 1) 0 ^ 2 + (q + t • e2 1) 1 ^ 2))) =
          fun t => 1 / (1 + (q 0 ^ 2 + (q 1 + t) ^ 2)) := by
        funext t; have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
        have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hD : HasDerivAt (fun t : ℝ => 1 + (q 0 ^ 2 + (q 1 + t) ^ 2)) (2 * (q 1 + 0)) 0 := by
        simpa using ((hy.pow 2).const_add (q 0 ^ 2)).const_add (1 : ℝ)
      refine ((hasDerivAt_const 0 (1 : ℝ)).div hD
        (by simpa using (posBump_D1_pos q).ne')).congr_deriv ?_
      have hd1 := (posBump_D1_pos q).ne'
      simp only [add_zero, zero_mul, zero_sub]; field_simp [hd1]
  have dv0_0 : d2 0 (fun q : R2 => q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) +
        (-2 : ℝ) * ((q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2))) * (q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 0 _ hv0_cd fun q => by
      have hfun : (fun t : ℝ => (q + t • e2 0) 0 /
          (1 + ((q + t • e2 0) 0 ^ 2 + (q + t • e2 0) 1 ^ 2))) =
          fun t => (q 0 + t) / (1 + ((q 0 + t) ^ 2 + q 1 ^ 2)) := by
        funext t; have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
        have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hD : HasDerivAt (fun t : ℝ => 1 + ((q 0 + t) ^ 2 + q 1 ^ 2)) (2 * (q 0 + 0)) 0 := by
        simpa using ((hx.pow 2).add_const (q 1 ^ 2)).const_add (1 : ℝ)
      refine (hx.div hD (by simpa using (posBump_D1_pos q).ne')).congr_deriv ?_
      have hd1 := (posBump_D1_pos q).ne'
      simp only [add_zero]; field_simp [hd1]; ring
  have dv0_1 : d2 1 (fun q : R2 => q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (-2 : ℝ) * ((q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2))) * (q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 1 _ hv0_cd fun q => by
      have hfun : (fun t : ℝ => (q + t • e2 1) 0 /
          (1 + ((q + t • e2 1) 0 ^ 2 + (q + t • e2 1) 1 ^ 2))) =
          fun t => q 0 / (1 + (q 0 ^ 2 + (q 1 + t) ^ 2)) := by
        funext t; have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
        have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hD : HasDerivAt (fun t : ℝ => 1 + (q 0 ^ 2 + (q 1 + t) ^ 2)) (2 * (q 1 + 0)) 0 := by
        simpa using ((hy.pow 2).const_add (q 0 ^ 2)).const_add (1 : ℝ)
      refine ((hasDerivAt_const 0 (q 0)).div hD
        (by simpa using (posBump_D1_pos q).ne')).congr_deriv ?_
      have hd1 := (posBump_D1_pos q).ne'
      simp only [add_zero, zero_mul, zero_sub]; field_simp [hd1]
  have dv1_0 : d2 0 (fun q : R2 => q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (-2 : ℝ) * ((q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2))) * (q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 0 _ hv1_cd fun q => by
      have hfun : (fun t : ℝ => (q + t • e2 0) 1 /
          (1 + ((q + t • e2 0) 0 ^ 2 + (q + t • e2 0) 1 ^ 2))) =
          fun t => q 1 / (1 + ((q 0 + t) ^ 2 + q 1 ^ 2)) := by
        funext t; have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
        have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hD : HasDerivAt (fun t : ℝ => 1 + ((q 0 + t) ^ 2 + q 1 ^ 2)) (2 * (q 0 + 0)) 0 := by
        simpa using ((hx.pow 2).add_const (q 1 ^ 2)).const_add (1 : ℝ)
      refine ((hasDerivAt_const 0 (q 1)).div hD
        (by simpa using (posBump_D1_pos q).ne')).congr_deriv ?_
      have hd1 := (posBump_D1_pos q).ne'
      simp only [add_zero, zero_mul, zero_sub]; field_simp [hd1]
  have dv1_1 : d2 1 (fun q : R2 => q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) +
        (-2 : ℝ) * ((q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2))) * (q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 1 _ hv1_cd fun q => by
      have hfun : (fun t : ℝ => (q + t • e2 1) 1 /
          (1 + ((q + t • e2 1) 0 ^ 2 + (q + t • e2 1) 1 ^ 2))) =
          fun t => (q 1 + t) / (1 + (q 0 ^ 2 + (q 1 + t) ^ 2)) := by
        funext t; have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
        have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hD : HasDerivAt (fun t : ℝ => 1 + (q 0 ^ 2 + (q 1 + t) ^ 2)) (2 * (q 1 + 0)) 0 := by
        simpa using ((hy.pow 2).const_add (q 0 ^ 2)).const_add (1 : ℝ)
      refine (hy.div hD (by simpa using (posBump_D1_pos q).ne')).congr_deriv ?_
      have hd1 := (posBump_D1_pos q).ne'
      simp only [add_zero]; field_simp [hd1]; ring
  have dwh_0 : d2 0 (fun q : R2 => Real.exp (-(1 / 1000 : ℝ) *
      Real.log (1 + (q 0 ^ 2 + q 1 ^ 2)))) =
      fun q => (-1 / 500 : ℝ) * (Real.exp (-(1 / 1000 : ℝ) * Real.log (1 + (q 0 ^ 2 + q 1 ^ 2))) *
        (q 0 / (1 + (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 0 _ hwh_cd fun q => by
      have hfun : (fun t : ℝ => Real.exp (-(1 / 1000 : ℝ) *
          Real.log (1 + ((q + t • e2 0) 0 ^ 2 + (q + t • e2 0) 1 ^ 2)))) =
          fun t => Real.exp (-(1 / 1000 : ℝ) * Real.log (1 + ((q 0 + t) ^ 2 + q 1 ^ 2))) := by
        funext t; have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
        have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hD : HasDerivAt (fun t : ℝ => 1 + ((q 0 + t) ^ 2 + q 1 ^ 2)) (2 * (q 0 + 0)) 0 := by
        simpa using ((hx.pow 2).add_const (q 1 ^ 2)).const_add (1 : ℝ)
      have hd := ((hD.log (by simpa using (posBump_D1_pos q).ne')).const_mul (-(1 / 1000 : ℝ))).exp
      refine hd.congr_deriv ?_
      have hd1 := (posBump_D1_pos q).ne'
      simp only [add_zero]; field_simp [hd1]; ring
  have dwh_1 : d2 1 (fun q : R2 => Real.exp (-(1 / 1000 : ℝ) *
      Real.log (1 + (q 0 ^ 2 + q 1 ^ 2)))) =
      fun q => (-1 / 500 : ℝ) * (Real.exp (-(1 / 1000 : ℝ) * Real.log (1 + (q 0 ^ 2 + q 1 ^ 2))) *
        (q 1 / (1 + (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 1 _ hwh_cd fun q => by
      have hfun : (fun t : ℝ => Real.exp (-(1 / 1000 : ℝ) *
          Real.log (1 + ((q + t • e2 1) 0 ^ 2 + (q + t • e2 1) 1 ^ 2)))) =
          fun t => Real.exp (-(1 / 1000 : ℝ) * Real.log (1 + (q 0 ^ 2 + (q 1 + t) ^ 2))) := by
        funext t; have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
        have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hD : HasDerivAt (fun t : ℝ => 1 + (q 0 ^ 2 + (q 1 + t) ^ 2)) (2 * (q 1 + 0)) 0 := by
        simpa using ((hy.pow 2).const_add (q 0 ^ 2)).const_add (1 : ℝ)
      have hd := ((hD.log (by simpa using (posBump_D1_pos q).ne')).const_mul (-(1 / 1000 : ℝ))).exp
      refine hd.congr_deriv ?_
      have hd1 := (posBump_D1_pos q).ne'
      simp only [add_zero]; field_simp [hd1]; ring
  have db_0 : d2 0 (fun q : R2 => 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (-20 : ℝ) * ((1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
        (10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 0 _ hb_cd fun q => by
      have hfun : (fun t : ℝ => 1 / (1 + 100 * ((q + t • e2 0) 0 ^ 2 + (q + t • e2 0) 1 ^ 2))) =
          fun t => 1 / (1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2)) := by
        funext t; have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
        have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hD : HasDerivAt (fun t : ℝ => 1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2))
          (100 * (2 * (q 0 + 0))) 0 := by
        simpa using (((hx.pow 2).add_const (q 1 ^ 2)).const_mul (100 : ℝ)).const_add (1 : ℝ)
      refine ((hasDerivAt_const 0 (1 : ℝ)).div hD
        (by simpa using (posBump_D2_pos q).ne')).congr_deriv ?_
      have hd2 := (posBump_D2_pos q).ne'
      simp only [add_zero, zero_mul, zero_sub]; field_simp [hd2]; ring
  have db_1 : d2 1 (fun q : R2 => 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (-20 : ℝ) * ((1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
        (10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 1 _ hb_cd fun q => by
      have hfun : (fun t : ℝ => 1 / (1 + 100 * ((q + t • e2 1) 0 ^ 2 + (q + t • e2 1) 1 ^ 2))) =
          fun t => 1 / (1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2)) := by
        funext t; have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
        have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hD : HasDerivAt (fun t : ℝ => 1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2))
          (100 * (2 * (q 1 + 0))) 0 := by
        simpa using (((hy.pow 2).const_add (q 0 ^ 2)).const_mul (100 : ℝ)).const_add (1 : ℝ)
      refine ((hasDerivAt_const 0 (1 : ℝ)).div hD
        (by simpa using (posBump_D2_pos q).ne')).congr_deriv ?_
      have hd2 := (posBump_D2_pos q).ne'
      simp only [add_zero, zero_mul, zero_sub]; field_simp [hd2]; ring
  have du0_0 : d2 0 (fun q : R2 => 10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (10 : ℝ) * (1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) +
        (-20 : ℝ) * ((10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
          (10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 0 _ hu0_cd fun q => by
      have hfun : (fun t : ℝ => 10 * (q + t • e2 0) 0 /
          (1 + 100 * ((q + t • e2 0) 0 ^ 2 + (q + t • e2 0) 1 ^ 2))) =
          fun t => (10 * (q 0 + t)) / (1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2)) := by
        funext t; have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
        have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hD : HasDerivAt (fun t : ℝ => 1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2))
          (100 * (2 * (q 0 + 0))) 0 := by
        simpa using (((hx.pow 2).add_const (q 1 ^ 2)).const_mul (100 : ℝ)).const_add (1 : ℝ)
      refine ((hx.const_mul (10 : ℝ)).div hD (by simpa using (posBump_D2_pos q).ne')).congr_deriv ?_
      have hd2 := (posBump_D2_pos q).ne'
      simp only [add_zero]; field_simp [hd2]; ring
  have du0_1 : d2 1 (fun q : R2 => 10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (-20 : ℝ) * ((10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
        (10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 1 _ hu0_cd fun q => by
      have hfun : (fun t : ℝ => 10 * (q + t • e2 1) 0 /
          (1 + 100 * ((q + t • e2 1) 0 ^ 2 + (q + t • e2 1) 1 ^ 2))) =
          fun t => (10 * q 0) / (1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2)) := by
        funext t; have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
        have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hD : HasDerivAt (fun t : ℝ => 1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2))
          (100 * (2 * (q 1 + 0))) 0 := by
        simpa using (((hy.pow 2).const_add (q 0 ^ 2)).const_mul (100 : ℝ)).const_add (1 : ℝ)
      refine ((hasDerivAt_const 0 (10 * q 0)).div hD
        (by simpa using (posBump_D2_pos q).ne')).congr_deriv ?_
      have hd2 := (posBump_D2_pos q).ne'
      simp only [add_zero, zero_mul, zero_sub]; field_simp [hd2]; ring
  have du1_0 : d2 0 (fun q : R2 => 10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (-20 : ℝ) * ((10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
        (10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 0 _ hu1_cd fun q => by
      have hfun : (fun t : ℝ => 10 * (q + t • e2 0) 1 /
          (1 + 100 * ((q + t • e2 0) 0 ^ 2 + (q + t • e2 0) 1 ^ 2))) =
          fun t => (10 * q 1) / (1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2)) := by
        funext t; have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
        have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hD : HasDerivAt (fun t : ℝ => 1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2))
          (100 * (2 * (q 0 + 0))) 0 := by
        simpa using (((hx.pow 2).add_const (q 1 ^ 2)).const_mul (100 : ℝ)).const_add (1 : ℝ)
      refine ((hasDerivAt_const 0 (10 * q 1)).div hD
        (by simpa using (posBump_D2_pos q).ne')).congr_deriv ?_
      have hd2 := (posBump_D2_pos q).ne'
      simp only [add_zero, zero_mul, zero_sub]; field_simp [hd2]; ring
  have du1_1 : d2 1 (fun q : R2 => 10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) =
      fun q => (10 : ℝ) * (1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) +
        (-20 : ℝ) * ((10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
          (10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)))) :=
    hd2_of _ 1 _ hu1_cd fun q => by
      have hfun : (fun t : ℝ => 10 * (q + t • e2 1) 1 /
          (1 + 100 * ((q + t • e2 1) 0 ^ 2 + (q + t • e2 1) 1 ^ 2))) =
          fun t => (10 * (q 1 + t)) / (1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2)) := by
        funext t; have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
        have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hD : HasDerivAt (fun t : ℝ => 1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2))
          (100 * (2 * (q 1 + 0))) 0 := by
        simpa using (((hy.pow 2).const_add (q 0 ^ 2)).const_mul (100 : ℝ)).const_add (1 : ℝ)
      refine ((hy.const_mul (10 : ℝ)).div hD (by simpa using (posBump_D2_pos q).ne')).congr_deriv ?_
      have hd2 := (posBump_D2_pos q).ne'
      simp only [add_zero]; field_simp [hd2]; ring
  have dwb_0 : d2 0 (fun q : R2 => Real.exp (-(1 / 50000 : ℝ) /
      (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2)) =
      fun q => (1 / 1250 : ℝ) * (((1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
        (1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)))) *
        ((10 * q 0 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
          Real.exp (-(1 / 50000 : ℝ) / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2))) :=
    hd2_of _ 0 _ hwb_cd fun q => by
      have hfun : (fun t : ℝ => Real.exp (-(1 / 50000 : ℝ) /
          (1 + 100 * ((q + t • e2 0) 0 ^ 2 + (q + t • e2 0) 1 ^ 2)) ^ 2)) =
          fun t => Real.exp (-(1 / 50000 : ℝ) / (1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2)) ^ 2) := by
        funext t; have h0 : (q + t • e2 0) 0 = q 0 + t := by simp [e2]
        have h1 : (q + t • e2 0) 1 = q 1 := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hx : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hD : HasDerivAt (fun t : ℝ => 1 + 100 * ((q 0 + t) ^ 2 + q 1 ^ 2))
          (100 * (2 * (q 0 + 0))) 0 := by
        simpa using (((hx.pow 2).add_const (q 1 ^ 2)).const_mul (100 : ℝ)).const_add (1 : ℝ)
      have hd := ((hasDerivAt_const 0 (-(1 / 50000 : ℝ))).div (hD.pow 2)
        (pow_ne_zero 2 (by simpa using (posBump_D2_pos q).ne'))).exp
      refine hd.congr_deriv ?_
      have hd2 := (posBump_D2_pos q).ne'
      simp only [Pi.div_apply, Pi.pow_apply, add_zero, zero_mul, zero_sub]
      field_simp [hd2]; ring
  have dwb_1 : d2 1 (fun q : R2 => Real.exp (-(1 / 50000 : ℝ) /
      (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2)) =
      fun q => (1 / 1250 : ℝ) * (((1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
        (1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)))) *
        ((10 * q 1 / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2))) *
          Real.exp (-(1 / 50000 : ℝ) / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2))) :=
    hd2_of _ 1 _ hwb_cd fun q => by
      have hfun : (fun t : ℝ => Real.exp (-(1 / 50000 : ℝ) /
          (1 + 100 * ((q + t • e2 1) 0 ^ 2 + (q + t • e2 1) 1 ^ 2)) ^ 2)) =
          fun t => Real.exp (-(1 / 50000 : ℝ) / (1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2)) ^ 2) := by
        funext t; have h0 : (q + t • e2 1) 0 = q 0 := by simp [e2]
        have h1 : (q + t • e2 1) 1 = q 1 + t := by simp [e2]
        rw [h0, h1]
      rw [hfun]
      have hy : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 :=
        by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hD : HasDerivAt (fun t : ℝ => 1 + 100 * (q 0 ^ 2 + (q 1 + t) ^ 2))
          (100 * (2 * (q 1 + 0))) 0 := by
        simpa using (((hy.pow 2).const_add (q 0 ^ 2)).const_mul (100 : ℝ)).const_add (1 : ℝ)
      have hd := ((hasDerivAt_const 0 (-(1 / 50000 : ℝ))).div (hD.pow 2)
        (pow_ne_zero 2 (by simpa using (posBump_D2_pos q).ne'))).exp
      refine hd.congr_deriv ?_
      have hd2 := (posBump_D2_pos q).ne'
      simp only [Pi.div_apply, Pi.pow_apply, add_zero, zero_mul, zero_sub]
      field_simp [hd2]; ring
  -- Induction on `n : ℕ`:
  intro n
  induction n with
  | zero =>
    have mk0 : ∀ (f : R2 → ℝ), ContDiff ℝ ⊤ f → (∀ q, |f q| ≤ 1) → IsBoundedContDiff 0 f := by
      intro f hf hb
      refine ⟨hf.of_le le_top, fun k hk => ⟨1, fun q => ?_⟩⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hb q
    exact ⟨mk0 _ hh0_cd hh0_0, mk0 _ hv0_cd hv0_0, mk0 _ hv1_cd hv1_0, mk0 _ hwh_cd hwh_0,
      mk0 _ hb_cd hb_0, mk0 _ hu0_cd hu0_0, mk0 _ hu1_cd hu1_0, mk0 _ hwb_cd hwb_0⟩
  | succ m ih =>
    obtain ⟨ih0, iv0, iv1, iwh, ib, iu0, iu1, iwb⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isBoundedContDiff_R2_succ ⟨1, hh0_0⟩ (hh0_cd.of_le le_top)
        (by rw [dh0_0]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul ih0 iv0))
        (by rw [dh0_1]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul ih0 iv1))
    · exact isBoundedContDiff_R2_succ ⟨1, hv0_0⟩ (hv0_cd.of_le le_top)
        (by
          rw [dv0_0]
          exact isBoundedContDiff_R2_add ih0
            (isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iv0 iv0)))
        (by rw [dv0_1]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iv0 iv1))
    · exact isBoundedContDiff_R2_succ ⟨1, hv1_0⟩ (hv1_cd.of_le le_top)
        (by rw [dv1_0]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iv0 iv1))
        (by
          rw [dv1_1]
          exact isBoundedContDiff_R2_add ih0
            (isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iv1 iv1)))
    · exact isBoundedContDiff_R2_succ ⟨1, hwh_0⟩ (hwh_cd.of_le le_top)
        (by rw [dwh_0]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iwh iv0))
        (by rw [dwh_1]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iwh iv1))
    · exact isBoundedContDiff_R2_succ ⟨1, hb_0⟩ (hb_cd.of_le le_top)
        (by rw [db_0]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul ib iu0))
        (by rw [db_1]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul ib iu1))
    · exact isBoundedContDiff_R2_succ ⟨1, hu0_0⟩ (hu0_cd.of_le le_top)
        (by
          rw [du0_0]
          exact isBoundedContDiff_R2_add (isBoundedContDiff_R2_const_mul _ ib)
            (isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iu0 iu0)))
        (by rw [du0_1]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iu0 iu1))
    · exact isBoundedContDiff_R2_succ ⟨1, hu1_0⟩ (hu1_cd.of_le le_top)
        (by rw [du1_0]; exact isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iu0 iu1))
        (by
          rw [du1_1]
          exact isBoundedContDiff_R2_add (isBoundedContDiff_R2_const_mul _ ib)
            (isBoundedContDiff_R2_const_mul _ (isBoundedContDiff_R2_mul iu1 iu1)))
    · exact isBoundedContDiff_R2_succ ⟨1, hwb_0⟩ (hwb_cd.of_le le_top)
        (by
          rw [dwb_0]
          exact isBoundedContDiff_R2_const_mul _
            (isBoundedContDiff_R2_mul (isBoundedContDiff_R2_mul ib ib)
              (isBoundedContDiff_R2_mul iu0 iwb)))
        (by
          rw [dwb_1]
          exact isBoundedContDiff_R2_const_mul _
            (isBoundedContDiff_R2_mul (isBoundedContDiff_R2_mul ib ib)
              (isBoundedContDiff_R2_mul iu1 iwb)))

/-- **Strict Geodesic Square Convexity of `posBumpConfFactor` for EVERY `a ≥ 1/2`:**
on any side `|x| ≥ a ≥ 1/2` or `|y| ≥ a ≥ 1/2`, we have `r² ≥ 1/4`, where
`(1 + 100 r²)³ > 4 (1 + r²)`, so `μ'(r²) > 0` and every boundary-tangent geodesic accelerates
strictly outward! -/
theorem posBumpConfFactor_convex_square (a : ℝ) (ha : 1 / 2 ≤ a)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField posBumpConfFactor p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField posBumpConfFactor)) :
    IsGeodesicallyConvexSquare a hM hK := by
  have ha_pos : 0 < a := by linarith
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  let γ : ℝ → R3 := fun s => geodesicFlow2D hM hK s p
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  have hxd : ∀ s, HasDerivAt x (Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.cos (θ s)) s :=
    fun s => by
      have hd :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
          (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, x, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y (Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.sin (θ s)) s :=
    fun s => by
      have hd :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
          (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, y, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-posBumpConfFactor (xy2 (γ s))) *
      (-d2 0 posBumpConfFactor (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 posBumpConfFactor (xy2 (γ s)) * Real.cos (θ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hμd : ∀ s, HasDerivAt (fun τ => posBumpConfFactor (xy2 (γ τ)))
      (Real.exp (-posBumpConfFactor (xy2 (γ s))) *
        (d2 0 posBumpConfFactor (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 posBumpConfFactor (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y, e2]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      (posBumpConfFactor_contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  have hxdd_crit : ∀ s, Real.cos (θ s) = 0 →
      HasDerivAt (fun τ => Real.exp (-posBumpConfFactor (xy2 (γ τ))) * Real.cos (θ τ))
        (Real.exp (-2 * posBumpConfFactor (xy2 (γ s))) * d2 0 posBumpConfFactor (xy2 (γ s))) s := by
    intro s hcos0
    have hsin2 : Real.sin (θ s) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (θ s); rw [hcos0] at this; linarith
    have hd1 := ((hμd s).neg.exp).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))
    refine hd1.congr_deriv ?_
    simp only [Pi.neg_apply, Function.comp_apply]
    rw [hcos0]
    have hexp2 : Real.exp (-posBumpConfFactor (xy2 (γ s))) *
        Real.exp (-posBumpConfFactor (xy2 (γ s))) =
        Real.exp (-2 * posBumpConfFactor (xy2 (γ s))) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (d2 0 posBumpConfFactor (xy2 (γ s)) * Real.sin (θ s) ^ 2) * hexp2 +
      (Real.exp (-2 * posBumpConfFactor (xy2 (γ s))) * d2 0 posBumpConfFactor (xy2 (γ s))) * hsin2
  have hydd_crit : ∀ s, Real.sin (θ s) = 0 →
      HasDerivAt (fun τ => Real.exp (-posBumpConfFactor (xy2 (γ τ))) * Real.sin (θ τ))
        (Real.exp (-2 * posBumpConfFactor (xy2 (γ s))) * d2 1 posBumpConfFactor (xy2 (γ s))) s := by
    intro s hsin0
    have hcos2 : Real.cos (θ s) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (θ s); rw [hsin0] at this; linarith
    have hd1 := ((hμd s).neg.exp).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))
    refine hd1.congr_deriv ?_
    simp only [Pi.neg_apply, Function.comp_apply]
    rw [hsin0]
    have hexp2 : Real.exp (-posBumpConfFactor (xy2 (γ s))) *
        Real.exp (-posBumpConfFactor (xy2 (γ s))) =
        Real.exp (-2 * posBumpConfFactor (xy2 (γ s))) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (d2 1 posBumpConfFactor (xy2 (γ s)) * Real.cos (θ s) ^ 2) * hexp2 +
      (Real.exp (-2 * posBumpConfFactor (xy2 (γ s))) * d2 1 posBumpConfFactor (xy2 (γ s))) * hcos2
  -- Key positivity of the radial slope `1/(500(1+r²)) - 1/(125(1+100r²)³) > 0` for `r² ≥ 1/4`:
  have hslope_pos : ∀ r2 : ℝ, (1 / 4 : ℝ) ≤ r2 →
      0 < 1 / (500 * (1 + r2)) - 1 / (125 * (1 + 100 * r2) ^ 3) := by
    intro r2 hr2
    have hD1 : 0 < 1 + r2 := by linarith
    have hD2 : 0 < 1 + 100 * r2 := by linarith
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hcube : 4 * (1 + r2) < (1 + 100 * r2) ^ 3 := by
      have hr2_nn : 0 ≤ r2 := by linarith
      have hpow : (1 + 100 * r2) ^ 3 = 1 + 300 * r2 + 30000 * r2 ^ 2 + 1000000 * r2 ^ 3 := by ring
      nlinarith [sq_nonneg r2, pow_nonneg hr2_nn 3]
    linarith
  have hmax_princ : ∀ (f f' : ℝ → ℝ),
      (∀ s, HasDerivAt f (f' s) s) →
      (∀ s, f' s = 0 → (a ≤ f s → ∃ d > 0, HasDerivAt f' d s) ∧
        (f s ≤ -a → ∃ d < 0, HasDerivAt f' d s)) →
      |f t₁| < a → |f t₂| < a → |f t| < a := by
    intro f f' hfd hcrit hf1 hf2
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hfd s).continuousAt
    rw [abs_lt]
    constructor
    · -- Lower bound: -a < f t
      obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_isMinOn
        ⟨t, ht1, ht2⟩ hfc.continuousOn
      have hmin_le : f s₀ ≤ f t := hs₀_min ⟨ht1, ht2⟩
      by_contra hle; push Not at hle
      have hfs₀_neg : f s₀ ≤ -a := by linarith
      have hs₀_ne1 : s₀ ≠ t₁ := fun h => by subst h; linarith [(abs_lt.mp hf1).1]
      have hs₀_ne2 : s₀ ≠ t₂ := fun h => by subst h; linarith [(abs_lt.mp hf2).1]
      have hs₀_int : s₀ ∈ Ioo t₁ t₂ :=
        ⟨lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne1), lt_of_le_of_ne hs₀_mem.2 hs₀_ne2⟩
      have hloc_min : IsLocalMin f s₀ :=
        hs₀_min.isLocalMin (Icc_mem_nhds hs₀_int.1 hs₀_int.2)
      have hderiv0 : f' s₀ = 0 := hloc_min.hasDerivAt_eq_zero (hfd s₀)
      obtain ⟨d, hd_neg, hdd⟩ := (hcrit s₀ hderiv0).2 hfs₀_neg
      -- f'(s₀) = 0, f''(s₀) < 0 ⇒ f' < 0 on (s₀, s₀+h) ⇒ f(s₀+h) < f(s₀)!
      have hev_neg : ∀ᶠ s in 𝓝[>] s₀, f' s < 0 := by
        have htend := hasDerivAt_iff_tendsto_slope.mp hdd
        have hlt := (tendsto_order.mp htend).2 0 hd_neg
        filter_upwards [hlt.filter_mono (nhdsWithin_mono s₀ fun s hs => ne_of_gt hs),
          self_mem_nhdsWithin] with s hs_sl hs_gt
        have hsub : 0 < s - s₀ := sub_pos.mpr hs_gt
        simp only [slope_def_field, hderiv0, sub_zero] at hs_sl
        exact (div_neg_iff.mp hs_sl).resolve_left (fun ⟨_, h⟩ => by linarith) |>.1
      obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
      obtain ⟨r, hr, hr_min⟩ := Metric.mem_nhds_iff.mp (hloc_min)
      set h := min (δ' / 2) (r / 2)
      have hh : 0 < h := lt_min (half_pos hδ') (half_pos hr)
      have hanti : StrictAntiOn f (Icc s₀ (s₀ + h)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc s₀ (s₀ + h)) hfc.continuousOn fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hfd s).deriv]
        refine hδ'_prop ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have : s - s₀ < h := by linarith [hs.2]
        exact this.trans_le ((min_le_left _ _).trans (by linarith))
      have hlt_min : f (s₀ + h) < f s₀ :=
        hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hge_min : f s₀ ≤ f (s₀ + h) := hr_min (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
        exact (min_le_right _ _).trans_lt (half_lt_self hr))
      linarith
    · -- Upper bound: f t < a (exact symmetric proof on -f!)
      obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_isMaxOn
        ⟨t, ht1, ht2⟩ hfc.continuousOn
      have hle_max : f t ≤ f s₀ := hs₀_max ⟨ht1, ht2⟩
      by_contra hge; push Not at hge
      have hfs₀_pos : a ≤ f s₀ := by linarith
      have hs₀_ne1 : s₀ ≠ t₁ := fun h => by subst h; linarith [(abs_lt.mp hf1).2]
      have hs₀_ne2 : s₀ ≠ t₂ := fun h => by subst h; linarith [(abs_lt.mp hf2).2]
      have hs₀_int : s₀ ∈ Ioo t₁ t₂ :=
        ⟨lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne1), lt_of_le_of_ne hs₀_mem.2 hs₀_ne2⟩
      have hloc_max : IsLocalMax f s₀ :=
        hs₀_max.isLocalMax (Icc_mem_nhds hs₀_int.1 hs₀_int.2)
      have hderiv0 : f' s₀ = 0 := hloc_max.hasDerivAt_eq_zero (hfd s₀)
      obtain ⟨d, hd_pos, hdd⟩ := (hcrit s₀ hderiv0).1 hfs₀_pos
      have hev_pos : ∀ᶠ s in 𝓝[>] s₀, 0 < f' s := by
        have htend := hasDerivAt_iff_tendsto_slope.mp hdd
        have hgt := (tendsto_order.mp htend).1 0 hd_pos
        filter_upwards [hgt.filter_mono (nhdsWithin_mono s₀ fun s hs => ne_of_gt hs),
          self_mem_nhdsWithin] with s hs_sl hs_gt
        have hsub : 0 < s - s₀ := sub_pos.mpr hs_gt
        simp only [slope_def_field, hderiv0, sub_zero] at hs_sl
        exact (div_pos_iff.mp hs_sl).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1
      obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
      obtain ⟨r, hr, hr_max⟩ := Metric.mem_nhds_iff.mp hloc_max
      set h := min (δ' / 2) (r / 2)
      have hh : 0 < h := lt_min (half_pos hδ') (half_pos hr)
      have hmono : StrictMonoOn f (Icc s₀ (s₀ + h)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc s₀ (s₀ + h)) hfc.continuousOn fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hfd s).deriv]
        refine hδ'_prop ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have : s - s₀ < h := by linarith [hs.2]
        exact this.trans_le ((min_le_left _ _).trans (by linarith))
      have hgt_max : f s₀ < f (s₀ + h) :=
        hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hle_max' : f (s₀ + h) ≤ f s₀ := hr_max (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
        exact (min_le_right _ _).trans_lt (half_lt_self hr))
      linarith
  constructor
  · refine hmax_princ x (fun s => Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.cos (θ s))
      hxd ?_ h10 h20
    intro s h0
    have hcos0 : Real.cos (θ s) = 0 := (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hdd := hxdd_crit s hcos0
    rw [d2_posBumpConfFactor_0] at hdd
    have hxy0 : xy2 (γ s) 0 = x s := by simp [xy2, mk2, x]
    have hxy1 : xy2 (γ s) 1 = y s := by simp [xy2, mk2, y]
    rw [hxy0, hxy1] at hdd
    have hfac : x s / (500 * (1 + (x s ^ 2 + y s ^ 2))) -
        x s / (125 * (1 + 100 * (x s ^ 2 + y s ^ 2)) ^ 3) =
        x s * (1 / (500 * (1 + (x s ^ 2 + y s ^ 2))) -
          1 / (125 * (1 + 100 * (x s ^ 2 + y s ^ 2)) ^ 3)) := by ring
    rw [hfac] at hdd
    refine ⟨fun hge => ⟨_, ?_, hdd⟩, fun hle => ⟨_, ?_, hdd⟩⟩
    · have hr2 : (1 / 4 : ℝ) ≤ x s ^ 2 + y s ^ 2 := by nlinarith [sq_nonneg (y s)]
      exact mul_pos (Real.exp_pos _) (mul_pos (by linarith) (hslope_pos _ hr2))
    · have hr2 : (1 / 4 : ℝ) ≤ x s ^ 2 + y s ^ 2 := by nlinarith [sq_nonneg (y s)]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _)
        (mul_neg_of_neg_of_pos (by linarith) (hslope_pos _ hr2))
  · refine hmax_princ y (fun s => Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.sin (θ s))
      hyd ?_ h11 h21
    intro s h0
    have hsin0 : Real.sin (θ s) = 0 := (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hdd := hydd_crit s hsin0
    rw [d2_posBumpConfFactor_1] at hdd
    have hxy0 : xy2 (γ s) 0 = x s := by simp [xy2, mk2, x]
    have hxy1 : xy2 (γ s) 1 = y s := by simp [xy2, mk2, y]
    rw [hxy0, hxy1] at hdd
    have hfac : y s / (500 * (1 + (x s ^ 2 + y s ^ 2))) -
        y s / (125 * (1 + 100 * (x s ^ 2 + y s ^ 2)) ^ 3) =
        y s * (1 / (500 * (1 + (x s ^ 2 + y s ^ 2))) -
          1 / (125 * (1 + 100 * (x s ^ 2 + y s ^ 2)) ^ 3)) := by ring
    rw [hfac] at hdd
    refine ⟨fun hge => ⟨_, ?_, hdd⟩, fun hle => ⟨_, ?_, hdd⟩⟩
    · have hr2 : (1 / 4 : ℝ) ≤ x s ^ 2 + y s ^ 2 := by nlinarith [sq_nonneg (x s)]
      exact mul_pos (Real.exp_pos _) (mul_pos (by linarith) (hslope_pos _ hr2))
    · have hr2 : (1 / 4 : ℝ) ≤ x s ^ 2 + y s ^ 2 := by nlinarith [sq_nonneg (x s)]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _)
        (mul_neg_of_neg_of_pos (by linarith) (hslope_pos _ hr2))

/-- Algebraic identity for radial conformal `R''(s)` with slope `α`:
`(E * (-α (x c + y s) * E) * (x c + y s) + E * (E * c * c + x * (-s) * E * α (-x s + y c) +
E * s * s + y * c * E * α (-x s + y c))) = E² * (1 + α * ((-x s + y c)² - (x c + y s)²))`. -/
private lemma posBump_Rdd_alg (E α x y c s : ℝ) (hcs : s ^ 2 + c ^ 2 = 1) :
    -(E * (α * x * c + α * y * s)) * E * (x * c + y * s) +
      E * (E * c * c + x * (-s * (E * (-α * x * s + α * y * c))) +
        (E * s * s + y * (c * (E * (-α * x * s + α * y * c))))) =
    (E * E) * (1 + α * ((-x * s + y * c) ^ 2 - (x * c + y * s) ^ 2)) := by
  linear_combination (E * E) * hcs

/-- Elementary 1D midpoint convexity inequality for functions with `R'' ≥ c₀` on `uIcc 0 t`:
`R(t/2) + c₀ * t² / 8 ≤ (1/2) * (R 0 + R t)`. Extracted with opaque `R, R'` so `isDefEq` never
unfolds `geodesicFlow2D`. -/
private lemma posBump_quad_midpoint_le (R R' : ℝ → ℝ) (c₀ t : ℝ)
    (hRd : ∀ s, HasDerivAt R (R' s) s) (hRc : Continuous R')
    (hRdd : ∀ s ∈ uIcc 0 t, ∃ d : ℝ, c₀ ≤ d ∧ HasDerivAt R' d s) :
    R (t / 2) + c₀ * t ^ 2 / 8 ≤ (1 / 2) * (R 0 + R t) := by
  let g : ℝ → ℝ := fun s => R s - (c₀ / 2) * s * (s - t)
  let g' : ℝ → ℝ := fun s => R' s - (c₀ / 2) * (2 * s - t)
  have hgd : ∀ s, HasDerivAt g (g' s) s := fun s => by
    have hq : HasDerivAt (fun τ : ℝ => (c₀ / 2) * τ * (τ - t)) ((c₀ / 2) * (2 * s - t)) s := by
      have h := ((hasDerivAt_id s).const_mul (c₀ / 2)).mul ((hasDerivAt_id s).sub_const t)
      refine h.congr_deriv ?_; simp only [id_eq]; ring
    exact (hRd s).sub hq
  have hg'_cont : Continuous g' :=
    hRc.sub (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const))
  have hg'_mono : MonotoneOn g' (uIcc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_uIcc 0 t) hg'_cont.continuousOn
      (fun s hs => by
        obtain ⟨d, _, hd⟩ := hRdd s (interior_subset hs)
        exact (hd.sub (((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul
          (c₀ / 2))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        obtain ⟨d, hd_ge, hd⟩ := hRdd s (interior_subset hs)
        have hdd : HasDerivAt g' (d - c₀) s :=
          (hd.sub (((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul (c₀ / 2))).congr_deriv
            (by ring)
        rw [hdd.deriv]; linarith)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hgd s).continuousAt
  have hg_mid : g (t / 2) ≤ (1 / 2) * (g 0 + g t) := by
    rcases lt_trichotomy 0 t with h0t | rfl | ht0
    · obtain ⟨c₁, hc₁, hmv1⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (0 : ℝ) < t / 2)
        hgc.continuousOn (fun s _ => hgd s)
      obtain ⟨c₂, hc₂, hmv2⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t / 2 < t)
        hgc.continuousOn (fun s _ => hgd s)
      have hle : g' c₁ ≤ g' c₂ := hg'_mono
        (by rw [uIcc_of_le h0t.le]; exact ⟨hc₁.1.le, by linarith [hc₁.2]⟩)
        (by rw [uIcc_of_le h0t.le]; exact ⟨by linarith [hc₂.1], hc₂.2.le⟩)
        (hc₁.2.trans hc₂.1).le
      rw [hmv1, hmv2] at hle
      have hsub1 : t / 2 - 0 = t / 2 := by ring
      have hsub2 : t - t / 2 = t / 2 := by ring
      rw [hsub1, hsub2, div_le_div_iff_of_pos_right (half_pos h0t)] at hle
      linarith
    · rw [zero_div]; linarith
    · obtain ⟨c₁, hc₁, hmv1⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t < t / 2)
        hgc.continuousOn (fun s _ => hgd s)
      obtain ⟨c₂, hc₂, hmv2⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t / 2 < 0)
        hgc.continuousOn (fun s _ => hgd s)
      have hle : g' c₁ ≤ g' c₂ := hg'_mono
        (by rw [uIcc_of_ge ht0.le]; exact ⟨hc₁.1.le, by linarith [hc₁.2]⟩)
        (by rw [uIcc_of_ge ht0.le]; exact ⟨by linarith [hc₂.1], hc₂.2.le⟩)
        (hc₁.2.trans hc₂.1).le
      rw [hmv1, hmv2] at hle
      have hsub1 : t / 2 - t = -(t / 2) := by ring
      have hsub2 : 0 - t / 2 = -(t / 2) := by ring
      rw [hsub1, hsub2, div_le_div_iff_of_pos_right (by linarith)] at hle
      linarith
  have hg0 : g 0 = R 0 := by dsimp only [g]; ring
  have hgt : g t = R t := by dsimp only [g]; ring
  have hgm : g (t / 2) = R (t / 2) + c₀ * t ^ 2 / 8 := by dsimp only [g]; ring
  linarith

/-- Pointwise radial lower bound `e^{-2μ(x,y)} (1 + α (u_⊥² - u_∥²)) ≥ 3/4` on `[-1, 1]²`. -/
private lemma posBump_Rdd_lower_bound (x y θ : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    let r2 : ℝ := x ^ 2 + y ^ 2
    let α : ℝ := 1 / (500 * (1 + r2)) - 1 / (125 * (1 + 100 * r2) ^ 3)
    let u_par : ℝ := x * Real.cos θ + y * Real.sin θ
    let u_perp : ℝ := -x * Real.sin θ + y * Real.cos θ
    (3 / 4 : ℝ) ≤ Real.exp (-2 * posBumpConfFactor (mk2 x y)) *
      (1 + α * (u_perp ^ 2 - u_par ^ 2)) := by
  intro r2 α u_par u_perp
  have hr2_le : r2 ≤ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
    dsimp only [r2]; linarith
  have hr2_nn : 0 ≤ r2 := by dsimp only [r2]; positivity
  have hlog_le : Real.log (1 + r2) ≤ r2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + r2); linarith
  have hμ_le : posBumpConfFactor (mk2 x y) ≤ 1 / 200 := by
    unfold posBumpConfFactor
    have hm0 : (mk2 x y) 0 = x := by simp [mk2]
    have hm1 : (mk2 x y) 1 = y := by simp [mk2]
    rw [hm0, hm1]
    have hD2_ge : (1 : ℝ) ≤ (1 + 100 * r2) ^ 2 := one_le_pow₀ (by linarith)
    have hb_le : (1 / 50000 : ℝ) / (1 + 100 * r2) ^ 2 ≤ 1 / 50000 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    change (1 / 1000 : ℝ) * Real.log (1 + r2) + (1 / 50000 : ℝ) / (1 + 100 * r2) ^ 2 ≤ 1 / 200
    linarith
  have hexp_ge : (99 / 100 : ℝ) ≤ Real.exp (-2 * posBumpConfFactor (mk2 x y)) := by
    have := Real.add_one_le_exp (-2 * posBumpConfFactor (mk2 x y))
    linarith
  have hup_sum : u_perp ^ 2 + u_par ^ 2 = r2 := by
    dsimp only [u_perp, u_par, r2]
    linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq θ
  have hdiff_abs : |u_perp ^ 2 - u_par ^ 2| ≤ r2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u_perp, sq_nonneg u_par]
  have hαr_le : |α| * r2 ≤ 1 / 100 := by
    have h1 : 0 ≤ 1 / (500 * (1 + r2)) := by positivity
    have h2 : 0 ≤ 1 / (125 * (1 + 100 * r2) ^ 3) := by positivity
    have hα_abs : |α| ≤ 1 / (500 * (1 + r2)) + 1 / (125 * (1 + 100 * r2) ^ 3) := by
      dsimp only [α]
      calc |1 / (500 * (1 + r2)) - 1 / (125 * (1 + 100 * r2) ^ 3)|
          ≤ |1 / (500 * (1 + r2))| + |1 / (125 * (1 + 100 * r2) ^ 3)| := abs_sub _ _
        _ = 1 / (500 * (1 + r2)) + 1 / (125 * (1 + 100 * r2) ^ 3) := by
            rw [abs_of_nonneg h1, abs_of_nonneg h2]
    have ht1 : r2 / (500 * (1 + r2)) ≤ 1 / 500 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hD2_ge : 1 + 100 * r2 ≤ (1 + 100 * r2) ^ 3 := by
      have : (1 : ℝ) ≤ (1 + 100 * r2) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    have ht2 : r2 / (125 * (1 + 100 * r2) ^ 3) ≤ 1 / 12500 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hα_abs hr2_nn
    have hsum : (1 / (500 * (1 + r2)) + 1 / (125 * (1 + 100 * r2) ^ 3)) * r2 =
        r2 / (500 * (1 + r2)) + r2 / (125 * (1 + 100 * r2) ^ 3) := by ring
    linarith
  have hprod_ge : -(1 / 100 : ℝ) ≤ α * (u_perp ^ 2 - u_par ^ 2) := by
    have hab : |α * (u_perp ^ 2 - u_par ^ 2)| ≤ 1 / 100 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hdiff_abs (abs_nonneg α)).trans hαr_le
    exact (abs_le.mp hab).1
  have hfac_ge : (99 / 100 : ℝ) ≤ 1 + α * (u_perp ^ 2 - u_par ^ 2) := by linarith
  have hmul_ge : (99 / 100 : ℝ) * (99 / 100 : ℝ) ≤
      Real.exp (-2 * posBumpConfFactor (mk2 x y)) * (1 + α * (u_perp ^ 2 - u_par ^ 2)) :=
    mul_le_mul hexp_ge hfac_ge (by positivity) (Real.exp_pos _).le
  linarith [hmul_ge]

/-- **Uniform Escape Time `T = 3` on `Q₁` for `posBumpConfFactor`:**
on `[-1, 1]²`, `R(s) = (1/2)(x² + y²)` satisfies `R''(s) ≥ 3/4`, so `3/32 * t² ≤ 5/8`,
forcing `|t| < 3`! (Zero transcendental approximations needed!) -/
theorem posBumpConfFactor_uniform_escape
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField posBumpConfFactor p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField posBumpConfFactor)) :
    HasUniformEscapeTime 1 3 hM hK := by
  set c₀ : ℝ := 3 / 4
  refine ⟨by norm_num, fun p hp0 hp1 t ht ⟨hin0, hin1⟩ => ?_⟩
  let γ : ℝ → R3 := fun s => geodesicFlow2D hM hK s p
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  have hstay : ∀ s ∈ uIcc 0 t, |x s| ≤ 1 ∧ |y s| ≤ 1 := fun s hs => by
    have hgt : ∀ a : ℝ, (1 : ℝ) < a → |x s| < a ∧ |y s| < a := fun a ha => by
      have hconv_a := posBumpConfFactor_convex_square a (by linarith) hM hK
      have h0x : |xy2 (geodesicFlow2D hM hK 0 p) 0| < a := by
        rw [geodesicFlow2D, odeGlobalFlow_zero]; exact hp0.trans_lt ha
      have h0y : |xy2 (geodesicFlow2D hM hK 0 p) 1| < a := by
        rw [geodesicFlow2D, odeGlobalFlow_zero]; exact hp1.trans_lt ha
      have htx : |xy2 (geodesicFlow2D hM hK t p) 0| < a := hin0.trans (by linarith)
      have hty : |xy2 (geodesicFlow2D hM hK t p) 1| < a := hin1.trans (by linarith)
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hs; exact hconv_a p 0 t s hs.1 hs.2 h0x h0y htx hty
      · rw [uIcc_of_ge ht0] at hs; exact hconv_a p t 0 s hs.1 hs.2 htx hty h0x h0y
    exact ⟨le_of_forall_pos_le_add fun δ hδ => (hgt (1 + δ) (by linarith)).1.le,
      le_of_forall_pos_le_add fun δ hδ => (hgt (1 + δ) (by linarith)).2.le⟩
  let R : ℝ → ℝ := fun s => (1 / 2) * (x s ^ 2 + y s ^ 2)
  let R' : ℝ → ℝ := fun s => Real.exp (-posBumpConfFactor (xy2 (γ s))) *
    (x s * Real.cos (θ s) + y s * Real.sin (θ s))
  have hxd : ∀ s, HasDerivAt x (Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.cos (θ s)) s :=
    fun s => by
      have hd :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
          (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, x, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y (Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.sin (θ s)) s :=
    fun s => by
      have hd :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
          (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, y, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-posBumpConfFactor (xy2 (γ s))) *
      (-d2 0 posBumpConfFactor (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 posBumpConfFactor (xy2 (γ s)) * Real.cos (θ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hμd : ∀ s, HasDerivAt (fun τ => posBumpConfFactor (xy2 (γ τ)))
      (Real.exp (-posBumpConfFactor (xy2 (γ s))) *
        (d2 0 posBumpConfFactor (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 posBumpConfFactor (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y, e2]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-posBumpConfFactor (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      (posBumpConfFactor_contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  have hRd : ∀ s, HasDerivAt R (R' s) s := fun s => by
    have h := (((hxd s).pow 2).add ((hyd s).pow 2)).const_mul (1 / 2)
    refine h.congr_deriv ?_; dsimp only [R']; ring
  have hRdd_ge : ∀ s ∈ uIcc 0 t, ∃ d : ℝ, c₀ ≤ d ∧ HasDerivAt R' d s := by
    intro s hs
    have h1 := ((hμd s).neg.exp).mul
      (((hxd s).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))).add
        ((hyd s).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))))
    set r2 : ℝ := x s ^ 2 + y s ^ 2
    set α : ℝ := 1 / (500 * (1 + r2)) - 1 / (125 * (1 + 100 * r2) ^ 3)
    set u_par : ℝ := x s * Real.cos (θ s) + y s * Real.sin (θ s)
    set u_perp : ℝ := -x s * Real.sin (θ s) + y s * Real.cos (θ s)
    have hval : HasDerivAt R' (Real.exp (-2 * posBumpConfFactor (xy2 (γ s))) *
        (1 + α * (u_perp ^ 2 - u_par ^ 2))) s := by
      refine h1.congr_deriv ?_
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      rw [d2_posBumpConfFactor_0, d2_posBumpConfFactor_1]
      have hxy0 : xy2 (γ s) 0 = x s := by simp [xy2, mk2, x]
      have hxy1 : xy2 (γ s) 1 = y s := by simp [xy2, mk2, y]
      rw [hxy0, hxy1]
      have hexp2 : Real.exp (-posBumpConfFactor (xy2 (γ s))) *
          Real.exp (-posBumpConfFactor (xy2 (γ s))) =
          Real.exp (-2 * posBumpConfFactor (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp2]
      have hd0_eq : x s / (500 * (1 + (x s ^ 2 + y s ^ 2))) -
          x s / (125 * (1 + 100 * (x s ^ 2 + y s ^ 2)) ^ 3) = α * x s := by dsimp only [α, r2]; ring
      have hd1_eq : y s / (500 * (1 + (x s ^ 2 + y s ^ 2))) -
          y s / (125 * (1 + 100 * (x s ^ 2 + y s ^ 2)) ^ 3) = α * y s := by dsimp only [α, r2]; ring
      rw [hd0_eq, hd1_eq]
      have halg := posBump_Rdd_alg (Real.exp (-posBumpConfFactor (xy2 (γ s)))) α
        (x s) (y s) (Real.cos (θ s)) (Real.sin (θ s)) (Real.sin_sq_add_cos_sq (θ s))
      linarith
    refine ⟨_, ?_, hval⟩
    obtain ⟨hxs, hys⟩ := hstay s hs
    have hxy_mk : xy2 (γ s) = mk2 (x s) (y s) := rfl
    rw [hxy_mk]
    exact posBump_Rdd_lower_bound (x s) (y s) (θ s) hxs hys
  have hRc : Continuous R' := by
    have hγc : Continuous γ := (odeGlobalFlow_continuous hM hK).comp
      (continuous_const.prodMk continuous_id)
    have hxc : Continuous x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hγc
    have hyc : Continuous y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hγc
    have hθc : Continuous θ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hγc
    exact (Real.continuous_exp.comp ((posBumpConfFactor_contDiff.continuous.comp
      (contDiff_xy2.continuous.comp hγc)).neg)).mul
      ((hxc.mul (Real.continuous_cos.comp hθc)).add (hyc.mul (Real.continuous_sin.comp hθc)))
  have hmid := posBump_quad_midpoint_le R R' c₀ t hRd hRc hRdd_ge
  have hR0 : R 0 ≤ 1 := by
    have h0 : |x 0| ≤ 1 := by simpa [x, γ, geodesicFlow2D, odeGlobalFlow_zero] using hp0
    have h1 : |y 0| ≤ 1 := by simpa [y, γ, geodesicFlow2D, odeGlobalFlow_zero] using hp1
    have hx0 : x 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h0]
    have hy0 : y 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
    change (1 / 2 : ℝ) * (x 0 ^ 2 + y 0 ^ 2) ≤ 1
    linarith
  have hRt : R t ≤ 1 / 4 := by
    have hx_in : |x t| < 1 / 2 := by simpa [x, γ, xy2, mk2] using hin0
    have hy_in : |y t| < 1 / 2 := by simpa [y, γ, xy2, mk2] using hin1
    have hxt : x t ^ 2 ≤ 1 / 4 := by nlinarith [abs_lt.mp hx_in]
    have hyt : y t ^ 2 ≤ 1 / 4 := by nlinarith [abs_lt.mp hy_in]
    change (1 / 2 : ℝ) * (x t ^ 2 + y t ^ 2) ≤ 1 / 4
    linarith
  have hR_nn : 0 ≤ R (t / 2) := by
    change (0 : ℝ) ≤ (1 / 2 : ℝ) * (x (t / 2) ^ 2 + y (t / 2) ^ 2)
    positivity
  have ht2_ge : (9 : ℝ) ≤ t ^ 2 := by rcases le_abs.mp ht with h | h <;> nlinarith
  have hmid' : R (t / 2) + (3 / 4 : ℝ) * t ^ 2 / 8 ≤ (1 / 2) * (R 0 + R t) := hmid
  linarith

/-- **Complete Flow Hypotheses for `posBumpConfFactor` on `Q₁`:**
packages `IsBoundedContDiff 3 (geodesicVecField posBumpConfFactor)`, strictly positive curvature
at the origin `1/100 < K_g(0, 0)`, global upper bound `K_g ≤ 2/125`, strict geodesic convexity on
`Q₁`, and uniform escape time `T = 3` (with `κ * T² = 18 / 125 < 1`!). -/
theorem posBumpConfFactor_satisfies_flow_hypotheses :
    ∃ (M K : ℝ≥0) (hM : ∀ p, ‖geodesicVecField posBumpConfFactor p‖ ≤ M)
      (hK : LipschitzWith K (geodesicVecField posBumpConfFactor)),
      IsBoundedContDiff 3 (geodesicVecField posBumpConfFactor) ∧
      (1 / 100 : ℝ) < gaussCurv2D posBumpConfFactor (mk2 0 0) ∧
      (∀ q : R2, gaussCurv2D posBumpConfFactor q ≤ 2 / 125) ∧
      IsGeodesicallyConvexSquare (1 / 2) hM hK ∧
      HasUniformEscapeTime 1 3 hM hK := by
  obtain ⟨_, hv0, hv1, hwh, hb, hu0, hu1, hwb⟩ := posBump_R2_generators_boundedContDiff 3
  -- Lift R2 generators to R3 via `xy2CLM : R3 →L[ℝ] R2`:
  let xy2CLM : R3 →L[ℝ] R2 :=
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ) (e2 0)) +
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ) (e2 1))
  have hxy2_eq : (xy2 : R3 → R2) = xy2CLM := funext fun p => by
    ext j; fin_cases j <;> simp [xy2, mk2, xy2CLM, e2]
  have lift : ∀ {f : R2 → ℝ}, IsBoundedContDiff 3 f →
      IsBoundedContDiff 3 (fun p : R3 => f (xy2 p)) :=
    fun {f} hf => by
      have : (fun p : R3 => f (xy2 p)) = f ∘ xy2CLM := funext fun p => by rw [hxy2_eq]; rfl
      rw [this]; exact isBoundedContDiff_comp_clm_right xy2CLM hf
  have hw_R3 : IsBoundedContDiff 3 (fun p : R3 => Real.exp (-posBumpConfFactor (xy2 p))) := by
    have heq : (fun p : R3 => Real.exp (-posBumpConfFactor (xy2 p))) =
        fun p => Real.exp (-(1 / 1000 : ℝ) * Real.log (1 + (xy2 p 0 ^ 2 + xy2 p 1 ^ 2))) *
          Real.exp (-(1 / 50000 : ℝ) / (1 + 100 * (xy2 p 0 ^ 2 + xy2 p 1 ^ 2)) ^ 2) := by
      funext p; unfold posBumpConfFactor; rw [← Real.exp_add]; congr 1; ring
    rw [heq]; exact isBoundedContDiff_R3_mul (lift hwh) (lift hwb)
  have hd0_R3 : IsBoundedContDiff 3 (fun p : R3 => d2 0 posBumpConfFactor (xy2 p)) := by
    have heq : (fun p : R3 => d2 0 posBumpConfFactor (xy2 p)) =
        fun p => (1 / 500 : ℝ) * (xy2 p 0 / (1 + (xy2 p 0 ^ 2 + xy2 p 1 ^ 2))) +
          (-(1 / 1250 : ℝ)) * (((1 / (1 + 100 * (xy2 p 0 ^ 2 + xy2 p 1 ^ 2))) *
            (1 / (1 + 100 * (xy2 p 0 ^ 2 + xy2 p 1 ^ 2)))) *
            (10 * xy2 p 0 / (1 + 100 * (xy2 p 0 ^ 2 + xy2 p 1 ^ 2)))) := by
      funext p; rw [d2_posBumpConfFactor_0]
      field_simp [(posBump_D1_pos (xy2 p)).ne', (posBump_D2_pos (xy2 p)).ne']; ring
    rw [heq]
    exact isBoundedContDiff_R3_add (isBoundedContDiff_R3_const_mul _ (lift hv0))
      (isBoundedContDiff_R3_const_mul _
        (isBoundedContDiff_R3_mul (isBoundedContDiff_R3_mul (lift hb) (lift hb)) (lift hu0)))
  have hd1_R3 : IsBoundedContDiff 3 (fun p : R3 => d2 1 posBumpConfFactor (xy2 p)) := by
    have heq : (fun p : R3 => d2 1 posBumpConfFactor (xy2 p)) =
        fun p => (1 / 500 : ℝ) * (xy2 p 1 / (1 + (xy2 p 0 ^ 2 + xy2 p 1 ^ 2))) +
          (-(1 / 1250 : ℝ)) * (((1 / (1 + 100 * (xy2 p 0 ^ 2 + xy2 p 1 ^ 2))) *
            (1 / (1 + 100 * (xy2 p 0 ^ 2 + xy2 p 1 ^ 2)))) *
            (10 * xy2 p 1 / (1 + 100 * (xy2 p 0 ^ 2 + xy2 p 1 ^ 2)))) := by
      funext p; rw [d2_posBumpConfFactor_1]
      field_simp [(posBump_D1_pos (xy2 p)).ne', (posBump_D2_pos (xy2 p)).ne']; ring
    rw [heq]
    exact isBoundedContDiff_R3_add (isBoundedContDiff_R3_const_mul _ (lift hv1))
      (isBoundedContDiff_R3_const_mul _
        (isBoundedContDiff_R3_mul (isBoundedContDiff_R3_mul (lift hb) (lift hb)) (lift hu1)))
  -- Bounded `C³` regularity of `cos (p 2)` and `sin (p 2)`:
  have htrig : ∀ n : ℕ, IsBoundedContDiff n (fun p : R3 => Real.cos (p 2)) ∧
      IsBoundedContDiff n (fun p : R3 => Real.sin (p 2)) := by
    let p2CLM : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    have h1D : ∀ n : ℕ, IsBoundedContDiff n Real.cos ∧ IsBoundedContDiff n Real.sin := by
      intro n; induction n with
      | zero =>
        refine ⟨⟨Real.contDiff_cos.of_le le_top, fun k hk => ⟨1, fun x => ?_⟩⟩,
                ⟨Real.contDiff_sin.of_le le_top, fun k hk => ⟨1, fun x => ?_⟩⟩⟩
        · have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact Real.abs_cos_le_one x
        · have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact Real.abs_sin_le_one x
      | succ m ih =>
        have hstep : ∀ {f f' : ℝ → ℝ}, ContDiff ℝ ⊤ f → (∀ x, |f x| ≤ 1) →
            (∀ x, HasDerivAt f (f' x) x) → IsBoundedContDiff m f' →
            IsBoundedContDiff (m + 1) f := by
          intro f f' hf hf1 hfd hf'
          refine ⟨hf.of_le le_top, fun k hk => ?_⟩
          cases k with
          | zero =>
            refine ⟨1, fun x => ?_⟩
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hf1 x
          | succ r =>
            have hr : r ≤ m := Nat.succ_le_succ_iff.mp hk
            obtain ⟨C, hC⟩ := hf'.2 r hr
            refine ⟨C, fun x => ?_⟩
            have hfd_eq : fderiv ℝ f = fun y => f' y • (1 : ℝ →L[ℝ] ℝ) := by
              funext y; ext; simp [(hfd y).hasFDerivAt.fderiv, smul_eq_mul, mul_comm]
            rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
              LinearIsometryEquiv.norm_map, hfd_eq]
            set L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 1
            have hfun : (fun y : ℝ => f' y • (1 : ℝ →L[ℝ] ℝ)) = L ∘ f' :=
              funext fun _ => by simp [L]
            rw [hfun, L.iteratedFDeriv_comp_left
              (hf'.1.of_le (by exact_mod_cast hr)).contDiffAt le_rfl]
            refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
            have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
              simp [L]
            exact (mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (by simpa using hC x)
        refine ⟨hstep Real.contDiff_cos Real.abs_cos_le_one Real.hasDerivAt_cos
            (by
              have heq : (fun x => -Real.sin x) = fun x => (-1 : ℝ) * Real.sin x :=
                funext fun _ => by ring
              rw [heq]; refine ⟨contDiff_const.mul ih.2.1, fun k hk => ?_⟩
              obtain ⟨C, hC⟩ := ih.2.2 k hk
              refine ⟨C, fun x => ?_⟩
              have hsm : (fun y => (-1 : ℝ) * Real.sin y) = (-1 : ℝ) • Real.sin := rfl
              rw [hsm, iteratedFDeriv_const_smul_apply
                (ih.2.1.of_le (by exact_mod_cast hk)).contDiffAt, norm_smul]
              simpa using hC x),
          hstep Real.contDiff_sin Real.abs_sin_le_one Real.hasDerivAt_sin ih.1⟩
    intro n
    exact ⟨isBoundedContDiff_comp_clm_right p2CLM (h1D n).1,
      isBoundedContDiff_comp_clm_right p2CLM (h1D n).2⟩
  obtain ⟨hcos3, hsin3⟩ := htrig 3
  have hcomp0 : IsBoundedContDiff 3
      (fun p : R3 => Real.exp (-posBumpConfFactor (xy2 p)) * Real.cos (p 2)) :=
    isBoundedContDiff_R3_mul hw_R3 hcos3
  have hcomp1 : IsBoundedContDiff 3
      (fun p : R3 => Real.exp (-posBumpConfFactor (xy2 p)) * Real.sin (p 2)) :=
    isBoundedContDiff_R3_mul hw_R3 hsin3
  have hcomp2 : IsBoundedContDiff 3 (fun p : R3 =>
      Real.exp (-posBumpConfFactor (xy2 p)) *
        (-d2 0 posBumpConfFactor (xy2 p) * Real.sin (p 2) +
          d2 1 posBumpConfFactor (xy2 p) * Real.cos (p 2))) := by
    have heq : (fun p : R3 =>
        Real.exp (-posBumpConfFactor (xy2 p)) *
          (-d2 0 posBumpConfFactor (xy2 p) * Real.sin (p 2) +
            d2 1 posBumpConfFactor (xy2 p) * Real.cos (p 2))) =
        fun p => (-1 : ℝ) * (d2 0 posBumpConfFactor (xy2 p) *
            (Real.exp (-posBumpConfFactor (xy2 p)) * Real.sin (p 2))) +
          d2 1 posBumpConfFactor (xy2 p) *
            (Real.exp (-posBumpConfFactor (xy2 p)) * Real.cos (p 2)) :=
      funext fun p => by ring
    rw [heq]
    exact isBoundedContDiff_R3_add
      (isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul hd0_R3 hcomp1))
      (isBoundedContDiff_R3_mul hd1_R3 hcomp0)
  have hW_bd : IsBoundedContDiff 3 (geodesicVecField posBumpConfFactor) := by
    let smB : Fin 3 → ℝ →L[ℝ] R3 := fun i =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b3 i)
    have hsplit : geodesicVecField posBumpConfFactor =
        ((smB 0) ∘ (fun p : R3 => Real.exp (-posBumpConfFactor (xy2 p)) * Real.cos (p 2)) +
         (smB 1) ∘ (fun p : R3 => Real.exp (-posBumpConfFactor (xy2 p)) * Real.sin (p 2))) +
         (smB 2) ∘ (fun p : R3 => Real.exp (-posBumpConfFactor (xy2 p)) *
            (-d2 0 posBumpConfFactor (xy2 p) * Real.sin (p 2) +
              d2 1 posBumpConfFactor (xy2 p) * Real.cos (p 2))) := by
      funext p; ext j
      fin_cases j <;> simp [geodesicVecField, mk3, smB, ContinuousLinearMap.smulRight_apply, b3]
    rw [hsplit]
    have hcd0 := (smB 0).contDiff.comp hcomp0.1
    have hcd1 := (smB 1).contDiff.comp hcomp1.1
    have hcd2 := (smB 2).contDiff.comp hcomp2.1
    have hcd01 : ContDiff ℝ 3
        ((smB 0) ∘ (fun p : R3 => Real.exp (-posBumpConfFactor (xy2 p)) * Real.cos (p 2)) +
         (smB 1) ∘ (fun p : R3 => Real.exp (-posBumpConfFactor (xy2 p)) * Real.sin (p 2))) :=
      hcd0.add hcd1
    refine ⟨hcd01.add hcd2, fun k hk => ?_⟩
    obtain ⟨C0, hC0⟩ := hcomp0.2 k hk
    obtain ⟨C1, hC1⟩ := hcomp1.2 k hk
    obtain ⟨C2, hC2⟩ := hcomp2.2 k hk
    refine ⟨‖smB 0‖ * max C0 0 + ‖smB 1‖ * max C1 0 + ‖smB 2‖ * max C2 0, fun p => ?_⟩
    rw [iteratedFDeriv_add_apply (hcd01.of_le (by exact_mod_cast hk)).contDiffAt
        (hcd2.of_le (by exact_mod_cast hk)).contDiffAt,
      iteratedFDeriv_add_apply (hcd0.of_le (by exact_mod_cast hk)).contDiffAt
        (hcd1.of_le (by exact_mod_cast hk)).contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact ((smB 0).norm_iteratedFDeriv_comp_left (hcomp0.1.contDiffAt (x := p))
        (by exact_mod_cast hk)).trans
        (mul_le_mul_of_nonneg_left ((hC0 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smB 1).norm_iteratedFDeriv_comp_left (hcomp1.1.contDiffAt (x := p))
        (by exact_mod_cast hk)).trans
        (mul_le_mul_of_nonneg_left ((hC1 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smB 2).norm_iteratedFDeriv_comp_left (hcomp2.1.contDiffAt (x := p))
        (by exact_mod_cast hk)).trans
        (mul_le_mul_of_nonneg_left ((hC2 p).trans (le_max_left _ _)) (norm_nonneg _))
  obtain ⟨M, K, hM, hK⟩ := isBoundedContDiff_bounds (by norm_num) hW_bd
  exact ⟨M, K, hM, hK, hW_bd, gaussCurv2D_posBumpConfFactor_zero_pos,
    gaussCurv2D_posBumpConfFactor_le,
    posBumpConfFactor_convex_square (1 / 2) le_rfl hM hK,
    posBumpConfFactor_uniform_escape hM hK⟩

/-- **Concrete Non-Vacuity Witness (Strictly Positive Gaussian Curvature + Non-Abelian `SO(3)`):**
On the unit 3D cube `Q₁ = [-1/2, 1/2]³` equipped with the strictly positively curved bump metric
`posBumpConfFactor` (`K_g(0, 0) > 1/100 > 0`, global `K_g ≤ 2/125`, escape time `T = 3`), there
exist smooth compactly supported skew-symmetric `𝔰𝔬(3)` matrix connections `(A₀, A₁)` that:
1. Are genuinely non-Abelian (`A₀(0) * A₁(0) ≠ A₁(0) * A₀(0)`),
2. Lie strictly in `𝔰𝔬(3)` (`A₀ᵀ = -A₀`, `A₁ᵀ = -A₁`),
3. Satisfy the EXACT positive-curvature quantitative threshold
   `3² * (naSmoothMeffSq 1 (1 / 500) 0 + 2 / 125) < 1`,
4. Have `posBumpConfFactor` satisfying ALL flow hypotheses (`IsBoundedContDiff 3`,
   `1 / 100 < K_g(0, 0)`, `K_g ≤ 2 / 125`, geodesic convexity, escape time `T = 3`). -/
theorem concrete_posCurv_nonabelian_scattering_witness_3D :
    ∃ (A₀ A₁ : R3 → MatR 3),
      (1 / 100 : ℝ) < gaussCurv2D posBumpConfFactor (mk2 0 0) ∧
      (∀ q : R2, gaussCurv2D posBumpConfFactor q ≤ 2 / 125) ∧
      (A₀ (mk3 0 0 0) * A₁ (mk3 0 0 0) ≠ A₁ (mk3 0 0 0) * A₀ (mk3 0 0 0)) ∧
      (∀ p : R3, (A₀ p).transpose = -A₀ p ∧ (A₁ p).transpose = -A₁ p) ∧
      ((3 : ℝ) ^ 2 * (naSmoothMeffSq 1 (1 / 500) 0 + 2 / 125) < 1) ∧
      (∀ p : R3, ¬ (|p 0| < 1 / 2 ∧ |p 1| < 1 / 2 ∧ |p 2| < 1 / 2) →
        A₀ p = 0 ∧ A₁ p = 0) ∧
      (∀ x y z : ℝ, frobSq (A₀ (mk3 x y z)) + frobSq (A₁ (mk3 x y z)) ≤ (1 / 500 : ℝ) ^ 2) ∧
      (∀ i j : Fin 3, ContDiff ℝ 3 (fun p => A₀ p i j) ∧ ContDiff ℝ 3 (fun p => A₁ p i j)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  let ψ : R3 → ℝ := fun p => b (p 0) * b (p 1) * b (p 2)
  let A₀ : R3 → MatR 3 := fun p => ((1 / 1000 : ℝ) * ψ p) • so3Gen0
  let A₁ : R3 → MatR 3 := fun p => ((1 / 1000 : ℝ) * ψ p) • so3Gen1
  have hψ0 : ψ (mk3 0 0 0) = 1 := by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    simp [ψ, mk3, hb0]
  have hψ_bd : ∀ p : R3, 0 ≤ ψ p ∧ ψ p ≤ 1 := fun p => by
    have h0 := b.nonneg (x := p 0); have h1 := b.nonneg (x := p 1); have h2 := b.nonneg (x := p 2)
    have l0 := b.le_one (x := p 0); have l1 := b.le_one (x := p 1); have l2 := b.le_one (x := p 2)
    exact ⟨by positivity, by nlinarith [mul_le_mul l0 l1 h1 (by positivity : (0 : ℝ) ≤ 1)]⟩
  refine ⟨A₀, A₁, gaussCurv2D_posBumpConfFactor_zero_pos, gaussCurv2D_posBumpConfFactor_le,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h02 := congrFun (congrFun heq 0) 2
    simp only [A₀, A₁, hψ0, mul_one,
      Matrix.smul_apply, smul_eq_mul, so3Gen0, so3Gen1, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h02
    norm_num at h02
  · intro p
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, so3Gen0]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, so3Gen1]
  · unfold naSmoothMeffSq; nlinarith [Real.pi_pos, Real.pi_lt_four]
  · intro p hp
    rw [not_and_or, not_and_or, not_lt, not_lt, not_lt] at hp
    have hψ_z : ψ p = 0 := by
      dsimp only [ψ]
      rcases hp with h0 | h1 | h2
      · have hb : b (p 0) = 0 := b.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; change (3 / 8 : ℝ) ≤ |p 0|; linarith)
        rw [hb, zero_mul, zero_mul]
      · have hb : b (p 1) = 0 := b.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; change (3 / 8 : ℝ) ≤ |p 1|; linarith)
        rw [hb, mul_zero, zero_mul]
      · have hb : b (p 2) = 0 := b.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; change (3 / 8 : ℝ) ≤ |p 2|; linarith)
        rw [hb, mul_zero]
    simp [A₀, A₁, hψ_z]
  · intro x y z
    have hψ2 : (ψ (mk3 x y z)) ^ 2 ≤ 1 := by
      obtain ⟨h0, h1⟩ := hψ_bd (mk3 x y z); nlinarith
    have h0 : frobSq (A₀ (mk3 x y z)) = 2 * ((1 / 1000 : ℝ) * ψ (mk3 x y z)) ^ 2 := by
      simp [frobSq, A₀, so3Gen0, Fin.sum_univ_three]; ring
    have h1 : frobSq (A₁ (mk3 x y z)) = 2 * ((1 / 1000 : ℝ) * ψ (mk3 x y z)) ^ 2 := by
      simp [frobSq, A₁, so3Gen1, Fin.sum_univ_three]; ring
    rw [h0, h1]; nlinarith
  · intro i j
    have hψ_cd : ContDiff ℝ 3 ψ := by
      have hb0 : ContDiff ℝ 3 (fun p : R3 => b (p 0)) :=
        (b.contDiff (n := (3 : ℕ))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
      have hb1 : ContDiff ℝ 3 (fun p : R3 => b (p 1)) :=
        (b.contDiff (n := (3 : ℕ))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
      have hb2 : ContDiff ℝ 3 (fun p : R3 => b (p 2)) :=
        (b.contDiff (n := (3 : ℕ))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
      exact (hb0.mul hb1).mul hb2
    exact ⟨(contDiff_const.mul hψ_cd).mul contDiff_const,
      (contDiff_const.mul hψ_cd).mul contDiff_const⟩

end ConcretePositiveCurvBumpMetric

end MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D
