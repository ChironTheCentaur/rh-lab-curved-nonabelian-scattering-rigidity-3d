/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
public import MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D

/-!
# End-to-End Scattering-Data Non-Abelian X-Ray Gauge Equivalence in 2D & 3D (`NAX3D` Rung 4)

1. **Explicit Flat Geodesic Flow Poincaré Inequality (`flat_geodesic_poincare_2D`):**
   For ANY `ContDiff ℝ 2 v` with `IsPestovAdmissible L v`,
   `smNormSq L 0 v ≤ (2 * L ^ 2) * smNormSq L 0 (vfX 0 v)`.
2. **Curved Non-Abelian Scattering Propagator & Transport Passage.**
3. **Zero-Transport-Hypothesis, Zero-Poincaré-Hypothesis 3D Cube Gauge Equivalence.**
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped NNReal BigOperators RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D

namespace MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D

/-! ## Section 1: Explicit Flat Geodesic Flow Poincaré Inequality (`C_P = 2 L²`) -/

section FlatPoincare

private lemma intervalIntegral_swap_of_le_na {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ}
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d)))) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_integral_swap hf

private lemma intervalIntegral_sq_le_len_mul_sq_na {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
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
      have h1 : (fun t => (f t - c) ^ 2) = fun t => (f t ^ 2 - (2 * c) * f t) + c ^ 2 :=
        funext fun t => by ring
      rw [h1, intervalIntegral.integral_add (f := fun t => f t ^ 2 - (2 * c) * f t)
          (g := fun _ => c ^ 2)
          (((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable a b)
          intervalIntegrable_const,
        intervalIntegral.integral_sub (f := fun t => f t ^ 2) (g := fun t => (2 * c) * f t)
          ((hf.pow 2).intervalIntegrable a b)
          ((continuous_const.mul hf).intervalIntegrable a b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hcalc : (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2 / (b - a) ≥ 0 := by
      have hrew : (∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a) =
          (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2 / (b - a) := by
        dsimp only [c]; field_simp [hlt.ne']; ring
      linarith
    have h2 : (∫ t in a..b, f t) ^ 2 / (b - a) ≤ ∫ t in a..b, f t ^ 2 := by linarith
    exact (div_le_iff₀ hlt).mp h2 |>.trans_eq (mul_comm _ _)

/-- **1D Poincaré inequality on `[a, b]` for `C¹` functions vanishing at `a`:**
`∫_a^b g(t)² dt ≤ (b - a)² * ∫_a^b g'(t)² dt`. -/
private lemma poincare_1D_left_zero {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ}
    (hgd : ∀ t, HasDerivAt g (g' t) t) (hg'c : Continuous g') (hga : g a = 0) :
    ∫ t in a..b, (g t) ^ 2 ≤ (b - a) ^ 2 * ∫ t in a..b, (g' t) ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hgd t).continuousAt
  have hpt : ∀ t ∈ Set.Icc a b, (g t) ^ 2 ≤ (b - a) * ∫ s in a..b, (g' s) ^ 2 := fun t ht => by
    have hftc : ∫ s in a..t, g' s = g t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hgd s)
        (hg'c.intervalIntegrable a t)
      linarith
    have hcs := intervalIntegral_sq_le_len_mul_sq_na ht.1 hg'c
    have hsub_le : ∫ s in a..t, g' s ^ 2 ≤ ∫ s in a..b, g' s ^ 2 := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hg'c.pow 2).intervalIntegrable a t) ((hg'c.pow 2).intervalIntegrable t b)
      have htail : 0 ≤ ∫ s in t..b, g' s ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ => sq_nonneg _
      simp only [Pi.pow_apply] at hadd; linarith
    have hnn_int : 0 ≤ ∫ s in a..t, g' s ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
    rw [← hftc]
    calc (∫ s in a..t, g' s) ^ 2
        ≤ (t - a) * ∫ s in a..t, g' s ^ 2 := hcs
      _ ≤ (b - a) * ∫ s in a..b, g' s ^ 2 :=
          mul_le_mul (by linarith [ht.2]) hsub_le hnn_int (by linarith)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hgc.pow 2).intervalIntegrable a b) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  exact hm.trans_eq (by ring)

/-- **2D Slanted-Line Poincaré Inequality on `[-L/2, L/2]²`:**
for any `C¹` function `w : ℝ → ℝ → ℝ` vanishing on all 4 sides of `∂([-L/2, L/2]²)` and any
slope `t : ℝ`,
`∫_{-L/2}^{L/2} ∫_{-L/2}^{L/2} w(x, y)² dy dx ≤
  L² * ∫_{-L/2}^{L/2} ∫_{-L/2}^{L/2} (w_x + t w_y)² dy dx`! -/
private lemma poincare_2D_slanted {L t : ℝ} (hL : 0 < L)
    {w wx wy : ℝ → ℝ → ℝ}
    (hw_c : Continuous (fun q : ℝ × ℝ => w q.1 q.2))
    (hwx_c : Continuous (fun q : ℝ × ℝ => wx q.1 q.2))
    (hwy_c : Continuous (fun q : ℝ × ℝ => wy q.1 q.2))
    (hd : ∀ u x : ℝ, HasDerivAt (fun s => w s (u + t * s))
      (wx x (u + t * x) + t * wy x (u + t * x)) x)
    (hvx : ∀ y : ℝ, w (-L / 2) y = 0)
    (hvy : ∀ x : ℝ, w x (L / 2) = 0 ∧ w x (-L / 2) = 0) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), (w x y) ^ 2) ≤
      L ^ 2 * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (wx x y + t * wy x y) ^ 2 := by
  let R : ℝ := L / 2 + |t| * (L / 2) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let J : Set ℝ := Set.Ioo (-L / 2) (L / 2)
  have hJ_meas : MeasurableSet J := measurableSet_Ioo
  let F : ℝ × ℝ → ℝ := fun q => (w q.1 q.2) ^ 2
  let G : ℝ × ℝ → ℝ := fun q => (wx q.1 q.2 + t * wy q.1 q.2) ^ 2
  have hFc : Continuous F := hw_c.pow 2
  have hGc : Continuous G := (hwx_c.add (continuous_const.mul hwy_c)).pow 2
  -- Key shear-Fubini identity for ANY continuous function `H : ℝ × ℝ → ℝ`:
  have hshear : ∀ H : ℝ × ℝ → ℝ, Continuous H →
      (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), H (x, y)) =
        ∫ u in (-R)..R, ∫ x in (-L / 2)..(L / 2),
          J.indicator (fun y => H (x, y)) (u + t * x) := by
    intro H hHc
    have hinner : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
        (∫ y in (-L / 2)..(L / 2), H (x, y)) =
          ∫ u in (-R)..R, J.indicator (fun y => H (x, y)) (u + t * x) := fun x hx => by
      have htx : |t * x| ≤ |t| * (L / 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) (abs_nonneg t)
      have htx_b := abs_le.mp htx
      have hlo : -R + t * x ≤ -L / 2 := by dsimp only [R]; linarith
      have hhi : L / 2 ≤ R + t * x := by dsimp only [R]; linarith
      have hshift := intervalIntegral.integral_comp_add_right
        (f := fun y => J.indicator (fun z => H (x, z)) y) (t * x) (a := -R) (b := R)
      rw [hshift, intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.setIntegral_indicator hJ_meas,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hinter : Set.Ioc (-R + t * x) (R + t * x) ∩ J = J :=
        Set.inter_eq_right.mpr fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hinter]
    have hstep1 : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), H (x, y)) =
        ∫ x in (-L / 2)..(L / 2), ∫ u in (-R)..R,
          J.indicator (fun y => H (x, y)) (u + t * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact hinner x hx
    rw [hstep1]
    -- Swap `x ∈ [-L/2, L/2]` and `u ∈ [-R, R]` via `intervalIntegral.integral_integral_swap`:
    have hint_prod : IntegrableOn
        (fun p : ℝ × ℝ => J.indicator (fun y => H (p.1, y)) (p.2 + t * p.1))
        (Set.Icc (-L / 2) (L / 2) ×ˢ Set.Icc (-R) R) (volume.prod volume) := by
      have hbox_comp : IsCompact (Set.Icc (-L / 2) (L / 2) ×ˢ Set.Icc (-R) R) :=
        isCompact_Icc.prod isCompact_Icc
      have hcont_sheared : Continuous (fun p : ℝ × ℝ => H (p.1, p.2 + t * p.1)) :=
        hHc.comp (continuous_fst.prodMk (continuous_snd.add (continuous_const.mul continuous_fst)))
      obtain ⟨C, hC⟩ := hbox_comp.exists_bound_of_continuousOn hcont_sheared.continuousOn
      have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 + t * p.1 ∈ J} :=
        hJ_meas.preimage (continuous_snd.add (continuous_const.mul continuous_fst)).measurable
      have heq_ind : (fun p : ℝ × ℝ => J.indicator (fun y => H (p.1, y)) (p.2 + t * p.1)) =
          {p : ℝ × ℝ | p.2 + t * p.1 ∈ J}.indicator (fun p : ℝ × ℝ => H (p.1, p.2 + t * p.1)) := by
        funext p; by_cases hp : p.2 + t * p.1 ∈ J <;> simp [Set.indicator, hp]
      rw [heq_ind]
      have hbase : IntegrableOn (fun p : ℝ × ℝ => H (p.1, p.2 + t * p.1))
          (Set.Icc (-L / 2) (L / 2) ×ˢ Set.Icc (-R) R) (volume.prod volume) :=
        hcont_sheared.continuousOn.integrableOn_compact hbox_comp
      exact hbase.indicator hmeas_set
    have hint_Ioc : Integrable
        (Function.uncurry fun x u => J.indicator (fun y => H (x, y)) (u + t * x))
        ((volume.restrict (Set.Ioc (-L / 2) (L / 2))).prod
          (volume.restrict (Set.Ioc (-R) R))) := by
      rw [Measure.prod_restrict]
      exact hint_prod.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact intervalIntegral_swap_of_le_na (by linarith) (by linarith) hint_Ioc
  -- Apply `hshear` to both `F` and `G` and bound slice-by-slice for every `u ∈ [-R, R]`!
  rw [hshear F hFc, hshear G hGc, ← intervalIntegral.integral_const_mul]
  -- Helper: integrable slice integral in `u`:
  have hslice_int : ∀ H : ℝ × ℝ → ℝ, Continuous H →
      IntervalIntegrable (fun u => ∫ x in (-L / 2)..(L / 2),
        J.indicator (fun y => H (x, y)) (u + t * x)) volume (-R) R := fun H hHc => by
    have hbox_comp : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-L / 2) (L / 2)) :=
      isCompact_Icc.prod isCompact_Icc
    have hcont_sheared : Continuous (fun p : ℝ × ℝ => H (p.2, p.1 + t * p.2)) :=
      hHc.comp (continuous_snd.prodMk (continuous_fst.add (continuous_const.mul continuous_snd)))
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 + t * p.2 ∈ J} :=
      hJ_meas.preimage (continuous_fst.add (continuous_const.mul continuous_snd)).measurable
    have heq_ind : (fun p : ℝ × ℝ => J.indicator (fun y => H (p.2, y)) (p.1 + t * p.2)) =
        {p : ℝ × ℝ | p.1 + t * p.2 ∈ J}.indicator (fun p : ℝ × ℝ => H (p.2, p.1 + t * p.2)) := by
      funext p; by_cases hp : p.1 + t * p.2 ∈ J <;> simp [Set.indicator, hp]
    have hint_prod : IntegrableOn
        (fun p : ℝ × ℝ => J.indicator (fun y => H (p.2, y)) (p.1 + t * p.2))
        (Set.Icc (-R) R ×ˢ Set.Icc (-L / 2) (L / 2)) (volume.prod volume) := by
      rw [heq_ind]
      exact (hcont_sheared.continuousOn.integrableOn_compact hbox_comp).indicator hmeas_set
    have hint_uIoc : Integrable
        (Function.uncurry fun u x => J.indicator (fun y => H (x, y)) (u + t * x))
        ((volume.restrict (Set.uIoc (-R) R)).prod
          (volume.restrict (Set.uIoc (-L / 2) (L / 2)))) := by
      rw [Measure.prod_restrict]
      exact hint_prod.mono_set (Set.prod_mono
        (by rw [Set.uIoc_of_le (by linarith)]; exact Set.Ioc_subset_Icc_self)
        (by rw [Set.uIoc_of_le (by linarith)]; exact Set.Ioc_subset_Icc_self))
    have hres := hint_uIoc.integral_prod_left
    have hfun : (fun u => ∫ x in (-L / 2)..(L / 2), J.indicator (fun y => H (x, y)) (u + t * x)) =
        fun u => ∫ x, J.indicator (fun y => H (x, y)) (u + t * x) ∂volume.restrict
          (Set.uIoc (-L / 2) (L / 2)) := funext fun u => by
      rw [intervalIntegral.integral_of_le (by linarith), Set.uIoc_of_le (by linarith)]
    rw [hfun]
    exact intervalIntegrable_iff.mpr hres
  refine intervalIntegral.integral_mono_on (by linarith)
    (hslice_int F hFc) ((hslice_int G hGc).const_mul (L ^ 2)) fun u _ => ?_
  -- Pointwise 1D slice bound for fixed `u`: rewrite `∫_{-L/2}^{L/2} 1_J(u + t*x) H(x, u + t*x) dx`
  -- as `∫_{a(u)..b(u)} H(x, u+t*x) dx` with `[a(u), b(u)] ⊆ [-L/2, L/2]` & `w(a, u+t*a) = 0`!
  let g : ℝ → ℝ := fun x => w x (u + t * x)
  let g' : ℝ → ℝ := fun x => wx x (u + t * x) + t * wy x (u + t * x)
  have hg'c : Continuous g' :=
    (hwx_c.comp (continuous_id.prodMk
      (continuous_const.add (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (hwy_c.comp (continuous_id.prodMk
        (continuous_const.add (continuous_const.mul continuous_id)))))
  have hgc : Continuous g :=
    hw_c.comp (continuous_id.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
  -- Helper: if `{x ∈ Ioo (-L/2) (L/2) | u + t * x ∈ J} = Ioo a b` with `-L/2 ≤ a ≤ b ≤ L/2`
  -- and `g a = 0`, then slice inequality holds!
  have hfrom_Ioo : ∀ a b : ℝ, -L / 2 ≤ a → a ≤ b → b ≤ L / 2 → g a = 0 →
      (Set.Ioo (-L / 2) (L / 2) ∩ {x : ℝ | u + t * x ∈ J} = Set.Ioo a b) →
      (∫ x in (-L / 2)..(L / 2), J.indicator (fun y => F (x, y)) (u + t * x)) ≤
        L ^ 2 * ∫ x in (-L / 2)..(L / 2), J.indicator (fun y => G (x, y)) (u + t * x) := by
    intro a b ha hab hb hga hset
    have hrew : ∀ H : ℝ × ℝ → ℝ,
        (∫ x in (-L / 2)..(L / 2), J.indicator (fun y => H (x, y)) (u + t * x)) =
          ∫ x in a..b, H (x, u + t * x) := fun H => by
      have hmeas_x : MeasurableSet {x : ℝ | u + t * x ∈ J} :=
        hJ_meas.preimage (continuous_const.add (continuous_const.mul continuous_id)).measurable
      have heq_f : (fun x => J.indicator (fun y => H (x, y)) (u + t * x)) =
          {x : ℝ | u + t * x ∈ J}.indicator (fun x => H (x, u + t * x)) := by
        funext x; by_cases hx : u + t * x ∈ J <;> simp [Set.indicator, hx]
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
        heq_f, MeasureTheory.setIntegral_indicator hmeas_x, hset,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    rw [hrew F, hrew G]
    have hp := poincare_1D_left_zero hab (hd u) hg'c hga
    have hlen : (b - a) ^ 2 ≤ L ^ 2 := by
      have h1 : 0 ≤ b - a := by linarith
      have h2 : b - a ≤ L := by linarith
      nlinarith
    have hnn : 0 ≤ ∫ x in a..b, (g' x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    exact hp.trans (mul_le_mul_of_nonneg_right hlen hnn)
  -- Case split on the sign of `t` (zero, positive, negative):
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · -- `t < 0`: `u + t * x ∈ (-L/2, L/2) ⟺ x ∈ ((L/2 - u)/t, (-L/2 - u)/t)`
    let a := max (-L / 2) ((L / 2 - u) / t)
    let b := min (L / 2) ((-L / 2 - u) / t)
    by_cases hab : a ≤ b
    · refine hfrom_Ioo a b (le_max_left _ _) hab (min_le_left _ _) ?_ ?_
      · rcases max_choice (-L / 2) ((L / 2 - u) / t) with ha1 | ha2
        · dsimp only [g, a]; rw [ha1, hvx]
        · dsimp only [g, a]; rw [ha2]
          have hval : u + t * ((L / 2 - u) / t) = L / 2 := by
            rw [mul_div_cancel₀ _ ht_neg.ne]; ring
          rw [hval]; exact (hvy _).1
      · ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, J, a, b, max_lt_iff,
          lt_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          refine ⟨⟨h1, (div_lt_iff_of_neg ht_neg).mpr (by linarith)⟩,
            ⟨h2, (lt_div_iff_of_neg ht_neg).mpr (by linarith)⟩⟩
        · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
          have h3' := (div_lt_iff_of_neg ht_neg).mp h3
          have h4' := (lt_div_iff_of_neg ht_neg).mp h4
          exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
    · -- Empty slice: both integrals are `0`!
      have hempty : Set.Ioo (-L / 2) (L / 2) ∩ {x : ℝ | u + t * x ∈ J} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false, J]
        rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have ha_lt : a < x := max_lt h1 ((div_lt_iff_of_neg ht_neg).mpr (by linarith))
        have hx_lt : x < b := lt_min h2 ((lt_div_iff_of_neg ht_neg).mpr (by linarith))
        linarith
      have hzero : ∀ H : ℝ × ℝ → ℝ,
          (∫ x in (-L / 2)..(L / 2), J.indicator (fun y => H (x, y)) (u + t * x)) = 0 := fun H => by
        have hmeas_x : MeasurableSet {x : ℝ | u + t * x ∈ J} :=
          hJ_meas.preimage (continuous_const.add (continuous_const.mul continuous_id)).measurable
        have heq_f : (fun x => J.indicator (fun y => H (x, y)) (u + t * x)) =
            {x : ℝ | u + t * x ∈ J}.indicator (fun x => H (x, u + t * x)) := by
          funext x; by_cases hx : u + t * x ∈ J <;> simp [Set.indicator, hx]
        rw [intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, heq_f,
          MeasureTheory.setIntegral_indicator hmeas_x, hempty, MeasureTheory.setIntegral_empty]
      rw [hzero F, hzero G, mul_zero]
  · -- `t = 0`:
    by_cases hu : u ∈ J
    · refine hfrom_Ioo (-L / 2) (L / 2) le_rfl (by linarith) le_rfl
        (by dsimp only [g]; exact hvx _) ?_
      ext x; simp [hu]
    · have hzero : ∀ H : ℝ × ℝ → ℝ,
          (∫ x in (-L / 2)..(L / 2), J.indicator (fun y => H (x, y)) (u + 0 * x)) = 0 := fun H => by
        simp [Set.indicator_of_notMem hu]
      rw [hzero F, hzero G, mul_zero]
  · -- `t > 0`: `u + t * x ∈ (-L/2, L/2) ⟺ x ∈ ((-L/2 - u)/t, (L/2 - u)/t)`
    let a := max (-L / 2) ((-L / 2 - u) / t)
    let b := min (L / 2) ((L / 2 - u) / t)
    by_cases hab : a ≤ b
    · refine hfrom_Ioo a b (le_max_left _ _) hab (min_le_left _ _) ?_ ?_
      · rcases max_choice (-L / 2) ((-L / 2 - u) / t) with ha1 | ha2
        · dsimp only [g, a]; rw [ha1, hvx]
        · dsimp only [g, a]; rw [ha2]
          have hval : u + t * ((-L / 2 - u) / t) = -L / 2 := by
            rw [mul_div_cancel₀ _ ht_pos.ne']; ring
          rw [hval]; exact (hvy _).2
      · ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, J, a, b, max_lt_iff,
          lt_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          refine ⟨⟨h1, (div_lt_iff₀ ht_pos).mpr (by linarith)⟩,
            ⟨h2, (lt_div_iff₀ ht_pos).mpr (by linarith)⟩⟩
        · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
          have h3' := (div_lt_iff₀ ht_pos).mp h3
          have h4' := (lt_div_iff₀ ht_pos).mp h4
          exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
    · have hempty : Set.Ioo (-L / 2) (L / 2) ∩ {x : ℝ | u + t * x ∈ J} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false, J]
        rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have ha_lt : a < x := max_lt h1 ((div_lt_iff₀ ht_pos).mpr (by linarith))
        have hx_lt : x < b := lt_min h2 ((lt_div_iff₀ ht_pos).mpr (by linarith))
        linarith
      have hzero : ∀ H : ℝ × ℝ → ℝ,
          (∫ x in (-L / 2)..(L / 2), J.indicator (fun y => H (x, y)) (u + t * x)) = 0 := fun H => by
        have hmeas_x : MeasurableSet {x : ℝ | u + t * x ∈ J} :=
          hJ_meas.preimage (continuous_const.add (continuous_const.mul continuous_id)).measurable
        have heq_f : (fun x => J.indicator (fun y => H (x, y)) (u + t * x)) =
            {x : ℝ | u + t * x ∈ J}.indicator (fun x => H (x, u + t * x)) := by
          funext x; by_cases hx : u + t * x ∈ J <;> simp [Set.indicator, hx]
        rw [intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, heq_f,
          MeasureTheory.setIntegral_indicator hmeas_x, hempty, MeasureTheory.setIntegral_empty]
      rw [hzero F, hzero G, mul_zero]

/-- **EXPLICIT FLAT GEODESIC FLOW POINCARÉ INEQUALITY (`C_P = 2 L²`):**
For EVERY `C²` Pestov-admissible function `v : R3 → ℝ` on `[-L/2, L/2]² × [-π, π]`:
`smNormSq L 0 v ≤ (2 * L ^ 2) * smNormSq L 0 (vfX 0 v)`. -/
theorem flat_geodesic_poincare_2D {L : ℝ} (hL : 0 < L) {v : R3 → ℝ}
    (hv : ContDiff ℝ 2 v) (hadm : IsPestovAdmissible L v) :
    smNormSq L (0 : R2 → ℝ) v ≤ (2 * L ^ 2) * smNormSq L (0 : R2 → ℝ) (vfX (0 : R2 → ℝ) v) := by
  -- Swap `θ` to the outermost integral, apply `poincare_2D_slanted` for each fixed `θ`!
  have hmk3_c : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
    have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
        fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 := funext fun p => by
      ext j; fin_cases j <;> simp [mk3, b3]
    rw [heq]; fun_prop
  have hvx_cd : ContDiff ℝ 1 (dR 0 v) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 0)).contDiff.comp
      (hv.fderiv_right (m := (1 : ℕ∞)) (by norm_num))
  have hvy_cd : ContDiff ℝ 1 (dR 1 v) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 1)).contDiff.comp
      (hv.fderiv_right (m := (1 : ℕ∞)) (by norm_num))
  have hX0_eq : ∀ p : R3, vfX (0 : R2 → ℝ) v p =
      Real.cos (p 2) * dR 0 v p + Real.sin (p 2) * dR 1 v p := fun p => by
    unfold vfX; simp [d2]
  have hX0_c : Continuous (vfX (0 : R2 → ℝ) v) := by
    have heq : vfX (0 : R2 → ℝ) v =
        fun p => Real.cos (p 2) * dR 0 v p + Real.sin (p 2) * dR 1 v p :=
      funext hX0_eq
    rw [heq]
    have hcos : Continuous (fun p : R3 => Real.cos (p 2)) :=
      Real.continuous_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    have hsin : Continuous (fun p : R3 => Real.sin (p 2)) :=
      Real.continuous_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    exact (hcos.mul hvx_cd.continuous).add (hsin.mul hvy_cd.continuous)
  have hswap3 : ∀ g : R3 → ℝ, Continuous g →
      smNormSq L (0 : R2 → ℝ) g =
        ∫ θ in (-Real.pi)..Real.pi, ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          (g (mk3 x y θ)) ^ 2 := fun g hg => by
    unfold smNormSq smInner
    have h1 : ∀ x y θ : ℝ, g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * (0 : R2 → ℝ) (mk2 x y)) =
        (g (mk3 x y θ)) ^ 2 := fun x y θ => by simp [sq]
    simp_rw [h1]
    -- First swap `y` and `θ` inside `x`:
    have hswap_yθ : ∀ x : ℝ,
        (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, (g (mk3 x y θ)) ^ 2) =
          ∫ θ in (-Real.pi)..Real.pi, ∫ y in (-L / 2)..(L / 2), (g (mk3 x y θ)) ^ 2 := fun x => by
      have hc : Continuous (fun p : ℝ × ℝ => (g (mk3 x p.1 p.2)) ^ 2) :=
        (hg.comp (hmk3_c.comp
          ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))).pow 2
      refine intervalIntegral_swap_of_le_na (by linarith) (by linarith [Real.pi_pos]) ?_
      rw [Measure.prod_restrict]
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simp_rw [hswap_yθ]
    -- Next swap `x` and `θ`:
    have hIy_c :
        Continuous (fun p : ℝ × ℝ => ∫ y in (-L / 2)..(L / 2), (g (mk3 p.1 y p.2)) ^ 2) := by
      have hc3 : Continuous (fun q : (ℝ × ℝ) × ℝ => (g (mk3 q.1.1 q.2 q.1.2)) ^ 2) :=
        (hg.comp (hmk3_c.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst)))).pow 2
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc3 (-L / 2) (L / 2)
    refine intervalIntegral_swap_of_le_na (by linarith) (by linarith [Real.pi_pos]) ?_
    rw [Measure.prod_restrict]
    exact (hIy_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [hswap3 v hv.continuous, hswap3 (vfX 0 v) hX0_c, ← intervalIntegral.integral_const_mul]
  have hθ_c : ∀ g : R3 → ℝ, Continuous g →
      Continuous (fun θ : ℝ => ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        (g (mk3 x y θ)) ^ 2) := fun g hg => by
    have hIy : Continuous (fun p : ℝ × ℝ => ∫ y in (-L / 2)..(L / 2), (g (mk3 p.2 y p.1)) ^ 2) := by
      have hc3 : Continuous (fun q : (ℝ × ℝ) × ℝ => (g (mk3 q.1.2 q.2 q.1.1)) ^ 2) :=
        (hg.comp (hmk3_c.comp (((continuous_snd.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_fst.comp continuous_fst)))).pow 2
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc3 (-L / 2) (L / 2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hIy (-L / 2) (L / 2)
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((hθ_c v hv.continuous).intervalIntegrable _ _)
    (((hθ_c (vfX 0 v) hX0_c).const_mul (2 * L ^ 2)).intervalIntegrable _ _) fun θ _ => ?_
  -- For fixed `θ`, either `cos² θ ≥ 1/2` or `sin² θ ≥ 1/2`!
  have hsc := Real.cos_sq_add_sin_sq θ
  rcases le_total (Real.sin θ ^ 2) (Real.cos θ ^ 2) with hcos_big | hsin_big
  · have hcos2 : 1 / 2 ≤ Real.cos θ ^ 2 := by linarith
    have hcos_ne : Real.cos θ ≠ 0 := by
      intro h0; rw [h0] at hcos2; norm_num at hcos2
    let t := Real.sin θ / Real.cos θ
    have hmk_xy : Continuous (fun q : ℝ × ℝ => mk3 q.1 q.2 θ) :=
      hmk3_c.comp (continuous_id.prodMk continuous_const)
    have hline_d : ∀ u x : ℝ, HasDerivAt (fun s => v (mk3 s (u + t * s) θ))
        (dR 0 v (mk3 x (u + t * x) θ) + t * dR 1 v (mk3 x (u + t * x) θ)) x := fun u x => by
      have hlin : HasDerivAt (fun s : ℝ => mk3 s (u + t * s) θ) (b3 0 + t • b3 1) x := by
        have heq : (fun s : ℝ => mk3 s (u + t * s) θ) =
            fun s => s • (b3 0 + t • b3 1) + (u • b3 1 + θ • b3 2) := funext fun s => by
          ext j; fin_cases j <;> simp [mk3, b3]; ring
        rw [heq]
        simpa using ((hasDerivAt_id x).smul_const (b3 0 + t • b3 1)).add_const (u • b3 1 + θ • b3 2)
      have hfd := (hv.differentiable (by norm_num) (mk3 x (u + t * x) θ)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt x hlin
      refine hc.congr_deriv ?_
      rw [map_add, map_smul]; unfold dR; simp [smul_eq_mul]
    have hp := poincare_2D_slanted hL (t := t)
      (w := fun x y => v (mk3 x y θ)) (wx := fun x y => dR 0 v (mk3 x y θ))
      (wy := fun x y => dR 1 v (mk3 x y θ))
      (hv.continuous.comp hmk_xy) (hvx_cd.continuous.comp hmk_xy) (hvy_cd.continuous.comp hmk_xy)
      hline_d (fun y => (hadm.2.1 y θ).2) (fun x => hadm.2.2 x θ)
    have hscale : ∀ x y : ℝ, (dR 0 v (mk3 x y θ) + t * dR 1 v (mk3 x y θ)) ^ 2 =
        (Real.cos θ ^ 2)⁻¹ * (vfX 0 v (mk3 x y θ)) ^ 2 := fun x y => by
      rw [hX0_eq]; dsimp only [t]; simp only [mk3, WithLp.ofLp_toLp, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp [hcos_ne]
    simp_rw [hscale, intervalIntegral.integral_const_mul] at hp
    have hinv_le : (Real.cos θ ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have hnn : 0 ≤ ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), (vfX 0 v (mk3 x y θ)) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    calc (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), (v (mk3 x y θ)) ^ 2)
        ≤ L ^ 2 * ((Real.cos θ ^ 2)⁻¹ *
            ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), (vfX 0 v (mk3 x y θ)) ^ 2) := hp
      _ = (L ^ 2 * (Real.cos θ ^ 2)⁻¹) *
            ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), (vfX 0 v (mk3 x y θ)) ^ 2 := by ring
      _ ≤ (2 * L ^ 2) *
            ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), (vfX 0 v (mk3 x y θ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) hnn
  · have hsin2 : 1 / 2 ≤ Real.sin θ ^ 2 := by linarith
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro h0; rw [h0] at hsin2; norm_num at hsin2
    let t := Real.cos θ / Real.sin θ
    have hmk_yx : Continuous (fun q : ℝ × ℝ => mk3 q.2 q.1 θ) :=
      hmk3_c.comp ((continuous_snd.prodMk continuous_fst).prodMk continuous_const)
    have hline_d : ∀ u y : ℝ, HasDerivAt (fun s => v (mk3 (u + t * s) s θ))
        (dR 1 v (mk3 (u + t * y) y θ) + t * dR 0 v (mk3 (u + t * y) y θ)) y := fun u y => by
      have hlin : HasDerivAt (fun s : ℝ => mk3 (u + t * s) s θ) (b3 1 + t • b3 0) y := by
        have heq : (fun s : ℝ => mk3 (u + t * s) s θ) =
            fun s => s • (b3 1 + t • b3 0) + (u • b3 0 + θ • b3 2) := funext fun s => by
          ext j; fin_cases j <;> simp [mk3, b3]; ring
        rw [heq]
        simpa using ((hasDerivAt_id y).smul_const (b3 1 + t • b3 0)).add_const (u • b3 0 + θ • b3 2)
      have hfd := (hv.differentiable (by norm_num) (mk3 (u + t * y) y θ)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt y hlin
      refine hc.congr_deriv ?_
      rw [map_add, map_smul]; unfold dR; simp [smul_eq_mul]
    have hp := poincare_2D_slanted hL (t := t)
      (w := fun y x => v (mk3 x y θ)) (wx := fun y x => dR 1 v (mk3 x y θ))
      (wy := fun y x => dR 0 v (mk3 x y θ))
      (hv.continuous.comp hmk_yx) (hvy_cd.continuous.comp hmk_yx) (hvx_cd.continuous.comp hmk_yx)
      hline_d (fun x => (hadm.2.2 x θ).2) (fun y => hadm.2.1 y θ)
    have hswap_xy : ∀ g : R3 → ℝ, Continuous g →
        (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), (g (mk3 x y θ)) ^ 2) =
          ∫ y in (-L / 2)..(L / 2), ∫ x in (-L / 2)..(L / 2), (g (mk3 x y θ)) ^ 2 := fun g hg => by
      have hc : Continuous (fun q : ℝ × ℝ => (g (mk3 q.1 q.2 θ)) ^ 2) :=
        (hg.comp (hmk3_c.comp (continuous_id.prodMk continuous_const))).pow 2
      refine intervalIntegral_swap_of_le_na (by linarith) (by linarith) ?_
      rw [Measure.prod_restrict]
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [hswap_xy v hv.continuous, hswap_xy (vfX 0 v) hX0_c]
    have hscale : ∀ y x : ℝ, (dR 1 v (mk3 x y θ) + t * dR 0 v (mk3 x y θ)) ^ 2 =
        (Real.sin θ ^ 2)⁻¹ * (vfX 0 v (mk3 x y θ)) ^ 2 := fun y x => by
      rw [hX0_eq]; dsimp only [t]; simp only [mk3, WithLp.ofLp_toLp, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp [hsin_ne]; ring
    simp_rw [hscale, intervalIntegral.integral_const_mul] at hp
    have hinv_le : (Real.sin θ ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have hnn : 0 ≤ ∫ y in (-L / 2)..(L / 2), ∫ x in (-L / 2)..(L / 2), (vfX 0 v (mk3 x y θ)) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    calc (∫ y in (-L / 2)..(L / 2), ∫ x in (-L / 2)..(L / 2), (v (mk3 x y θ)) ^ 2)
        ≤ L ^ 2 * ((Real.sin θ ^ 2)⁻¹ *
            ∫ y in (-L / 2)..(L / 2), ∫ x in (-L / 2)..(L / 2), (vfX 0 v (mk3 x y θ)) ^ 2) := hp
      _ = (L ^ 2 * (Real.sin θ ^ 2)⁻¹) *
            ∫ y in (-L / 2)..(L / 2), ∫ x in (-L / 2)..(L / 2), (vfX 0 v (mk3 x y θ)) ^ 2 := by ring
      _ ≤ (2 * L ^ 2) *
            ∫ y in (-L / 2)..(L / 2), ∫ x in (-L / 2)..(L / 2), (vfX 0 v (mk3 x y θ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) hnn

end FlatPoincare

/-! ## Section 2: Coupled Non-Abelian Scattering Propagator & Flow-Transport Passage -/

section NonAbelianFlowPassage

/-- Euclidean-normed matrix space `ℝ^{m × m}` so `odeGlobalFlow_contDiff` applies directly. -/
abbrev MatE (m : ℕ) := EuclideanSpace ℝ (Fin m × Fin m)

/-- Continuous linear equivalence between `MatR m` and `MatE m`. -/
def matToE {m : ℕ} (A : MatR m) : MatE m :=
  WithLp.toLp 2 (fun ij : Fin m × Fin m => A ij.1 ij.2)

def eToMat {m : ℕ} (Y : MatE m) : MatR m :=
  Matrix.of fun i j => Y (i, j)

lemma eToMat_matToE {m : ℕ} (A : MatR m) : eToMat (matToE A) = A := by
  ext i j; rfl

lemma matToE_eToMat {m : ℕ} (Y : MatE m) : matToE (eToMat Y) = Y := by
  ext ⟨i, j⟩; rfl

lemma norm_sq_matToE {m : ℕ} (A : MatR m) : ‖matToE A‖ ^ 2 = frobSq A := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, matToE, WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type]
  rfl

lemma matToE_mul_norm_le {m : ℕ} (A B : MatR m) :
    ‖matToE (A * B)‖ ≤ ‖matToE A‖ * ‖matToE B‖ := by
  have hsq : ‖matToE (A * B)‖ ^ 2 ≤ (‖matToE A‖ * ‖matToE B‖) ^ 2 := by
    rw [mul_pow, norm_sq_matToE, norm_sq_matToE, norm_sq_matToE]
    exact frobSq_mul_le A B
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1

/-- **Periodic Compact-Support `IsBoundedContDiff` Principle on `R3 × V`:**
Any `C^n` map `F : R3 × V → W` that is `2π`-periodic in `p 2` and vanishes whenever
`¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ ‖Y‖ < R)` automatically satisfies `IsBoundedContDiff n F`! -/
lemma isBoundedContDiff_periodic_supp {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} {L R : ℝ} (hL : 0 < L) (_hR : 0 < R) {F : R3 × V → W}
    (hF : ContDiff ℝ n F)
    (hper : ∀ p : R3, ∀ Y : V, F (p + mk3 0 0 (2 * Real.pi), Y) = F (p, Y))
    (hsupp : ∀ p : R3, ∀ Y : V, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ ‖Y‖ < R) → F (p, Y) = 0) :
    IsBoundedContDiff n F := by
  refine ⟨hF, fun k hk => ?_⟩
  let K_R3 : Set R3 := {p : R3 | |p 0| ≤ L / 2 ∧ |p 1| ≤ L / 2 ∧ |p 2| ≤ Real.pi}
  have hK_R3_comp : IsCompact K_R3 := by
    have hsub : K_R3 ⊆ Metric.closedBall (0 : R3) (L + Real.pi) := fun p hp => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖p‖ ^ 2 ≤ (L + Real.pi) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : p 0 ^ 2 ≤ (L / 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (half_pos hL)]; exact hp.1)
        have h1 : p 1 ^ 2 ≤ (L / 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (half_pos hL)]; exact hp.2.1)
        have h2 : p 2 ^ 2 ≤ Real.pi ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos Real.pi_pos]; exact hp.2.2)
        nlinarith [Real.pi_pos]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith [Real.pi_pos]))
        |> fun h => by rwa [Real.sqrt_sq (norm_nonneg p)] at h
    have hclosed : IsClosed K_R3 :=
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous)
        continuous_const).inter
      ((isClosed_le (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous)
        continuous_const).inter
       (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous)
        continuous_const))
    exact (isCompact_closedBall (0 : R3) (L + Real.pi)).of_isClosed_subset hclosed hsub
  let K : Set (R3 × V) := K_R3 ×ˢ Metric.closedBall (0 : V) R
  have hK_comp : IsCompact K := hK_R3_comp.prod (isCompact_closedBall (0 : V) R)
  have hcont_k : Continuous (iteratedFDeriv ℝ k F) :=
    hF.continuous_iteratedFDeriv (by exact_mod_cast hk)
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hcont_k.continuousOn
  refine ⟨max C 0, fun q => ?_⟩
  rcases q with ⟨p, Y⟩
  -- Shift `p 2` into `[-π, π]` by an integer multiple of `2π`:
  have hper_z : ∀ m : ℤ, ∀ z : R3, ∀ v : V, F (z + mk3 0 0 (m * (2 * Real.pi)), v) = F (z, v) := by
    intro m z v
    induction m using Int.induction_on with
    | zero =>
      have hz : z + mk3 0 0 (((0 : ℤ) : ℝ) * (2 * Real.pi)) = z := by
        ext j; fin_cases j <;> simp [mk3]
      rw [hz]
    | succ r ih =>
      have hstep : z + mk3 0 0 ((((r : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          (z + mk3 0 0 (((r : ℤ) : ℝ) * (2 * Real.pi))) + mk3 0 0 (2 * Real.pi) := by
        ext j; fin_cases j <;> simp [mk3]; ring
      rw [hstep, hper, ih]
    | pred r ih =>
      have hstep :
          (z + mk3 0 0 (((-(r : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) + mk3 0 0 (2 * Real.pi) =
          z + mk3 0 0 (((-(r : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) := by
        ext j; fin_cases j <;> simp [mk3]; ring
      rw [← ih, ← hstep, hper]
  let m : ℤ := -⌊(p 2 + Real.pi) / (2 * Real.pi)⌋
  let shift : R3 × V := (mk3 0 0 ((m : ℝ) * (2 * Real.pi)), 0)
  have hshift_eq : (fun z : R3 × V => F (z + shift)) = F := funext fun ⟨z, v⟩ => by
    change F (z + mk3 0 0 ((m : ℝ) * (2 * Real.pi)), v + 0) = F (z, v)
    rw [add_zero]; exact hper_z m z v
  have hiter_shift : iteratedFDeriv ℝ k F (p, Y) = iteratedFDeriv ℝ k F ((p, Y) + shift) := by
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) k shift (p, Y)
    rw [show (fun x => F (x + shift)) = F from hshift_eq] at h1
    exact h1
  rw [hiter_shift]
  set p' : R3 := p + mk3 0 0 ((m : ℝ) * (2 * Real.pi))
  have hp'2 : |p' 2| ≤ Real.pi := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    have hfl := Int.floor_le ((p 2 + Real.pi) / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one ((p 2 + Real.pi) / (2 * Real.pi))
    have h1 : (⌊(p 2 + Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ p 2 + Real.pi :=
      (le_div_iff₀ h2pi).mp hfl
    have h2 : p 2 + Real.pi < ((⌊(p 2 + Real.pi) / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp hlt
    have hp2_eq : p' 2 = p 2 + (m : ℝ) * (2 * Real.pi) := by simp [p', mk3]
    rw [hp2_eq, abs_le]; dsimp only [m]; push_cast
    constructor <;> linarith
  change ‖iteratedFDeriv ℝ k F (p', Y + 0)‖ ≤ max C 0
  rw [add_zero]
  by_cases hin : |p' 0| ≤ L / 2 ∧ |p' 1| ≤ L / 2 ∧ ‖Y‖ ≤ R
  · have hmem : (p', Y) ∈ K :=
      ⟨⟨hin.1, hin.2.1, hp'2⟩, by simpa [Metric.mem_closedBall] using hin.2.2⟩
    exact (hC (p', Y) hmem).trans (le_max_left _ _)
  · -- Open exterior where `F ≡ 0` identically, hence `iteratedFDeriv ℝ k F (p', Y) = 0`:
    have hout : L / 2 < |p' 0| ∨ L / 2 < |p' 1| ∨ R < ‖Y‖ := by
      by_contra h; push Not at h; exact hin ⟨h.1, h.2.1, h.2.2⟩
    let U : Set (R3 × V) := {q | L / 2 < |q.1 0| ∨ L / 2 < |q.1 1| ∨ R < ‖q.2‖}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const
        (continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous.comp
          continuous_fst))).union
      ((isOpen_lt continuous_const
        (continuous_abs.comp ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous.comp
          continuous_fst))).union
       (isOpen_lt continuous_const (continuous_norm.comp continuous_snd)))
    have hev : F =ᶠ[𝓝 (p', Y)] (fun _ => (0 : W)) := by
      filter_upwards [hU_open.mem_nhds hout] with q hq
      exact hsupp q.1 q.2 fun ⟨h0, h1, hY⟩ => by
        rcases hq with h0' | h1' | hY' <;> linarith
    have hiter0 : iteratedFDeriv ℝ k F (p', Y) = 0 := by
      rw [← iteratedFDerivWithin_univ,
        (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.eq_of_nhds k,
        iteratedFDerivWithin_univ]
      cases k with
      | zero => ext; rfl
      | succ k =>
        rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := R3 × V) (Nat.succ_ne_zero k) (0 : W)]; rfl
    rw [hiter0, norm_zero]
    exact le_max_right _ _

end NonAbelianFlowPassage

/-! ## Section 2b: Coupled Non-Abelian ODE Flow, Equal-Scattering Transport Passage & 3D Closure -/

section NonAbelianScatteringClosure

/-- Coupled non-abelian ODE vector field with smooth matrix-ball cutoff `ψ` (equal to `1` on
`closedBall 0 R`, supported in `ball 0 (2 R)`):
`W(p, Y) = (geodesicVecField μ p, ψ(Y) • matToE (-𝒜₁(p) * eToMat Y + eToMat Y * 𝒜₂(p)))`. -/
noncomputable def naCoupledVecField {m : ℕ} (μ : R2 → ℝ)
    (A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m) {R : ℝ} (hR : 0 < R)
    (q : R3 × MatE m) : R3 × MatE m :=
  let b : ContDiffBump (0 : MatE m) := ⟨R, 2 * R, hR, by linarith⟩
  (geodesicVecField μ q.1,
    b q.2 • matToE (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ q.1) * eToMat q.2 +
      eToMat q.2 * matConnEval2D μ A₂₀ A₂₁ Φ₂ q.1))

lemma naCoupledVecField_periodic {m : ℕ} (μ : R2 → ℝ)
    (A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m) {R : ℝ} (hR : 0 < R) (p : R3) (Y : MatE m) :
    naCoupledVecField μ A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ hR (p + mk3 0 0 (2 * Real.pi), Y) =
      naCoupledVecField μ A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ hR (p, Y) := by
  have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
    ext j; fin_cases j <;> simp [xy2, mk2, mk3]
  have h2 : (p + mk3 0 0 (2 * Real.pi)) 2 = p 2 + 2 * Real.pi := by simp [mk3]
  have hconn : ∀ A₀ A₁ Φ : R2 → MatR m,
      matConnEval2D μ A₀ A₁ Φ (p + mk3 0 0 (2 * Real.pi)) = matConnEval2D μ A₀ A₁ Φ p := by
    intro A₀ A₁ Φ
    unfold matConnEval2D
    rw [hxy, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  unfold naCoupledVecField
  rw [geodesicVecField_periodic, hconn, hconn]

/-- **Equal Non-Abelian Scattering Data along Geodesics:**
Along every geodesic `φ_t(p)` starting at `|p 0| ≤ L, |p 1| ≤ L`, the unique parallel-transport
quotient ODE `Y'(t) = -𝒜₁(φ_t(p)) Y(t) + Y(t) 𝒜₂(φ_t(p))` with `Y(-T) = I` exits with `Y(T) = I`
(equivalently, `U₁(T) = U₂(T)` for the two fundamental scattering propagators `Uᵢ' = -𝒜ᵢ Uᵢ`,
`Uᵢ(-T) = I`). -/
def HasEqualNAScatteringData {m : ℕ} (L T : ℝ) {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m) : Prop :=
  ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
    ∀ Y : ℝ → MatR m,
      (∀ i j, Continuous (fun t => Y t i j)) →
      (∀ t i j, HasDerivAt (fun s => Y s i j)
        ((-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (geodesicFlow2D hM hK t p)) * Y t +
          Y t * matConnEval2D μ A₂₀ A₂₁ Φ₂ (geodesicFlow2D hM hK t p)) i j) t) →
      Y (-T) = 1 → Y T = 1

/-- Gronwall bound on the cutoff coupled matrix ODE: any solution starting at `‖Y(t₀)‖ = √m`
stays strictly inside `closedBall 0 R` for all `|t - t₀| ≤ 2 T` whenever
`R = 2 * (Real.sqrt m + 1) * Real.exp (4 * B * T)`! -/
private lemma naCoupled_gronwall_bound {m : ℕ} {B T R t₀ : ℝ}
    (hB : 0 ≤ B) (_hT : 0 < T) (hR_eq : R = 2 * (Real.sqrt m + 1) * Real.exp (4 * B * T))
    {A₁ A₂ : ℝ → MatR m}
    (hA₁ : ∀ t, ‖matToE (A₁ t)‖ ≤ B) (hA₂ : ∀ t, ‖matToE (A₂ t)‖ ≤ B)
    {Y : ℝ → MatE m} {ψ : MatE m → ℝ} (hψ : ∀ v, |ψ v| ≤ 1)
    (hYd : ∀ t, HasDerivAt Y (ψ (Y t) • matToE (-A₁ t * eToMat (Y t) + eToMat (Y t) * A₂ t)) t)
    (hY0 : Y t₀ = matToE (1 : MatR m)) :
    ∀ t : ℝ, |t - t₀| ≤ 2 * T → ‖Y t‖ ≤ R / 2 := by
  have hY0_norm : ‖Y t₀‖ ^ 2 = (m : ℝ) := by
    rw [hY0, norm_sq_matToE]
    unfold frobSq
    have h1 : ∀ i : Fin m, (∑ j : Fin m, ((1 : MatR m) i j) ^ 2) = 1 := fun i => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [h1]
  -- Derivative of `N(t) := ‖Y t‖²`: `|N'(t)| ≤ 4 B N(t)` for all `t`!
  have hNd : ∀ t : ℝ, HasDerivAt (fun s => ‖Y s‖ ^ 2)
      (2 * inner ℝ (Y t) (ψ (Y t) • matToE (-A₁ t * eToMat (Y t) + eToMat (Y t) * A₂ t))) t := by
    intro t
    have h := (hYd t).norm_sq
    refine h.congr_deriv ?_; rw [real_inner_comm]
  have hN'_bd : ∀ t : ℝ,
      |2 * inner ℝ (Y t) (ψ (Y t) • matToE (-A₁ t * eToMat (Y t) + eToMat (Y t) * A₂ t))| ≤
        4 * B * ‖Y t‖ ^ 2 := fun t => by
    have hcs := abs_real_inner_le_norm (Y t)
      (ψ (Y t) • matToE (-A₁ t * eToMat (Y t) + eToMat (Y t) * A₂ t))
    have hnorm_rhs : ‖ψ (Y t) • matToE (-A₁ t * eToMat (Y t) + eToMat (Y t) * A₂ t)‖ ≤
        2 * B * ‖Y t‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have htri : ‖matToE (-A₁ t * eToMat (Y t) + eToMat (Y t) * A₂ t)‖ ≤
          ‖matToE (-A₁ t * eToMat (Y t))‖ + ‖matToE (eToMat (Y t) * A₂ t)‖ := by
        have hadd : matToE (-A₁ t * eToMat (Y t) + eToMat (Y t) * A₂ t) =
            matToE (-A₁ t * eToMat (Y t)) + matToE (eToMat (Y t) * A₂ t) := by
          ext ⟨i, j⟩; rfl
        rw [hadd]; exact norm_add_le _ _
      have h1 : ‖matToE (-A₁ t * eToMat (Y t))‖ ≤ B * ‖Y t‖ := by
        have hneg : ‖matToE (-A₁ t)‖ = ‖matToE (A₁ t)‖ := by
          have : matToE (-A₁ t) = -matToE (A₁ t) := by ext ⟨i, j⟩; rfl
          rw [this, norm_neg]
        calc ‖matToE (-A₁ t * eToMat (Y t))‖
            ≤ ‖matToE (-A₁ t)‖ * ‖matToE (eToMat (Y t))‖ := matToE_mul_norm_le _ _
          _ = ‖matToE (A₁ t)‖ * ‖Y t‖ := by rw [hneg, matToE_eToMat]
          _ ≤ B * ‖Y t‖ := mul_le_mul_of_nonneg_right (hA₁ t) (norm_nonneg _)
      have h2 : ‖matToE (eToMat (Y t) * A₂ t)‖ ≤ B * ‖Y t‖ := by
        calc ‖matToE (eToMat (Y t) * A₂ t)‖
            ≤ ‖matToE (eToMat (Y t))‖ * ‖matToE (A₂ t)‖ := matToE_mul_norm_le _ _
          _ = ‖Y t‖ * ‖matToE (A₂ t)‖ := by rw [matToE_eToMat]
          _ ≤ ‖Y t‖ * B := mul_le_mul_of_nonneg_left (hA₂ t) (norm_nonneg _)
          _ = B * ‖Y t‖ := mul_comm _ _
      calc |ψ (Y t)| * ‖matToE (-A₁ t * eToMat (Y t) + eToMat (Y t) * A₂ t)‖
          ≤ 1 * (2 * B * ‖Y t‖) :=
            mul_le_mul (hψ (Y t)) (htri.trans (by linarith)) (norm_nonneg _) zero_le_one
        _ = 2 * B * ‖Y t‖ := one_mul _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |inner ℝ (Y t) _| ≤ 2 * (‖Y t‖ * (2 * B * ‖Y t‖)) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left hnorm_rhs (norm_nonneg _)))
            (by norm_num)
      _ = 4 * B * ‖Y t‖ ^ 2 := by ring
  -- Integrate `e^{-4B(t-t₀)} ‖Y t‖²` (for `t ≥ t₀`) and `e^{4B(t-t₀)} ‖Y t‖²` (for `t ≤ t₀`):
  intro t ht
  have hsq_le : ‖Y t‖ ^ 2 ≤ (m : ℝ) * Real.exp (8 * B * T) := by
    rcases le_total t₀ t with hge | hle
    · let g : ℝ → ℝ := fun s => Real.exp (-4 * B * (s - t₀)) * ‖Y s‖ ^ 2
      have hgd : ∀ s, ∃ d ≤ 0, HasDerivAt g d s := fun s => by
        have he : HasDerivAt (fun τ => Real.exp (-4 * B * (τ - t₀)))
            ((-4 * B) * Real.exp (-4 * B * (s - t₀))) s := by
          have hl : HasDerivAt (fun τ => -4 * B * (τ - t₀)) (-4 * B) s := by
            simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (-4 * B)
          simpa [mul_comm] using hl.exp
        have hm := he.mul (hNd s)
        refine ⟨_, ?_, hm⟩
        have hb := (abs_le.mp (hN'_bd s)).2
        have hep : 0 < Real.exp (-4 * B * (s - t₀)) := Real.exp_pos _
        nlinarith
      have hanti : Antitone g := antitone_of_deriv_nonpos
        (fun s => (hgd s).choose_spec.2.differentiableAt)
        (fun s => by rw [(hgd s).choose_spec.2.deriv]; exact (hgd s).choose_spec.1)
      have hle_g := hanti hge
      dsimp only [g] at hle_g
      rw [sub_self, mul_zero, Real.exp_zero, one_mul, hY0_norm] at hle_g
      have hpos_e : 0 < Real.exp (4 * B * (t - t₀)) := Real.exp_pos _
      have h1 : ‖Y t‖ ^ 2 ≤ (m : ℝ) * Real.exp (4 * B * (t - t₀)) := by
        have hmul := mul_le_mul_of_nonneg_right hle_g hpos_e.le
        have hcan : Real.exp (-4 * B * (t - t₀)) * ‖Y t‖ ^ 2 * Real.exp (4 * B * (t - t₀)) =
            ‖Y t‖ ^ 2 := by
          calc _ = ‖Y t‖ ^ 2 *
              (Real.exp (-4 * B * (t - t₀)) * Real.exp (4 * B * (t - t₀))) := by ring
            _ = ‖Y t‖ ^ 2 * Real.exp 0 := by rw [← Real.exp_add]; congr 2; ring
            _ = ‖Y t‖ ^ 2 := by rw [Real.exp_zero, mul_one]
        linarith
      have ht_le : t - t₀ ≤ 2 * T := by rw [abs_of_nonneg (sub_nonneg.mpr hge)] at ht; exact ht
      have hexp_le : Real.exp (4 * B * (t - t₀)) ≤ Real.exp (8 * B * T) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg m))
    · let g : ℝ → ℝ := fun s => Real.exp (4 * B * (s - t₀)) * ‖Y s‖ ^ 2
      have hgd : ∀ s, ∃ d ≥ 0, HasDerivAt g d s := fun s => by
        have he : HasDerivAt (fun τ => Real.exp (4 * B * (τ - t₀)))
            ((4 * B) * Real.exp (4 * B * (s - t₀))) s := by
          have hl : HasDerivAt (fun τ => 4 * B * (τ - t₀)) (4 * B) s := by
            simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (4 * B)
          simpa [mul_comm] using hl.exp
        have hm := he.mul (hNd s)
        refine ⟨_, ?_, hm⟩
        have hb := (abs_le.mp (hN'_bd s)).1
        have hep : 0 < Real.exp (4 * B * (s - t₀)) := Real.exp_pos _
        nlinarith
      have hmono : Monotone g := monotone_of_deriv_nonneg
        (fun s => (hgd s).choose_spec.2.differentiableAt)
        (fun s => by rw [(hgd s).choose_spec.2.deriv]; exact (hgd s).choose_spec.1)
      have hle_g := hmono hle
      dsimp only [g] at hle_g
      rw [sub_self, mul_zero, Real.exp_zero, one_mul, hY0_norm] at hle_g
      have hpos_e : 0 < Real.exp (-4 * B * (t - t₀)) := Real.exp_pos _
      have h1 : ‖Y t‖ ^ 2 ≤ (m : ℝ) * Real.exp (-4 * B * (t - t₀)) := by
        have hmul := mul_le_mul_of_nonneg_right hle_g hpos_e.le
        have hcan : Real.exp (4 * B * (t - t₀)) * ‖Y t‖ ^ 2 * Real.exp (-4 * B * (t - t₀)) =
            ‖Y t‖ ^ 2 := by
          calc _ = ‖Y t‖ ^ 2 *
              (Real.exp (4 * B * (t - t₀)) * Real.exp (-4 * B * (t - t₀))) := by ring
            _ = ‖Y t‖ ^ 2 * Real.exp 0 := by rw [← Real.exp_add]; congr 2; ring
            _ = ‖Y t‖ ^ 2 := by rw [Real.exp_zero, mul_one]
        linarith
      have ht_le : -(t - t₀) ≤ 2 * T := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at ht; exact ht
      have hexp_le : Real.exp (-4 * B * (t - t₀)) ≤ Real.exp (8 * B * T) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg m))
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg m)] at hsqrt
  have hexp_sq : Real.sqrt (Real.exp (8 * B * T)) = Real.exp (4 * B * T) := by
    have hsq : Real.exp (8 * B * T) = (Real.exp (4 * B * T)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hexp_sq] at hsqrt
  rw [hR_eq]
  nlinarith [Real.exp_pos (4 * B * T)]

end NonAbelianScatteringClosure

/-! ## Section 2c: Non-Abelian Flow-Transport Passage & Zero-Hypothesis 3D Cube Gauge Equivalence -/

section NonAbelianMainPassage

/-- **MAIN NON-ABELIAN FLOW-TRANSPORT PASSAGE THEOREM (2D, Curved `g_μ`):**
Given a conformal metric `g_μ = e^{2μ} I₂` with `IsBoundedContDiff 3 (geodesicVecField μ)`,
geodesically convex square `(-L/2, L/2)²`, and uniform escape time `T > 0`:
if two compactly supported `C³` matrix connections & Higgs fields `(A₁₀, A₁₁, Φ₁)` and
`(A₂₀, A₂₁, Φ₂)` have **equal non-abelian parallel-transport scattering data**
(`HasEqualNAScatteringData L T hM hK A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂`), then there exists a globally
entrywise `C³`, `IsMatPestovAdmissible L U` matrix solution `U : R3 → MatR m` solving the exact
non-abelian transport PDE
`matVfX μ U p = -𝒜₁(p) (1 + U p) + (1 + U p) 𝒜₂(p)` globally on all of `ℝ³`! -/
theorem naFlow_transport_solution_of_equal_scattering_2D {m : ℕ} {L T M_μ M_A M_Φ : ℝ}
    (hL : 0 < L) (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hμ_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      Real.exp (-μ (mk2 x y)) ≤ M_μ)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK)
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
    (hscat : HasEqualNAScatteringData L T hM hK A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂) :
    ∃ U : R3 → MatR m,
      (∀ i j : Fin m, ContDiff ℝ 3 (fun p => U p i j)) ∧
      IsMatPestovAdmissible L U ∧
      ∀ p : R3, matVfX μ U p =
        -(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * (1 + U p) +
          (1 + U p) * (matConnEval2D μ A₂₀ A₂₁ Φ₂ p) := by
  -- Step 1: Global Frobenius bound `‖matToE (𝒜ᵢ p)‖ ≤ B` for ALL `p : R3`!
  let B : ℝ := M_μ * M_A + M_Φ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hconn_bd : ∀ (A₀ A₁ Φ : R2 → MatR m),
      (∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → A₀ q = 0 ∧ A₁ q = 0 ∧ Φ q = 0) →
      (∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
        frobSq (A₀ (mk2 x y)) + frobSq (A₁ (mk2 x y)) ≤ M_A ^ 2) →
      (∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
        frobSq (Φ (mk2 x y)) ≤ M_Φ ^ 2) →
      ∀ p : R3, ‖matToE (matConnEval2D μ A₀ A₁ Φ p)‖ ≤ B := by
    intro A₀ A₁ Φ hs hAb hΦb p
    by_cases hin : |p 0| < L / 2 ∧ |p 1| < L / 2
    · have hpx : p 0 ∈ Set.Icc (-L / 2) (L / 2) :=
        ⟨by linarith [(abs_le.mp hin.1.le).1], (abs_le.mp hin.1.le).2⟩
      have hpy : p 1 ∈ Set.Icc (-L / 2) (L / 2) :=
        ⟨by linarith [(abs_le.mp hin.2.le).1], (abs_le.mp hin.2.le).2⟩
      have hxy : xy2 p = mk2 (p 0) (p 1) := by ext j; fin_cases j <;> rfl
      have hpart1 : ‖matToE (Real.exp (-μ (xy2 p)) •
          (Real.cos (p 2) • A₀ (xy2 p) + Real.sin (p 2) • A₁ (xy2 p)))‖ ≤ M_μ * M_A := by
        have hsq : ‖matToE (Real.exp (-μ (xy2 p)) •
            (Real.cos (p 2) • A₀ (xy2 p) + Real.sin (p 2) • A₁ (xy2 p)))‖ ^ 2 ≤
            (M_μ * M_A) ^ 2 := by
          rw [norm_sq_matToE, frobSq_smul, hxy, mul_pow]
          have h1 : Real.exp (-μ (mk2 (p 0) (p 1))) ^ 2 ≤ M_μ ^ 2 :=
            sq_le_sq' (by linarith [Real.exp_pos (-μ (mk2 (p 0) (p 1)))])
              (hμ_bd (p 0) (p 1) hpx hpy)
          have h2 : frobSq (Real.cos (p 2) • A₀ (mk2 (p 0) (p 1)) +
              Real.sin (p 2) • A₁ (mk2 (p 0) (p 1))) ≤ M_A ^ 2 :=
            (frobSq_cos_sin_le (p 2) _ _).trans (hAb (p 0) (p 1) hpx hpy)
          exact mul_le_mul h1 h2 (frobSq_nonneg _) (sq_nonneg M_μ)
        have hsr := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hMμ hMA)] at hsr
      have hpart2 : ‖matToE (Φ (xy2 p))‖ ≤ M_Φ := by
        have hsq : ‖matToE (Φ (xy2 p))‖ ^ 2 ≤ M_Φ ^ 2 := by
          rw [norm_sq_matToE, hxy]; exact hΦb (p 0) (p 1) hpx hpy
        have hsr := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hMΦ] at hsr
      have hadd : matToE (matConnEval2D μ A₀ A₁ Φ p) =
          matToE (Real.exp (-μ (xy2 p)) •
            (Real.cos (p 2) • A₀ (xy2 p) + Real.sin (p 2) • A₁ (xy2 p))) +
          matToE (Φ (xy2 p)) := by
        ext ⟨i, j⟩; rfl
      rw [hadd]
      exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
    · obtain ⟨h0, h1, h2⟩ := hs (xy2 p) hin
      have hz : matConnEval2D μ A₀ A₁ Φ p = 0 := by
        unfold matConnEval2D; rw [h0, h1, h2]; simp
      rw [hz]; simp only [matToE, Matrix.zero_apply]
      have : (WithLp.toLp 2 fun _ : Fin m × Fin m => (0 : ℝ)) = (0 : MatE m) := by ext ⟨i, j⟩; rfl
      rw [this, norm_zero]; exact hB
  have hA1_B := hconn_bd A₁₀ A₁₁ Φ₁
    (fun q hq => ⟨(hsupp q hq).1, (hsupp q hq).2.1, (hsupp q hq).2.2.1⟩)
    hA₁_bd hΦ₁_bd
  have hA2_B := hconn_bd A₂₀ A₂₁ Φ₂
    (fun q hq => ⟨(hsupp q hq).2.2.2.1, (hsupp q hq).2.2.2.2.1, (hsupp q hq).2.2.2.2.2⟩)
    hA₂_bd hΦ₂_bd
  -- Step 2: Global `C³` coupled flow `Φ_t(p, Y)` with cutoff radius `R = 2 (√m + 1) e^{4 B T}`:
  let R : ℝ := 2 * (Real.sqrt m + 1) * Real.exp (4 * B * T)
  have hR : 0 < R := by dsimp only [R]; positivity
  let bR : ContDiffBump (0 : MatE m) := ⟨R, 2 * R, hR, by linarith⟩
  let W : R3 × MatE m → R3 × MatE m := naCoupledVecField μ A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ hR
  -- Prove `IsBoundedContDiff 3 W` component-by-component:
  have hW2_cd : ContDiff ℝ 3 (fun q : R3 × MatE m => (W q).2) := by
    have hconn_cd : ∀ (A₀ A₁ Φ : R2 → MatR m),
        (∀ i j, ContDiff ℝ 3 (fun z => A₀ z i j)) →
        (∀ i j, ContDiff ℝ 3 (fun z => A₁ z i j)) →
        (∀ i j, ContDiff ℝ 3 (fun z => Φ z i j)) →
        ∀ i j, ContDiff ℝ 3 (fun p : R3 => matConnEval2D μ A₀ A₁ Φ p i j) := by
      intro A₀ A₁ Φ h0 h1 h2 i j
      have hE : ContDiff ℝ 3 (fun p : R3 => Real.exp (-μ (xy2 p))) :=
        ((hμ.comp (contDiff_xy2.of_le le_top)).neg).exp
      have hc : ContDiff ℝ 3 (fun p : R3 => Real.cos (p 2)) :=
        (Real.contDiff_cos.comp
          (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
      have hs : ContDiff ℝ 3 (fun p : R3 => Real.sin (p 2)) :=
        (Real.contDiff_sin.comp
          (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
      have hfun : (fun p : R3 => matConnEval2D μ A₀ A₁ Φ p i j) =
          fun p => Real.exp (-μ (xy2 p)) *
            (Real.cos (p 2) * A₀ (xy2 p) i j + Real.sin (p 2) * A₁ (xy2 p) i j) +
            Φ (xy2 p) i j := funext fun p => by
        simp [matConnEval2D]; ring
      rw [hfun]
      exact (hE.mul ((hc.mul ((h0 i j).comp (contDiff_xy2.of_le le_top))).add
        (hs.mul ((h1 i j).comp (contDiff_xy2.of_le le_top))))).add
        ((h2 i j).comp (contDiff_xy2.of_le le_top))
    have hc1 := hconn_cd A₁₀ A₁₁ Φ₁ hA₁₀ hA₁₁ hΦ₁
    have hc2 := hconn_cd A₂₀ A₂₁ Φ₂ hA₂₀ hA₂₁ hΦ₂
    have hcomp_cd : ∀ ij : Fin m × Fin m, ContDiff ℝ 3 (fun q : R3 × MatE m =>
        (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ q.1) * eToMat q.2 +
          eToMat q.2 * matConnEval2D μ A₂₀ A₂₁ Φ₂ q.1) ij.1 ij.2) := fun ⟨i, j⟩ => by
      have hfun : (fun q : R3 × MatE m =>
          (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ q.1) * eToMat q.2 +
            eToMat q.2 * matConnEval2D μ A₂₀ A₂₁ Φ₂ q.1) i j) =
          fun q => (∑ k : Fin m, -(matConnEval2D μ A₁₀ A₁₁ Φ₁ q.1 i k) * q.2 (k, j)) +
            ∑ k : Fin m, q.2 (i, k) * matConnEval2D μ A₂₀ A₂₁ Φ₂ q.1 k j := funext fun q => by
        simp [Matrix.mul_apply, eToMat]
      rw [hfun]
      refine (ContDiff.sum fun k _ => ?_).add (ContDiff.sum fun k _ => ?_)
      · exact (((hc1 i k).comp contDiff_fst).neg).mul
          (((EuclideanSpace.proj (k, j) : MatE m →L[ℝ] ℝ).contDiff.of_le le_top).comp contDiff_snd)
      · exact (((EuclideanSpace.proj (i, k) : MatE m →L[ℝ] ℝ).contDiff.of_le le_top).comp
          contDiff_snd).mul ((hc2 k j).comp contDiff_fst)
    have hmat_cd : ContDiff ℝ 3 (fun q : R3 × MatE m =>
        matToE (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ q.1) * eToMat q.2 +
          eToMat q.2 * matConnEval2D μ A₂₀ A₂₁ Φ₂ q.1)) := by
      have heq : (fun q : R3 × MatE m =>
          matToE (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ q.1) * eToMat q.2 +
            eToMat q.2 * matConnEval2D μ A₂₀ A₂₁ Φ₂ q.1)) =
          (EuclideanSpace.equiv (Fin m × Fin m) ℝ).symm ∘
            (fun q ij => (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ q.1) * eToMat q.2 +
              eToMat q.2 * matConnEval2D μ A₂₀ A₂₁ Φ₂ q.1) ij.1 ij.2) := rfl
      rw [heq]
      exact (EuclideanSpace.equiv (Fin m × Fin m) ℝ).symm.toContinuousLinearMap.contDiff.comp
        (contDiff_pi.mpr hcomp_cd)
    have hb_cd : ContDiff ℝ 3 (fun q : R3 × MatE m => bR q.2) :=
      (bR.contDiff (n := (3 : ℕ))).comp contDiff_snd
    exact hb_cd.smul hmat_cd
  have hW2_bcd : IsBoundedContDiff 3 (fun q : R3 × MatE m => (W q).2) := by
    refine isBoundedContDiff_periodic_supp hL (by linarith : 0 < 2 * R) hW2_cd
      (fun p Y => congrArg Prod.snd (naCoupledVecField_periodic μ A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ hR p Y))
      (fun p Y hout => ?_)
    by_cases hY : ‖Y‖ < 2 * R
    · have hp_out : ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) := fun ⟨h0, h1⟩ => hout ⟨h0, h1, hY⟩
      obtain ⟨h10, h11, h1f, h20, h21, h2f⟩ := hsupp (xy2 p) hp_out
      have h1z : matConnEval2D μ A₁₀ A₁₁ Φ₁ p = 0 := by
        unfold matConnEval2D; rw [h10, h11, h1f]; simp
      have h2z : matConnEval2D μ A₂₀ A₂₁ Φ₂ p = 0 := by
        unfold matConnEval2D; rw [h20, h21, h2f]; simp
      change bR Y • matToE _ = 0
      rw [h1z, h2z]; simp only [neg_zero, zero_mul, mul_zero, add_zero]
      have : matToE (0 : MatR m) = (0 : MatE m) := by ext ⟨i, j⟩; rfl
      rw [this, smul_zero]
    · push Not at hY
      have hb0 : bR Y = 0 := bR.zero_of_le_dist (by simpa [dist_zero_right] using hY)
      change bR Y • _ = 0
      rw [hb0, zero_smul]
  have hW1_bcd : IsBoundedContDiff 3 (fun q : R3 × MatE m => (W q).1) :=
    isBoundedContDiff_comp_clm_right (ContinuousLinearMap.fst ℝ R3 (MatE m)) hW_c3
  have hW_bcd : IsBoundedContDiff 3 W := by
    let inl : R3 →L[ℝ] R3 × MatE m := ContinuousLinearMap.inl ℝ R3 (MatE m)
    let inr : MatE m →L[ℝ] R3 × MatE m := ContinuousLinearMap.inr ℝ R3 (MatE m)
    have hsplit : W = (inl ∘ fun q => (W q).1) + (inr ∘ fun q => (W q).2) := by
      funext q; ext <;> simp [inl, inr]
    rw [hsplit]
    refine ⟨(inl.contDiff.comp hW1_bcd.1).add (inr.contDiff.comp hW2_bcd.1), fun k hk => ?_⟩
    obtain ⟨C1, hC1⟩ := hW1_bcd.2 k hk
    obtain ⟨C2, hC2⟩ := hW2_bcd.2 k hk
    refine ⟨‖inl‖ * max C1 0 + ‖inr‖ * max C2 0, fun q => ?_⟩
    rw [iteratedFDeriv_add_apply
      ((inl.contDiff.comp hW1_bcd.1).of_le (by exact_mod_cast hk)).contDiffAt
      ((inr.contDiff.comp hW2_bcd.1).of_le (by exact_mod_cast hk)).contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (inl.norm_iteratedFDeriv_comp_left (hW1_bcd.1.contDiffAt (x := q))
        (by exact_mod_cast hk)).trans
        (mul_le_mul_of_nonneg_left ((hC1 q).trans (le_max_left _ _)) (norm_nonneg _))
    · exact (inr.norm_iteratedFDeriv_comp_left (hW2_bcd.1.contDiffAt (x := q))
        (by exact_mod_cast hk)).trans
        (mul_le_mul_of_nonneg_left ((hC2 q).trans (le_max_left _ _)) (norm_nonneg _))
  obtain ⟨MW, KW, hMW, hKW⟩ := isBoundedContDiff_bounds (by norm_num) hW_bcd
  let Φ : ℝ → R3 × MatE m → R3 × MatE m := odeGlobalFlow hMW hKW
  have hΦ_c3 : ContDiff ℝ 3 (fun q : (R3 × MatE m) × ℝ => Φ q.2 q.1) :=
    odeGlobalFlow_contDiff 3 (by norm_num) hW_bcd hMW hKW
  have hflow_c3 : ContDiff ℝ 3 (fun q : R3 × ℝ => geodesicFlow2D hM hK q.2 q.1) :=
    odeGlobalFlow_contDiff 3 (by norm_num) hW_c3 hM hK
  -- First component of `Φ t (p, Y)` equals `geodesicFlow2D hM hK t p` identically!
  have hΦ_fst : ∀ (t : ℝ) (p : R3) (Y : MatE m), (Φ t (p, Y)).1 = geodesicFlow2D hM hK t p := by
    intro t p Y
    have h1 := odeGlobalFlow_unique hM hK
      (γ := fun s => (Φ s (p, Y)).1) (x := p)
      (by simp [Φ, odeGlobalFlow_zero])
      (fun s => by
        have hd := (ContinuousLinearMap.fst ℝ R3 (MatE m)).hasFDerivAt.comp_hasDerivAt s
          (odeGlobalFlow_hasDerivAt hMW hKW (p, Y) s)
        simpa [Function.comp_def, Φ, W, naCoupledVecField] using hd)
    exact h1 t
  -- Any trajectory starting at `(p, matToE 1)` stays inside `closedBall 0 (R/2)` for `|t| ≤ 2 T`,
  -- hence solves the TRUE un-cutoff matrix ODE on `[-2T, 2T]`!
  have hΦ_true_ode : ∀ (p : R3) (t : ℝ), |t| ≤ 2 * T →
      HasDerivAt (fun s => (Φ s (p, matToE (1 : MatR m))).2)
        (matToE (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (geodesicFlow2D hM hK t p)) *
            eToMat (Φ t (p, matToE (1 : MatR m))).2 +
          eToMat (Φ t (p, matToE (1 : MatR m))).2 *
            matConnEval2D μ A₂₀ A₂₁ Φ₂ (geodesicFlow2D hM hK t p))) t := by
    intro p t ht
    have hd_all : ∀ s, HasDerivAt (fun τ => (Φ τ (p, matToE (1 : MatR m))).2)
        (bR (Φ s (p, matToE (1 : MatR m))).2 •
          matToE (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (geodesicFlow2D hM hK s p)) *
              eToMat (Φ s (p, matToE (1 : MatR m))).2 +
            eToMat (Φ s (p, matToE (1 : MatR m))).2 *
              matConnEval2D μ A₂₀ A₂₁ Φ₂ (geodesicFlow2D hM hK s p))) s := fun s => by
      have hd := (ContinuousLinearMap.snd ℝ R3 (MatE m)).hasFDerivAt.comp_hasDerivAt s
        (odeGlobalFlow_hasDerivAt hMW hKW (p, matToE (1 : MatR m)) s)
      simpa [Function.comp_def, Φ, W, naCoupledVecField, hΦ_fst] using hd
    have hψ_le : ∀ v : MatE m, |bR v| ≤ 1 := fun v => by
      rw [abs_of_nonneg bR.nonneg]; exact bR.le_one
    have hgron := naCoupled_gronwall_bound hB hesc.1 (t₀ := 0) rfl
      (fun s => hA1_B _) (fun s => hA2_B _) hψ_le hd_all
      (by simp [Φ, odeGlobalFlow_zero]) t (by simpa using ht)
    have hb1 : bR (Φ t (p, matToE (1 : MatR m))).2 = 1 :=
      bR.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith)
    have hdt := hd_all t
    rwa [hb1, one_smul] at hdt
  -- Step 3: Define `G₀(p) := eToMat (Φ (-T) (geodesicFlow2D hM hK T p, matToE 1)).2`
  -- and `U(p) := boxCutoff2D hL (xy2 p) • (G₀(p) - 1)`!
  let G₀E : R3 → MatE m := fun p => (Φ (-T) (geodesicFlow2D hM hK T p, matToE (1 : MatR m))).2
  let G₀ : R3 → MatR m := fun p => eToMat (G₀E p)
  let U : R3 → MatR m := fun p => boxCutoff2D hL (xy2 p) • (G₀ p - 1)
  have hG₀E_c3 : ContDiff ℝ 3 G₀E := by
    have hφT : ContDiff ℝ 3 (fun p : R3 => geodesicFlow2D hM hK T p) :=
      hflow_c3.comp (contDiff_id.prodMk contDiff_const)
    have hin : ContDiff ℝ 3 (fun p : R3 => ((geodesicFlow2D hM hK T p, matToE (1 : MatR m)), -T)) :=
      (hφT.prodMk contDiff_const).prodMk contDiff_const
    exact contDiff_snd.comp (hΦ_c3.comp hin)
  have hU_c3 : ∀ i j : Fin m, ContDiff ℝ 3 (fun p => U p i j) := fun i j => by
    have hχ : ContDiff ℝ 3 (fun p : R3 => boxCutoff2D hL (xy2 p)) :=
      ((contDiff_boxCutoff2D hL).of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (contDiff_xy2.of_le le_top)
    have hGij : ContDiff ℝ 3 (fun p : R3 => G₀ p i j) :=
      ((EuclideanSpace.proj (i, j) : MatE m →L[ℝ] ℝ).contDiff.of_le le_top).comp hG₀E_c3
    have hfun : (fun p : R3 => U p i j) =
        fun p => boxCutoff2D hL (xy2 p) * (G₀ p i j - (1 : MatR m) i j) :=
      funext fun p => by simp [U]
    rw [hfun]
    exact hχ.mul (hGij.sub contDiff_const)
  -- `2π`-periodicity of `G₀` and `U`:
  have hG₀E_per : ∀ p : R3, G₀E (p + mk3 0 0 (2 * Real.pi)) = G₀E p := fun p => by
    have hφ_sh : geodesicFlow2D hM hK T (p + mk3 0 0 (2 * Real.pi)) =
        geodesicFlow2D hM hK T p + mk3 0 0 (2 * Real.pi) :=
      odeGlobalFlow_add_const hM hK (geodesicVecField_periodic μ) T p
    have hW_per : ∀ q : R3 × MatE m, W (q + (mk3 0 0 (2 * Real.pi), 0)) = W q := fun ⟨z, v⟩ => by
      change W (z + mk3 0 0 (2 * Real.pi), v + 0) = W (z, v)
      rw [add_zero]; exact naCoupledVecField_periodic μ A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ hR z v
    have hΦ_sh := odeGlobalFlow_add_const hMW hKW hW_per (-T)
      (geodesicFlow2D hM hK T p, matToE (1 : MatR m))
    dsimp only [G₀E]
    rw [hφ_sh]
    rw [show (geodesicFlow2D hM hK T p, matToE (1 : MatR m)) + (mk3 0 0 (2 * Real.pi), 0) =
      (geodesicFlow2D hM hK T p + mk3 0 0 (2 * Real.pi), matToE 1) by simp] at hΦ_sh
    have := congrArg Prod.snd hΦ_sh
    simpa [Φ] using this
  -- Constant-I lemma: if `φ_s(p)` stays outside `(-L/2, L/2)²` for all `s` between `a` and `b`,
  -- then `Φ (b - a) (φ_a(p), matToE 1) = (φ_b(p), matToE 1)`!
  have hconst_out : ∀ (q : R3) (s : ℝ),
      (∀ τ ∈ Set.uIcc 0 s, ¬ (|xy2 (geodesicFlow2D hM hK τ q) 0| < L / 2 ∧
        |xy2 (geodesicFlow2D hM hK τ q) 1| < L / 2)) →
      Φ s (q, matToE (1 : MatR m)) = (geodesicFlow2D hM hK s q, matToE (1 : MatR m)) := by
    intro q s hout
    -- Show `t ↦ (Φ t (q, matToE 1)).2 - matToE 1` is `0` on `uIcc 0 s` via derivative = 0!
    -- Even simpler: let `β(τ) = (φ_τ(q), matToE 1)` solves the ODE `W(β τ) = β'(τ)` on `uIcc 0 s`?
    -- Better: `hD(τ) := eToMat (Φ τ (q, matToE 1)).2 - 1` satisfies linear ODE with zero forcing
    -- on `uIcc 0 s` since `𝒜₁ = 𝒜₂ = 0` on `uIcc 0 s`, so derivative of `(Φ τ ...).2` is `0`!
    have hderiv0 : ∀ τ ∈ Set.uIcc 0 s,
        HasDerivAt (fun r => (Φ r (q, matToE (1 : MatR m))).2) 0 τ := fun τ hτ => by
      have hd := (ContinuousLinearMap.snd ℝ R3 (MatE m)).hasFDerivAt.comp_hasDerivAt τ
        (odeGlobalFlow_hasDerivAt hMW hKW (q, matToE (1 : MatR m)) τ)
      have houtτ := hout τ hτ
      obtain ⟨h10, h11, h1f, h20, h21, h2f⟩ := hsupp (xy2 (geodesicFlow2D hM hK τ q)) houtτ
      have h1z : matConnEval2D μ A₁₀ A₁₁ Φ₁ (geodesicFlow2D hM hK τ q) = 0 := by
        unfold matConnEval2D; rw [h10, h11, h1f]; simp
      have h2z : matConnEval2D μ A₂₀ A₂₁ Φ₂ (geodesicFlow2D hM hK τ q) = 0 := by
        unfold matConnEval2D; rw [h20, h21, h2f]; simp
      refine hd.congr_deriv ?_
      change (W (Φ τ (q, matToE (1 : MatR m)))).2 = 0
      simp only [W, naCoupledVecField, hΦ_fst, h1z, h2z, neg_zero, zero_mul, mul_zero, add_zero]
      have : matToE (0 : MatR m) = (0 : MatE m) := by ext ⟨i, j⟩; rfl
      rw [this, smul_zero]
    have h2 : (Φ s (q, matToE (1 : MatR m))).2 = matToE (1 : MatR m) := by
      by_cases hs0 : s = 0
      · subst hs0; simp [Φ, odeGlobalFlow_zero]
      · have hud : UniqueDiffOn ℝ (Set.uIcc 0 s) :=
          uniqueDiffOn_Icc (lt_of_le_of_ne min_le_max (by
            rcases lt_or_gt_of_ne hs0 with hlt | hgt
            · rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hlt.ne
            · rw [min_eq_left hgt.le, max_eq_right hgt.le]; exact hgt.ne))
        have heq := (convex_uIcc (0 : ℝ) s).is_const_of_fderivWithin_eq_zero
          (fun r hr => (hderiv0 r hr).hasFDerivAt.differentiableAt.differentiableWithinAt)
          (fun r hr => by
            have hfd := (hderiv0 r hr).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hud r hr)
            rw [hfd]; ext v; simp)
          Set.right_mem_uIcc Set.left_mem_uIcc
        simpa [Φ, odeGlobalFlow_zero] using heq
    exact Prod.ext (hΦ_fst s q _) h2
  -- Step 4: `G₀ p = 1` on `[-L, L]² \ (-L/2, L/2)²` via convexity + `hscat`!
  have hG₀_one_shell : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → G₀ p = 1 := by
    intro p hp0 hp1 hp_out
    by_cases hpos : ∃ t₂ : ℝ, 0 < t₂ ∧
        (|xy2 (geodesicFlow2D hM hK t₂ p) 0| < L / 2 ∧
          |xy2 (geodesicFlow2D hM hK t₂ p) 1| < L / 2)
    · obtain ⟨t₂, ht₂_pos, ht₂_0, ht₂_1⟩ := hpos
      have hneg_out : ∀ t₁ : ℝ, t₁ ≤ 0 →
          ¬ (|xy2 (geodesicFlow2D hM hK t₁ p) 0| < L / 2 ∧
            |xy2 (geodesicFlow2D hM hK t₁ p) 1| < L / 2) := by
        intro t₁ ht₁ ⟨hin0, hin1⟩
        have hmid := hconv p t₁ t₂ 0 ht₁ ht₂_pos.le hin0 hin1 ht₂_0 ht₂_1
        rw [geodesicFlow2D, odeGlobalFlow_zero] at hmid
        exact hp_out ⟨hmid.1, hmid.2⟩
      -- Define `Y(t) := eToMat (Φ (t + T) (φ_{-T}(p), matToE 1)).2` for `t ∈ [-T, T]`:
      -- Wait: `Y(-T) = 1`, `Y(0) = 1` (by `hconst_out` on `[-T, 0]`!), and `Y` satisfies the
      -- true ODE on `[-T, T]` (`|t + T| ≤ 2 T`!), so `hscat` gives `Y(T) = 1`!
      let qm : R3 := geodesicFlow2D hM hK (-T) p
      -- For `t ∈ [-T, T]`, `Φ (t + T) (qm, 1)` satisfies true ODE!
      have hY0 : Φ T (qm, matToE (1 : MatR m)) = (p, matToE (1 : MatR m)) := by
        have h := hconst_out qm T fun τ hτ => by
          rw [Set.uIcc_of_le hesc.1.le] at hτ
          have hsh : geodesicFlow2D hM hK τ qm = geodesicFlow2D hM hK (τ - T) p := by
            dsimp only [qm, geodesicFlow2D]; rw [← odeGlobalFlow_add, sub_eq_add_neg]
          rw [hsh]
          exact hneg_out (τ - T) (by linarith [hτ.2])
        have hqp : geodesicFlow2D hM hK T qm = p := by
          dsimp only [qm, geodesicFlow2D]
          rw [← odeGlobalFlow_add, add_neg_cancel, odeGlobalFlow_zero]
        rwa [hqp] at h
      -- Now run `Z(t) := eToMat (Φ t (p, matToE 1)).2` on `[-T, T]`:
      -- Note `Φ (-T) (p, 1) = Φ (-T) (Φ T (qm, 1)) = (qm, 1)`, so `Z(-T) = 1`!
      -- Wait: `Z` might only satisfy the true ODE for `|t| ≤ 2T`! On ALL of `ℝ`?
      -- `hscat` requires `∀ t` — extend `Z` outside `[-T, T]` to stay constant `Z(±T)` since
      -- `𝒜₁ = 𝒜₂ = 0` for `|t| ≥ T` (`hesc.2`)!
      have hΦ_mT : Φ (-T) (p, matToE (1 : MatR m)) = (qm, matToE (1 : MatR m)) := by
        rw [← hY0]; dsimp only [Φ]; rw [← odeGlobalFlow_add, neg_add_cancel, odeGlobalFlow_zero]
      have hZ_true : ∀ t : ℝ, HasDerivAt (fun s => (Φ s (p, matToE (1 : MatR m))).2)
          (matToE (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (geodesicFlow2D hM hK t p)) *
              eToMat (Φ t (p, matToE (1 : MatR m))).2 +
            eToMat (Φ t (p, matToE (1 : MatR m))).2 *
              matConnEval2D μ A₂₀ A₂₁ Φ₂ (geodesicFlow2D hM hK t p))) t := fun t => by
        by_cases ht : |t| ≤ 2 * T
        · exact hΦ_true_ode p t ht
        · push Not at ht
          have hout_t : ¬ (|xy2 (geodesicFlow2D hM hK t p) 0| < L / 2 ∧
              |xy2 (geodesicFlow2D hM hK t p) 1| < L / 2) :=
            hesc.2 p hp0 hp1 t (by linarith [hesc.1])
          obtain ⟨h10, h11, h1f, h20, h21, h2f⟩ := hsupp (xy2 (geodesicFlow2D hM hK t p)) hout_t
          have h1z : matConnEval2D μ A₁₀ A₁₁ Φ₁ (geodesicFlow2D hM hK t p) = 0 := by
            unfold matConnEval2D; rw [h10, h11, h1f]; simp
          have h2z : matConnEval2D μ A₂₀ A₂₁ Φ₂ (geodesicFlow2D hM hK t p) = 0 := by
            unfold matConnEval2D; rw [h20, h21, h2f]; simp
          have hd := (ContinuousLinearMap.snd ℝ R3 (MatE m)).hasFDerivAt.comp_hasDerivAt t
            (odeGlobalFlow_hasDerivAt hMW hKW (p, matToE (1 : MatR m)) t)
          refine hd.congr_deriv ?_
          change (W (Φ t (p, matToE (1 : MatR m)))).2 = _
          simp only [W, naCoupledVecField, hΦ_fst, h1z, h2z, neg_zero, zero_mul, mul_zero, add_zero]
          have : matToE (0 : MatR m) = (0 : MatE m) := by ext ⟨i, j⟩; rfl
          rw [this, smul_zero]
      have hZT : eToMat (Φ T (p, matToE (1 : MatR m))).2 = 1 := by
        refine hscat p hp0 hp1 (fun t => eToMat (Φ t (p, matToE (1 : MatR m))).2)
          (fun i j => ((EuclideanSpace.proj (i, j) : MatE m →L[ℝ] ℝ).continuous.comp
            (continuous_snd.comp ((odeGlobalFlow_continuous hMW hKW).comp
              (continuous_const.prodMk continuous_id)))))
          (fun t i j => by
            have hc := (EuclideanSpace.proj (i, j) : MatE m →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
              (hZ_true t)
            simpa [Function.comp_def, eToMat, matToE] using hc)
          (by rw [hΦ_mT]; exact eToMat_matToE 1)
      -- Therefore `Φ T (p, matToE 1) = (φ_T(p), matToE 1)`! Applying `Φ (-T)` gives `G₀ p = 1`!
      have hΦT_eq : Φ T (p, matToE (1 : MatR m)) =
          (geodesicFlow2D hM hK T p, matToE (1 : MatR m)) := by
        refine Prod.ext (hΦ_fst T p _) ?_
        rw [← matToE_eToMat (Φ T (p, matToE (1 : MatR m))).2, hZT]
      dsimp only [G₀, G₀E]
      rw [← hΦT_eq]
      dsimp only [Φ]
      rw [← odeGlobalFlow_add, neg_add_cancel, odeGlobalFlow_zero]
      exact eToMat_matToE 1
    · push Not at hpos
      -- Trajectory never enters `(-L/2, L/2)²` for `τ ∈ [0, T]`, so `Φ T (p, 1) = (φ_T(p), 1)`!
      have hΦT_eq : Φ T (p, matToE (1 : MatR m)) =
          (geodesicFlow2D hM hK T p, matToE (1 : MatR m)) :=
        hconst_out p T fun τ hτ => by
          rw [Set.uIcc_of_le hesc.1.le] at hτ
          by_cases hτ0 : τ = 0
          · subst hτ0; rw [geodesicFlow2D, odeGlobalFlow_zero]; exact hp_out
          · exact fun ⟨h0, h1⟩ => not_le_of_gt h1 (hpos τ (lt_of_le_of_ne hτ.1 (Ne.symm hτ0)) h0)
      dsimp only [G₀, G₀E]
      rw [← hΦT_eq]
      dsimp only [Φ]
      rw [← odeGlobalFlow_add, neg_add_cancel, odeGlobalFlow_zero]
      exact eToMat_matToE 1
  -- Step 5: `U p = 0` everywhere outside `(-L/2, L/2)² × ℝ` → `IsMatPestovAdmissible L U`!
  have hU_zero_out : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → U p = 0 := fun p hp_out => by
    dsimp only [U]
    by_cases hbox : |p 0| ≤ L ∧ |p 1| ≤ L
    · rw [hG₀_one_shell p hbox.1 hbox.2 hp_out, sub_self, smul_zero]
    · rw [not_and_or, not_le, not_le] at hbox
      rw [boxCutoff2D_eq_zero hL (hbox.imp le_of_lt le_of_lt), zero_smul]
  have hadm : IsMatPestovAdmissible L U := by
    intro i j
    refine ⟨fun x y θ => ?_, fun y θ => ⟨?_, ?_⟩, fun x θ => ⟨?_, ?_⟩⟩
    · have hadd : mk3 x y (θ + 2 * Real.pi) = mk3 x y θ + mk3 0 0 (2 * Real.pi) := by
        ext k; fin_cases k <;> simp [mk3]
      have hxy : xy2 (mk3 x y (θ + 2 * Real.pi)) = xy2 (mk3 x y θ) := by
        ext k; fin_cases k <;> simp [xy2, mk2, mk3]
      dsimp only [U, G₀]; rw [hxy, hadd, hG₀E_per]
    · dsimp only
      rw [hU_zero_out (mk3 (L / 2) y θ) (by simp [mk3, abs_of_pos (half_pos hL)])]; rfl
    · dsimp only
      rw [hU_zero_out (mk3 (-L / 2) y θ) (by simp [mk3, neg_div, abs_of_pos (half_pos hL)])]; rfl
    · dsimp only
      rw [hU_zero_out (mk3 x (L / 2) θ) (by simp [mk3, abs_of_pos (half_pos hL)])]; rfl
    · dsimp only
      rw [hU_zero_out (mk3 x (-L / 2) θ) (by simp [mk3, neg_div, abs_of_pos (half_pos hL)])]; rfl
  -- Step 6: Global non-abelian transport PDE `matVfX μ U p = -𝒜₁(p)(1+U p) + (1+U p)𝒜₂(p)`:
  have hPDE : ∀ p : R3, matVfX μ U p =
      -(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * (1 + U p) +
        (1 + U p) * (matConnEval2D μ A₂₀ A₂₁ Φ₂ p) := by
    intro p
    by_cases hin : |p 0| ≤ L / 2 ∧ |p 1| ≤ L / 2
    · -- On the open set `(-3L/4, 3L/4)² × ℝ`, `U = G₀ - 1` identically!
      have hev_U : ∀ i j, (fun q => U q i j) =ᶠ[𝓝 p] (fun q => G₀ q i j - (1 : MatR m) i j) := by
        intro i j
        let V : Set R3 := {q : R3 | |q 0| < 3 * L / 4 ∧ |q 1| < 3 * L / 4}
        have hV_open : IsOpen V :=
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous)
            continuous_const).inter
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous)
            continuous_const)
        filter_upwards [hV_open.mem_nhds ⟨by linarith [hin.1], by linarith [hin.2]⟩] with q hq
        have hq0 : |xy2 q 0| ≤ 3 * L / 4 := by simpa [xy2, mk2] using hq.1.le
        have hq1 : |xy2 q 1| ≤ 3 * L / 4 := by simpa [xy2, mk2] using hq.2.le
        simp [U, boxCutoff2D_eq_one hL hq0 hq1]
      have hUp : 1 + U p = G₀ p := by
        dsimp only [U]
        have hp0' : |xy2 p 0| ≤ 3 * L / 4 := by simp [xy2, mk2]; linarith [hin.1]
        have hp1' : |xy2 p 1| ≤ 3 * L / 4 := by simp [xy2, mk2]; linarith [hin.2]
        rw [boxCutoff2D_eq_one hL hp0' hp1', one_smul]
        abel
      -- For all `s ∈ [0, T]`, `Φ (-s) (φ_{T+s}(p), 1) = (φ_T(p), 1)` since `φ_τ(p) ∉ (-L/2, L/2)²`
      -- for all `τ ≥ T`! Hence `G₀E (φ_s(p)) = (Φ s (p, G₀E p)).2` for all `s ∈ [0, T]`!
      have hflow_G₀ : ∀ s ∈ Set.Icc (0 : ℝ) T,
          G₀E (geodesicFlow2D hM hK s p) = (Φ s (p, G₀E p)).2 := fun s hs => by
        have hstep : Φ (-s) (geodesicFlow2D hM hK (T + s) p, matToE (1 : MatR m)) =
            (geodesicFlow2D hM hK T p, matToE (1 : MatR m)) := by
          have h := hconst_out (geodesicFlow2D hM hK (T + s) p) (-s) fun τ hτ => by
            rw [Set.uIcc_of_ge (by linarith [hs.1])] at hτ
            have hsh : geodesicFlow2D hM hK τ (geodesicFlow2D hM hK (T + s) p) =
                geodesicFlow2D hM hK (T + s + τ) p := by
              dsimp only [geodesicFlow2D]; rw [← odeGlobalFlow_add]; congr 1; ring
            rw [hsh]
            exact hesc.2 p (by linarith [hin.1]) (by linarith [hin.2]) (T + s + τ)
              (by rw [abs_of_pos (by linarith [hesc.1, hτ.1])]; linarith [hτ.1])
          have hsh : geodesicFlow2D hM hK (-s) (geodesicFlow2D hM hK (T + s) p) =
              geodesicFlow2D hM hK T p := by
            dsimp only [geodesicFlow2D]; rw [← odeGlobalFlow_add]; congr 1; ring
          rwa [hsh] at h
        have hφ_add : geodesicFlow2D hM hK T (geodesicFlow2D hM hK s p) =
            geodesicFlow2D hM hK (T + s) p := by
          dsimp only [geodesicFlow2D]; rw [← odeGlobalFlow_add]
        dsimp only [G₀E]
        rw [hφ_add]
        have hsplit_t : -T = (s - T) + (-s) := by ring
        have hgrp : Φ (-T) (geodesicFlow2D hM hK (T + s) p, matToE (1 : MatR m)) =
            Φ (s - T) (Φ (-s) (geodesicFlow2D hM hK (T + s) p, matToE (1 : MatR m))) := by
          dsimp only [Φ]; rw [← odeGlobalFlow_add, ← hsplit_t]
        rw [hgrp, hstep]
        have hgrp2 : Φ (s - T) (geodesicFlow2D hM hK T p, matToE (1 : MatR m)) =
            Φ s (Φ (-T) (geodesicFlow2D hM hK T p, matToE (1 : MatR m))) := by
          dsimp only [Φ]; rw [← odeGlobalFlow_add, sub_eq_add_neg]
        have hpair : Φ (-T) (geodesicFlow2D hM hK T p, matToE (1 : MatR m)) = (p, G₀E p) := by
          refine Prod.ext ?_ rfl
          rw [hΦ_fst]; dsimp only [geodesicFlow2D]
          rw [← odeGlobalFlow_add, neg_add_cancel, odeGlobalFlow_zero]
        rw [hgrp2, hpair]
      -- Also `‖G₀E p‖ ≤ R / 2 < R`, so `bR (G₀E p) = 1`!
      have hbG₀ : bR (G₀E p) = 1 := by
        have hψ_le : ∀ v : MatE m, |bR v| ≤ 1 := fun v => by
          rw [abs_of_nonneg bR.nonneg]; exact bR.le_one
        have hd_all : ∀ s, HasDerivAt
            (fun τ => (Φ τ (geodesicFlow2D hM hK T p, matToE (1 : MatR m))).2)
            (bR (Φ s (geodesicFlow2D hM hK T p, matToE (1 : MatR m))).2 •
              matToE (-(matConnEval2D μ A₁₀ A₁₁ Φ₁
                    (geodesicFlow2D hM hK s (geodesicFlow2D hM hK T p))) *
                  eToMat (Φ s (geodesicFlow2D hM hK T p, matToE (1 : MatR m))).2 +
                eToMat (Φ s (geodesicFlow2D hM hK T p, matToE (1 : MatR m))).2 *
                  matConnEval2D μ A₂₀ A₂₁ Φ₂
                    (geodesicFlow2D hM hK s (geodesicFlow2D hM hK T p)))) s :=
          fun s => by
            have hd := (ContinuousLinearMap.snd ℝ R3 (MatE m)).hasFDerivAt.comp_hasDerivAt s
              (odeGlobalFlow_hasDerivAt hMW hKW (geodesicFlow2D hM hK T p, matToE (1 : MatR m)) s)
            simpa [Function.comp_def, Φ, W, naCoupledVecField, hΦ_fst] using hd
        have hgron := naCoupled_gronwall_bound hB hesc.1 (t₀ := 0) rfl
          (fun s => hA1_B _) (fun s => hA2_B _) hψ_le hd_all
          (by simp [Φ, odeGlobalFlow_zero]) (-T)
          (by rw [sub_zero, abs_neg, abs_of_pos hesc.1]; linarith [hesc.1])
        exact bR.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      ext i j
      rw [hUp]
      change vfX μ (fun q => U q i j) p = _
      rw [← fderiv_geodesicVecField_eq_vfX, (hev_U i j).fderiv_eq]
      -- Compute right derivative at `s = 0` on `[0, T]` of `s ↦ G₀E (φ_s(p)) (i, j)`:
      have hd1 : HasDerivWithinAt
          (fun s => (G₀E (geodesicFlow2D hM hK s p)) (i, j) - (1 : MatR m) i j)
          (fderiv ℝ (fun q => G₀ q i j - (1 : MatR m) i j) p (geodesicVecField μ p))
          (Set.Icc 0 T) 0 := by
        have h0 : HasDerivAt (fun s => geodesicFlow2D hM hK s p) (geodesicVecField μ p) 0 := by
          have := odeGlobalFlow_hasDerivAt hM hK p 0; rwa [odeGlobalFlow_zero] at this
        have hcd_ij : ContDiff ℝ 3 (fun q => G₀ q i j - (1 : MatR m) i j) :=
          (((EuclideanSpace.proj (i, j) : MatE m →L[ℝ] ℝ).contDiff.of_le le_top).comp hG₀E_c3).sub
            contDiff_const
        have hfd : HasFDerivAt (fun q => G₀ q i j - (1 : MatR m) i j)
            (fderiv ℝ (fun q => G₀ q i j - (1 : MatR m) i j) p) (geodesicFlow2D hM hK 0 p) := by
          rw [geodesicFlow2D, odeGlobalFlow_zero]
          exact (hcd_ij.differentiable (by norm_num) p).hasFDerivAt
        have hc := hfd.comp_hasDerivAt 0 h0
        exact hc.hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun s => (Φ s (p, G₀E p)).2 (i, j) - (1 : MatR m) i j)
          ((-(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * G₀ p + G₀ p * matConnEval2D μ A₂₀ A₂₁ Φ₂ p) i j)
          (Set.Icc 0 T) 0 := by
        have hd_flow := (ContinuousLinearMap.snd ℝ R3 (MatE m)).hasFDerivAt.comp_hasDerivAt 0
          (odeGlobalFlow_hasDerivAt hMW hKW (p, G₀E p) 0)
        have hd_ij := (EuclideanSpace.proj (i, j) : MatE m →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
          hd_flow
        have hd_sub : HasDerivAt (fun s => (Φ s (p, G₀E p)).2 (i, j) - (1 : MatR m) i j)
            ((-(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * G₀ p + G₀ p * matConnEval2D μ A₂₀ A₂₁ Φ₂ p) i j)
            0 :=
          (hd_ij.fun_sub (hasDerivAt_const (0 : ℝ) ((1 : MatR m) i j))).congr_deriv (by
            change (W (Φ 0 (p, G₀E p))).2 (i, j) - 0 = _
            simp only [Φ, odeGlobalFlow_zero, W, naCoupledVecField, sub_zero]
            change (bR (G₀E p) • matToE (-(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * eToMat (G₀E p) +
              eToMat (G₀E p) * matConnEval2D μ A₂₀ A₂₁ Φ₂ p)) (i, j) = _
            rw [hbG₀, one_smul]; rfl)
        exact hd_sub.hasDerivWithinAt
      have hagree : Set.EqOn
          (fun s => (G₀E (geodesicFlow2D hM hK s p)) (i, j) - (1 : MatR m) i j)
          (fun s => (Φ s (p, G₀E p)).2 (i, j) - (1 : MatR m) i j) (Set.Icc 0 T) :=
        fun s hs => by dsimp only; rw [hflow_G₀ s hs]
      have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 T) 0 :=
        uniqueDiffOn_Icc hesc.1 0 ⟨le_rfl, hesc.1.le⟩
      exact hud.eq_deriv _
        (hd1.congr (fun s hs => (hagree hs).symm) (hagree ⟨le_rfl, hesc.1.le⟩).symm) hd2
    · -- Exterior open set: `U ≡ 0` near `p` and `𝒜₁(p) = 𝒜₂(p) = 0`, so `0 = 0`!
      rw [not_and_or, not_le, not_le] at hin
      let V : Set R3 := {q : R3 | L / 2 < |q 0| ∨ L / 2 < |q 1|}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous)).union
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous))
      obtain ⟨h10, h11, h1f, h20, h21, h2f⟩ := hsupp (xy2 p) fun ⟨h0, h1⟩ => by
        simp [xy2, mk2] at h0 h1; rcases hin with h0' | h1' <;> linarith
      have h1z : matConnEval2D μ A₁₀ A₁₁ Φ₁ p = 0 := by
        unfold matConnEval2D; rw [h10, h11, h1f]; simp
      have h2z : matConnEval2D μ A₂₀ A₂₁ Φ₂ p = 0 := by
        unfold matConnEval2D; rw [h20, h21, h2f]; simp
      ext i j
      rw [h1z, h2z]; simp only [neg_zero, zero_mul, mul_zero, add_zero, Matrix.zero_apply]
      change vfX μ (fun q => U q i j) p = 0
      have hev : (fun q => U q i j) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
        filter_upwards [hV_open.mem_nhds hin] with q hq
        rw [hU_zero_out q fun ⟨h0, h1⟩ => by rcases hq with h0' | h1' <;> linarith]; rfl
      have h0c : (fun _ : R3 => (0 : ℝ)) = Function.const R3 (0 : ℝ) := rfl
      rw [← fderiv_geodesicVecField_eq_vfX, hev.fderiv_eq, h0c, fderiv_const]
      simp
  exact ⟨U, hU_c3, hadm, hPDE⟩

end NonAbelianMainPassage

/-! ## Section 3: Zero-Transport, Zero-Poincaré 2D & 3D Non-Abelian Scattering Equivalence -/

section NonAbelianEndToEnd

/-- **End-to-End 2D Smooth Non-Abelian X-Ray Scattering Equivalence (Zero `U`, Zero `C_P`):**
Given two compactly supported `C³` matrix connections & Higgs fields `(A₁₀, A₁₁, Φ₁)` and
`(A₂₀, A₂₁, Φ₂)` on `(-L/2, L/2)²` satisfying the explicit smallness condition
`2 * L ^ 2 * naSmoothMeffSq 1 M_A M_Φ < 1` and having **equal Euclidean non-abelian
parallel-transport scattering data** along every straight line through `[-L, L]²`, there exists
an entrywise `C³` boundary-fixing matrix gauge `g` (`g|_{∂Q_L} = 1`) intertwining `(A₁₀, A₁₁, Φ₁)`
and `(A₂₀, A₂₁, Φ₂)` everywhere on `[-L/2, L/2]²`! -/
theorem naScattering_2D_gaugeEquiv_zeroHyp {m : ℕ} {L M_A M_Φ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : (2 * L ^ 2) * naSmoothMeffSq 1 M_A M_Φ < 1)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField (0 : R2 → ℝ) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (0 : R2 → ℝ)))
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
    (hscat : HasEqualNAScatteringData L (3 * L + 1) hM hK A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂) :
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
  obtain ⟨M₀, K₀, hM₀, hK₀, hW_c3, hKcurv, hconv₀, hesc₀⟩ :=
    flat_metric_satisfies_flow_hypotheses hL
  -- Flow uniqueness gives `geodesicFlow2D hM₀ hK₀ = geodesicFlow2D hM hK`!
  have hflow_eq : ∀ t p, geodesicFlow2D hM₀ hK₀ t p = geodesicFlow2D hM hK t p := fun t p =>
    odeGlobalFlow_unique hM hK (γ := fun s => geodesicFlow2D hM₀ hK₀ s p)
      (odeGlobalFlow_zero hM₀ hK₀ p) (odeGlobalFlow_hasDerivAt hM₀ hK₀ p) t
  have hscat₀ : HasEqualNAScatteringData L (3 * L + 1) hM₀ hK₀ A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ := by
    intro p hp0 hp1 Y hYc hYd hYm
    exact hscat p hp0 hp1 Y hYc (fun t i j => by rw [← hflow_eq t p]; exact hYd t i j) hYm
  have hμ_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      Real.exp (-(0 : R2 → ℝ) (mk2 x y)) ≤ 1 := fun _ _ _ _ => by simp
  obtain ⟨U, hU, hadm, hPDE⟩ := naFlow_transport_solution_of_equal_scattering_2D hL zero_le_one
    hMA hMΦ contDiff_const hμ_bd hM₀ hK₀ hW_c3 hconv₀ hesc₀
    hA₁₀ hA₁₁ hΦ₁ hA₂₀ hA₂₁ hΦ₂ hsupp hA₁_bd hA₂_bd hΦ₁_bd hΦ₂_bd hscat₀
  have hres := naSmooth_curved_2D_gaugeEquiv hL zero_le_one hMA hMΦ hsmall contDiff_const
    (fun x y hx hy => hKcurv x hx y hy) hμ_bd
    (fun v hv hv_adm => flat_geodesic_poincare_2D hL hv hv_adm)
    (fun i j => (hA₁₀ i j).continuous) (fun i j => (hA₁₁ i j).continuous)
    (fun i j => (hΦ₁ i j).continuous) (fun i j => (hA₂₀ i j).continuous)
    (fun i j => (hA₂₁ i j).continuous) (fun i j => (hΦ₂ i j).continuous)
    hA₁_bd hA₂_bd hΦ₁_bd hΦ₂_bd hU hadm hPDE
  exact ⟨fun q => 1 + U (mk3 (q 0) (q 1) 0), hres⟩

/-- **GRAND END-TO-END 3D CUBE SMOOTH NON-ABELIAN X-RAY GAUGE EQUIVALENCE
(ZERO Real-Analyticity, ZERO Unitarity, ZERO Assumed Transport Solution `U`, ZERO Assumed `C_P`):**
Given two compactly supported `C³` matrix connections & Higgs fields `(A₁₀, A₁₁, A₁₂, Φ₁)` and
`(A₂₀, A₂₁, A₂₂, Φ₂)` on the open 3D cube `(-L/2, L/2)³` satisfying
`2 * L ^ 2 * naSmoothMeffSq 1 M_A M_Φ < 1` and having **equal Euclidean non-abelian
parallel-transport scattering data** along every horizontal (`z`-slice) and vertical (`x`-slice)
straight line, there exists a **SINGLE global 3D matrix gauge `g : R3 → MatR m`** equal to `1`
on all 6 faces of `∂([-L/2, L/2]³)` and satisfying ALL FOUR 3D gauge-intertwining equations
`∂_x g + A₁₀ g = g A₂₀`, `∂_y g + A₁₁ g = g A₂₁`, `∂_z g + A₁₂ g = g A₂₂`, `Φ₁ g = g Φ₂`
everywhere on `[-L/2, L/2]³`! -/
theorem naScattering_3D_cube_gaugeEquiv_zeroHyp {m : ℕ} {L M_A M_Φ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : (2 * L ^ 2) * naSmoothMeffSq 1 M_A M_Φ < 1)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField (0 : R2 → ℝ) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (0 : R2 → ℝ)))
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
      HasEqualNAScatteringData L (3 * L + 1) hM hK
        (fun q => A₁₀ (mk3 (q 0) (q 1) z)) (fun q => A₁₁ (mk3 (q 0) (q 1) z))
        (fun q => Φ₁ (mk3 (q 0) (q 1) z)) (fun q => A₂₀ (mk3 (q 0) (q 1) z))
        (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)))
    (hscat_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      HasEqualNAScatteringData L (3 * L + 1) hM hK
        (fun q => A₁₁ (mk3 x (q 0) (q 1))) (fun q => A₁₂ (mk3 x (q 0) (q 1)))
        (fun q => Φ₁ (mk3 x (q 0) (q 1))) (fun q => A₂₁ (mk3 x (q 0) (q 1)))
        (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1)))) :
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
  obtain ⟨M₀, K₀, hM₀, hK₀, hW_c3, hKcurv, hconv₀, hesc₀⟩ :=
    flat_metric_satisfies_flow_hypotheses hL
  have hflow_eq : ∀ t p, geodesicFlow2D hM₀ hK₀ t p = geodesicFlow2D hM hK t p := fun t p =>
    odeGlobalFlow_unique hM hK (γ := fun s => geodesicFlow2D hM₀ hK₀ s p)
      (odeGlobalFlow_zero hM₀ hK₀ p) (odeGlobalFlow_hasDerivAt hM₀ hK₀ p) t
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
    exact (((contDiff_const.add
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const))).of_le le_top
  have hμ_bd : ∀ x y : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) → y ∈ Set.Icc (-L / 2) (L / 2) →
      Real.exp (-(0 : R2 → ℝ) (mk2 x y)) ≤ 1 := fun _ _ _ _ => by simp
  have hUz_ex : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ∃ U : R3 → MatR m,
        (∀ i j : Fin m, ContDiff ℝ 3 (fun p => U p i j)) ∧ IsMatPestovAdmissible L U ∧
        ∀ p : R3, matVfX (0 : R2 → ℝ) U p =
          -(matConnEval2D (0 : R2 → ℝ) (fun q => A₁₀ (mk3 (q 0) (q 1) z))
              (fun q => A₁₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₁ (mk3 (q 0) (q 1) z)) p) *
              (1 + U p) +
            (1 + U p) * (matConnEval2D (0 : R2 → ℝ) (fun q => A₂₀ (mk3 (q 0) (q 1) z))
              (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)) p) := by
    intro z hz
    refine naFlow_transport_solution_of_equal_scattering_2D hL zero_le_one hMA hMΦ
      contDiff_const hμ_bd hM₀ hK₀ hW_c3 hconv₀ hesc₀
      (fun i j => (hA₁₀ i j).comp (hlinZ z)) (fun i j => (hA₁₁ i j).comp (hlinZ z))
      (fun i j => (hΦ₁ i j).comp (hlinZ z)) (fun i j => (hA₂₀ i j).comp (hlinZ z))
      (fun i j => (hA₂₁ i j).comp (hlinZ z)) (fun i j => (hΦ₂ i j).comp (hlinZ z))
      (fun q hq => by
        have h3 := hsupp (mk3 (q 0) (q 1) z) (fun ⟨h0, h1, _⟩ => hq ⟨h0, h1⟩)
        exact ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩)
      (fun x y hx hy => hA₁_xy x y z hx hy hz) (fun x y hx hy => hA₂_xy x y z hx hy hz)
      (fun x y hx hy => hΦ₁_bd x y z hx hy hz) (fun x y hx hy => hΦ₂_bd x y z hx hy hz)
      (fun p hp0 hp1 Y hYc hYd hYm => hscat_z z hz p hp0 hp1 Y hYc
        (fun t i j => by rw [← hflow_eq t p]; exact hYd t i j) hYm)
  have hVx_ex : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      ∃ V : R3 → MatR m,
        (∀ i j : Fin m, ContDiff ℝ 3 (fun p => V p i j)) ∧ IsMatPestovAdmissible L V ∧
        ∀ p : R3, matVfX (0 : R2 → ℝ) V p =
          -(matConnEval2D (0 : R2 → ℝ) (fun q => A₁₁ (mk3 x (q 0) (q 1)))
              (fun q => A₁₂ (mk3 x (q 0) (q 1))) (fun q => Φ₁ (mk3 x (q 0) (q 1))) p) *
              (1 + V p) +
            (1 + V p) * (matConnEval2D (0 : R2 → ℝ) (fun q => A₂₁ (mk3 x (q 0) (q 1)))
              (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1))) p) := by
    intro x hx
    refine naFlow_transport_solution_of_equal_scattering_2D hL zero_le_one hMA hMΦ
      contDiff_const hμ_bd hM₀ hK₀ hW_c3 hconv₀ hesc₀
      (fun i j => (hA₁₁ i j).comp (hlinX x)) (fun i j => (hA₁₂ i j).comp (hlinX x))
      (fun i j => (hΦ₁ i j).comp (hlinX x)) (fun i j => (hA₂₁ i j).comp (hlinX x))
      (fun i j => (hA₂₂ i j).comp (hlinX x)) (fun i j => (hΦ₂ i j).comp (hlinX x))
      (fun q hq => by
        have h3 := hsupp (mk3 x (q 0) (q 1)) (fun ⟨_, h1, h2⟩ => hq ⟨h1, h2⟩)
        exact ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩)
      (fun y z hy hz => hA₁_yz x y z hx hy hz) (fun y z hy hz => hA₂_yz x y z hx hy hz)
      (fun y z hy hz => hΦ₁_bd x y z hx hy hz) (fun y z hy hz => hΦ₂_bd x y z hx hy hz)
      (fun p hp0 hp1 Y hYc hYd hYm => hscat_x x hx p hp0 hp1 Y hYc
        (fun t i j => by rw [← hflow_eq t p]; exact hYd t i j) hYm)
  classical
  let Uz : ℝ → R3 → MatR m := fun z =>
    if hz : z ∈ Set.Icc (-L / 2) (L / 2) then (hUz_ex z hz).choose else fun _ => 0
  let Vx : ℝ → R3 → MatR m := fun x =>
    if hx : x ∈ Set.Icc (-L / 2) (L / 2) then (hVx_ex x hx).choose else fun _ => 0
  have h3d := naSmooth_3D_cube_gaugeEquiv hL zero_le_one hMA hMΦ hsmall
    (fun i j => (hA₁₀ i j).continuous) (fun i j => (hA₁₁ i j).continuous)
    (fun i j => (hA₁₂ i j).continuous) (fun i j => (hΦ₁ i j).continuous)
    (fun i j => (hA₂₀ i j).continuous) (fun i j => (hA₂₁ i j).continuous)
    (fun i j => (hA₂₂ i j).continuous) (fun i j => (hΦ₂ i j).continuous)
    hA₁_xy hA₂_xy hA₁_yz hA₂_yz hΦ₁_bd hΦ₂_bd
    (μz := fun _ => (0 : R2 → ℝ)) (νx := fun _ => (0 : R2 → ℝ))
    (fun _ _ => contDiff_const) (fun _ _ => contDiff_const)
    (fun _ _ x y hx hy => hKcurv x hx y hy) (fun _ _ y z hy hz => hKcurv y hy z hz)
    (fun _ _ x y hx hy => hμ_bd x y hx hy) (fun _ _ y z hy hz => hμ_bd y z hy hz)
    (fun _ _ v hv hadm => flat_geodesic_poincare_2D hL hv hadm)
    (fun _ _ v hv hadm => flat_geodesic_poincare_2D hL hv hadm)
    (Uz := Uz) (Vx := Vx)
    (fun z hz => by dsimp only [Uz]; rw [dite_eq_left hz]; exact (hUz_ex z hz).choose_spec.1)
    (fun x hx => by dsimp only [Vx]; rw [dite_eq_left hx]; exact (hVx_ex x hx).choose_spec.1)
    (fun z hz => by dsimp only [Uz]; rw [dite_eq_left hz]; exact (hUz_ex z hz).choose_spec.2.1)
    (fun x hx => by dsimp only [Vx]; rw [dite_eq_left hx]; exact (hVx_ex x hx).choose_spec.2.1)
    (fun z hz => by dsimp only [Uz]; rw [dite_eq_left hz]; exact (hUz_ex z hz).choose_spec.2.2)
    (fun x hx => by dsimp only [Vx]; rw [dite_eq_left hx]; exact (hVx_ex x hx).choose_spec.2.2)
  exact ⟨fun p => 1 + Uz (p 2) (mk3 (p 0) (p 1) 0), h3d.2⟩

end NonAbelianEndToEnd

end MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D
