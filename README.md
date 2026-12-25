# Zero-Hypothesis Curved & Positive-Curvature 2D/3D Non-Abelian Scattering Rigidity (`K_g > 0`, `O(m)` Preservation & `so(3)` Witness) (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization breaking the `K_g ≤ 0` barrier in nonlinear non-Abelian scattering rigidity with **zero assumed transport solution `U`**, **zero assumed Poincaré constant `C_P`**, **zero real-analyticity**, and **zero unitarity restriction**:

1. **`naScattering_posCurv_2d_zero_hyp`** & **`naScattering_posCurv_3d_cube_zero_hyp`** — 2D and 3D cube `GL(m, ℝ)` boundary-fixing gauge equivalence directly from equal curved geodesic parallel-transport scattering data under `K_g ≤ κ` with `T² · (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1` (allowing strictly positive curvature `K_g > 0`).
2. **`naScattering_curved_3d_cube_zero_hyp`** — Explicit zero-hypothesis curved `K < 0` 3D cube scattering rigidity on `hypConfFactor ε` (`0 < ε ≤ 1/4`).
3. **`naScattering_orthogonal_preservation_3d`** — Automatic `O(m)` orthogonal-group preservation (`gᵀ g = 1 ∧ g gᵀ = 1`) for skew-symmetric `so(m)` connections.
4. **`concrete_posCurv_nonabelian_so3_witness_3d`** — Zero-hypothesis witness exhibiting the strictly positively curved bump metric `posBumpConfFactor` (`K_g(0, 0) > 1/100 > 0`, global `K_g ≤ 2/125`, `T = 3`, convexity & flow regularity) with non-commuting `so(3)` connections satisfying `3²(M_eff² + 2/125) < 1`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
