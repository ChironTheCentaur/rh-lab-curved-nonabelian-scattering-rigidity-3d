# Zero-Hypothesis Curved 2D & 3D Nonlinear Non-Abelian Scattering Rigidity (`K < 0`, `O(m)` Preservation & `so(3)` Witness) (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization closing the curved 2D & 3D nonlinear non-Abelian scattering rigidity problem directly from parallel-transport scattering data — with **zero assumed transport solution `U`**, **zero assumed Poincaré constant `C_P`**, **zero real-analyticity**, and **zero unitarity restriction**:

1. **`naScattering_curved_2d_zero_hyp`** — Curved 2D `GL(m, ℝ)` boundary-fixing gauge equivalence on `(Q_L, e^{2 μ_ε} I₂)` (`0 < ε ≤ 1/4`, `K < 0`) directly from equal curved geodesic parallel-transport scattering data under `T(ε, L)² · naSmoothMeffSq 1 M_A M_Φ < 1`.
2. **`naScattering_curved_3d_cube_zero_hyp`** — Global 3D cube `GL(m, ℝ)` boundary-fixing gauge equivalence across horizontal and vertical curved `K < 0` slices.
3. **`naScattering_orthogonal_preservation_3d`** — Automatic `O(m)` orthogonal-group preservation (`gᵀ g = 1 ∧ g gᵀ = 1`) for skew-symmetric `so(m)` connections on `[-L/2, L/2]³`.
4. **`concrete_curved_nonabelian_so3_witness_3d`** — Concrete compactly supported `C³` non-commuting `so(3)` witness (`[A₀(0), A₁(0)] ≠ 0`, `gaussCurv2D (hypConfFactor (1/4)) < 0`) satisfying all hypotheses unconditionally.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
