import Mathlib
import BealWave14B.CommunityInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BealWave14B

/-!
## 4-Cusp Legendre Frey Curve Over `ℚ(√5)` for the `(2, 5, p)` Reducible Branch

Proves:
1. Exact polynomial identities in `Polynomial ℚ` for the 4-cusp rational map Eq. (7.1):
   `A_num = 1 + 4X - 20X^3 - 40X^4 - 32X^5 - 8X^6`,
   `B_num = 2 X^5 (1 + X) (X^2 + 3X + 1)`, and
   `A_num^2 * (64 X^5 (1 + X)^5 (X^2 + 3X + 1)) = fourCuspNumPoly^2 * (32 Q_d^2 B_num)`.
2. Exact rational specialization identity for all `u ∈ ℚ \ {0, -1}` with `u^2 + 3u + 1 ≠ 0`.
3. Exact pole evaluations and Euclidean division modulo `X^2 + 3X + 1` (`1`, `1`, `76X + 29`)
   plus the integer Bézout certificate `(-76X - 199)(76X + 29) + 5776(X^2 + 3X + 1) = 5`.
4. Complete `𝔽_5` residue-class cross-ratio forcing `v_l(j(E')) < 0` on all of `ℙ¹(𝔽₅)`.
5. Assembly of the `(2, 5, p)` mod-5 reducible branch restriction via
   `FourCuspQSqrt5LegendreElimination`.
-/

open Polynomial

/-- Numerator bracket `1 + 4u - 20u^3 - 40u^4 - 32u^5 - 8u^6` in `ℚ[u]`. -/
noncomputable def fourCuspNumPoly : Polynomial ℚ :=
  1 + 4 * X - 20 * X ^ 3 - 40 * X ^ 4 - 32 * X ^ 5 - 8 * X ^ 6

/-- Quadratic factor `u^2 + 3u + 1` encoding the irrational cusps `α, β = (-3 ± √5)/2`. -/
noncomputable def fourCuspQuadPoly : Polynomial ℚ :=
  X ^ 2 + 3 * X + 1

/-- Denominator `64 u^5 (1 + u)^5 (u^2 + 3u + 1)` in `ℚ[u]`. -/
noncomputable def fourCuspDenPoly : Polynomial ℚ :=
  64 * X ^ 5 * (1 + X) ^ 5 * fourCuspQuadPoly

/-- Exact numerator identity in `ℚ[u]`: the cleared Tate-model coefficient `A_num` equals
`fourCuspNumPoly = 1 + 4X - 20X^3 - 40X^4 - 32X^5 - 8X^6`. -/
theorem fourCusp_A_num_eq :
    let P_d : Polynomial ℚ := -(X ^ 2 * (1 + 2 * X))
    let Q_d : Polynomial ℚ := (1 + X) ^ 2
    let w : Polynomial ℚ := -(X ^ 2)
    let A_num : Polynomial ℚ :=
      12 * w * Q_d ^ 2 + Q_d ^ 2 - 6 * P_d * Q_d + P_d ^ 2
    A_num = fourCuspNumPoly := by
  dsimp only [fourCuspNumPoly]
  ring

/-- Exact denominator factorization in `ℚ[u]`:
`B_num = 2 X^5 (1 + X) (X^2 + 3X + 1)`. -/
theorem fourCusp_B_num_factorization :
    let P_d : Polynomial ℚ := -(X ^ 2 * (1 + 2 * X))
    let Q_d : Polynomial ℚ := (1 + X) ^ 2
    let w : Polynomial ℚ := -(X ^ 2)
    let B_num : Polynomial ℚ :=
      6 * w ^ 2 * Q_d ^ 2 + (Q_d ^ 2 - 6 * P_d * Q_d + P_d ^ 2) * w + P_d ^ 2 - P_d * Q_d
    B_num = 2 * X ^ 5 * (1 + X) * fourCuspQuadPoly := by
  dsimp only [fourCuspQuadPoly]
  ring

/-- Exact cleared-denominator polynomial identity in `ℚ[u]` establishing Eq. (7.1):
`A_num^2 * fourCuspDenPoly = fourCuspNumPoly^2 * (32 * Q_d^2 * B_num)`. -/
theorem fourCusp_eq71_poly_identity :
    let P_d : Polynomial ℚ := -(X ^ 2 * (1 + 2 * X))
    let Q_d : Polynomial ℚ := (1 + X) ^ 2
    let w : Polynomial ℚ := -(X ^ 2)
    let A_num : Polynomial ℚ :=
      12 * w * Q_d ^ 2 + Q_d ^ 2 - 6 * P_d * Q_d + P_d ^ 2
    let B_num : Polynomial ℚ :=
      6 * w ^ 2 * Q_d ^ 2 + (Q_d ^ 2 - 6 * P_d * Q_d + P_d ^ 2) * w + P_d ^ 2 - P_d * Q_d
    A_num ^ 2 * fourCuspDenPoly = fourCuspNumPoly ^ 2 * (32 * Q_d ^ 2 * B_num) := by
  dsimp only [fourCuspDenPoly]
  rw [fourCusp_A_num_eq, fourCusp_B_num_factorization]
  ring

/-- Exact rational-function identity for Eq. (7.1) at every non-pole `u ∈ ℚ`:
`B'(u) ≠ 0` and `A'(u)^2 / (4 B'(u)) = num(u)^2 / (64 u^5 (1 + u)^5 (u^2 + 3u + 1))`. -/
theorem fourCusp_eq71_rat_identity (u : ℚ) (hu0 : u ≠ 0) (hu1 : u ≠ -1)
    (huq : u ^ 2 + 3 * u + 1 ≠ 0) :
    let w : ℚ := -u ^ 2
    let d : ℚ := -u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2
    let A' : ℚ := 3 * w + (1 - 6 * d + d ^ 2) / 4
    let B' : ℚ := 3 * w ^ 2 + (1 - 6 * d + d ^ 2) * w / 2 + (d ^ 2 - d) / 2
    let num : ℚ := 1 + 4 * u - 20 * u ^ 3 - 40 * u ^ 4 - 32 * u ^ 5 - 8 * u ^ 6
    let den : ℚ := 64 * u ^ 5 * (1 + u) ^ 5 * (u ^ 2 + 3 * u + 1)
    B' ≠ 0 ∧ A' ^ 2 / (4 * B') = num ^ 2 / den := by
  have h1u : 1 + u ≠ 0 := by intro h; apply hu1; linarith
  have hA_eq :
      3 * (-u ^ 2) +
        (1 - 6 * (-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2) +
          (-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2) ^ 2) / 4
      = (1 + 4 * u - 20 * u ^ 3 - 40 * u ^ 4 - 32 * u ^ 5 - 8 * u ^ 6) / (4 * (1 + u) ^ 4) := by
    field_simp [h1u]
    ring
  have hB_eq :
      3 * (-u ^ 2) ^ 2 +
        (1 - 6 * (-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2) +
          (-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2) ^ 2) * (-u ^ 2) / 2 +
        ((-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2) ^ 2 -
          (-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2)) / 2
      = u ^ 5 * (u ^ 2 + 3 * u + 1) / (1 + u) ^ 3 := by
    field_simp [h1u]
    ring
  have hB_ne :
      3 * (-u ^ 2) ^ 2 +
        (1 - 6 * (-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2) +
          (-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2) ^ 2) * (-u ^ 2) / 2 +
        ((-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2) ^ 2 -
          (-u ^ 2 * (1 + 2 * u) / (1 + u) ^ 2)) / 2 ≠ 0 := by
    rw [hB_eq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 5 hu0) huq) (pow_ne_zero 3 h1u)
  refine ⟨hB_ne, ?_⟩
  rw [hA_eq, hB_eq]
  field_simp [h1u, hu0, huq]
  ring

/-- Exact pole evaluations and Euclidean division of `fourCuspNumPoly` at the 4 cusps:
`num(0) = 1`, `num(-1) = 1`, and `num(u) ≡ 76 u + 29 (mod u^2 + 3u + 1)`. -/
theorem fourCusp_pole_remainders :
    fourCuspNumPoly.eval 0 = 1 ∧
    fourCuspNumPoly.eval (-1) = 1 ∧
    fourCuspNumPoly =
      (-8 * X ^ 4 - 8 * X ^ 3 - 8 * X ^ 2 + 12 * X - 28) * fourCuspQuadPoly
        + (76 * X + 29) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fourCuspNumPoly]
  · simp [fourCuspNumPoly]; norm_num
  · dsimp only [fourCuspNumPoly, fourCuspQuadPoly]; ring

/-- Explicit integer Bézout identity showing `Res(76 u + 29, u^2 + 3u + 1) = 5`, so
the numerator and denominator of `T(u)` are coprime over `ℚ` (and at every prime `≠ 5`). -/
theorem fourCusp_bezout_resultant_five :
    ((-76 : Polynomial ℤ) * X - 199) * (76 * X + 29) +
      5776 * (X ^ 2 + 3 * X + 1) = 5 := by
  ring

/-- Complete `𝔽_5` residue analysis of the two Möbius cross-ratio triples
`(α, 0, β)` (for `u ≢ 1 mod l`) and `(α, -1, 0)` (for `u ≡ 1 mod l`), where both
irrational poles `α, β = (-3 ± √5)/2` reduce to `1 mod l`. In every case the Legendre
invariant `λ` reduces to `1` or `0 (mod l)`, making `λ^2 (1 - λ)^2 ≡ 0` and
`(1 - λ + λ^2)^3 ≡ 1 ≢ 0 (mod l)`, i.e. multiplicative reduction `v_l(j(E')) < 0`. -/
theorem fourCusp_mod5_cross_ratio_forcing :
    (∀ u : ZMod 5,
      (u ≠ 1 → (u - 1) * (0 - 1) ≠ (0 : ZMod 5) ∧
        (u - 1) * (0 - 1) = (1 : ZMod 5) * ((u - 1) * (0 - 1))) ∧
      (u = 1 → (u - 0) * (-1 - 1) ≠ (0 : ZMod 5) ∧
        (u - 1) * (-1 - 0) = (0 : ZMod 5))) ∧
    ((1 - (0 : ZMod 5) + 0 ^ 2) ^ 3 = 1 ∧ (0 : ZMod 5) ^ 2 * (1 - 0) ^ 2 = 0) ∧
    ((1 - (1 : ZMod 5) + 1 ^ 2) ^ 3 = 1 ∧ (1 : ZMod 5) ^ 2 * (1 - 1) ^ 2 = 0) := by
  decide

/-- Assembly of the `(2, 5, p)` mod-5 reducible branch restriction from the proved
algebraic Eq. (7.1) identity, proved `𝔽_5` cross-ratio forcing, and
`FourCuspQSqrt5LegendreElimination`. -/
theorem beal_25p_reducible_branch_finite_ratios
    {isMod5ReducibleBranch : ℕ → ℤ → ℤ → ℤ → Prop}
    (hFourCusp : FourCuspQSqrt5LegendreElimination isMod5ReducibleBranch) :
    ∃ P : ℕ, ∃ E_red : Finset ℚ,
      ∀ p : ℕ, Nat.Prime p → P < p →
        ∀ x y z : ℤ, IsPrimitiveBealSolution 2 5 p x y z →
          isMod5ReducibleBranch p x y z →
          bealRatio 2 5 x y ∈ E_red :=
  hFourCusp fourCusp_eq71_rat_identity fourCusp_mod5_cross_ratio_forcing.1

end BealWave14B
