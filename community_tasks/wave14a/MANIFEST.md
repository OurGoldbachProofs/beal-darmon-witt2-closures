# Wave 14A Community Task Manifest (`points_base = 480`)

Each standalone file in this directory imports **`Mathlib` only**, contains **zero `open` statements**, and matches its corresponding `BealWave14A.CommunityInterfaces` predicate **definitionally verbatim** (`rfl`). Completed proofs plug straight into `BealWave14A.MainAssembly` with zero interface rework.

| Task ID | Standalone File | `points_base` | `CommunityInterfaces.lean` Target | Plugs Into `MainAssembly` Theorem | Mathematical Role (Wave 14A) |
|---|---|---:|---|---|---|
| `L-beal-ev-core-height-without-elim` | [`L_beal_ev_core_height_without_elim.lean`](L_beal_ev_core_height_without_elim.lean) | `480` | `EVCoreHeightWithoutEliminationProp` | `main_beal_tower_collapse` | `EV` §§4–5 Hermite transport & adelic tensor comparison without `aux:elimination` on certified `M = 42, 12, 1` rows |
| `L-beal-selberg-prime-fourth-moment` | [`L_beal_selberg_prime_fourth_moment.lean`](L_beal_selberg_prime_fourth_moment.lean) | `480` | `SelbergPrimeFourthMomentProp` | `main_pasten_zero_tower_two_base` | Explicit Selberg upper-bound sieve 4th-moment bound `∑_{t mod d} ‖μ̂_d(t)‖^4 ≤ 10^28` on dyadic primes `(d/2, d]` |
| `L-beal-pasten-simplex-determinant` | [`L_beal_pasten_simplex_determinant.lean`](L_beal_pasten_simplex_determinant.lean) | `480` | `PastenSimplexDeterminantProp` | `main_pasten_zero_tower_two_base` | Pasten Dec 2026 (`arXiv:2612.02284v1`) simplex-determinant height inequality + pigeonhole bucket + Fejér-cap prime selection |
| `L-beal-pasten-two-base-sunit-height` | [`L_beal_pasten_two_base_sunit_height.lean`](L_beal_pasten_two_base_sunit_height.lean) | `480` | `PastenTwoBaseSUnitHeightProp` | `main_pasten_zero_tower_two_base` | Győry (2019) Thm. A + Dedekind ERH (`384`) explicit `S`-unit height transfer eliminating unknown 3rd base `C` |
| `L-beal-erh-effective-shimura-product` | [`L_beal_erh_effective_shimura_product.lean`](L_beal_erh_effective_shimura_product.lean) | `480` | `ERHEffectiveShimuraProductProp` | `main_erh_repaired_jnt_and_exponent_lock` | ERH-effectivized Pasten JNT 2024 Shimura curve divisor-product bound with Katz/Mazur/Darmon–Merel/regular-model repairs |
| `L-beal-cm-jacobian-kummer-quotient` | [`L_beal_cm_jacobian_kummer_quotient.lean`](L_beal_cm_jacobian_kummer_quotient.lean) | `480` | `CMJacobianLocalToGlobalKummerProp` | `main_cm_jacobian_4d_kummer_quotient` | Local-to-global 4D unramified Kummer class-field quotient `Cl(K(J[M])) ↠ (ℤ/N_*ℤ)^4` on `J = Jac(X² - X + Y⁵ = 0)` |

## Notes on Unconditionally Verified Core Proofs (Zero Interfaces Needed)

The following core theorems are **already 100% proved in `lean/BealWave14A/` with zero external interfaces**:
- `CarryInterpolationCore.lean` + `CarryInterpolation.lean` + `main_carry_interpolation_basepoint_free`: full Cauchy-beta identity, triangular polynomial basis, matrix invertibility over any characteristic-`p` field `F`, exact kernel dimension `D - 2s' + 2`, evaluation surjectivity, basepoint-freeness off `{0, -1, ∞}`, and 3-direction contact inequality.
- `TowerCollapse.lean`: exact symbolic tower-folding `tow_4(331) / tow_4(320) / tow_3(556) / tow_2(557)`, 6-variable weighted encoding `1/2 < ω_i ≤ 1`, target net-savings margins, simulation-window lower bound `H ≥ 900 X e^{399X}`, and single-target `ACTH` Type-A counterexample.
- `PastenNonIterative.lean`: `σ > 1/2`, zero-tower contradiction slack & master deduction, Bugeaud–Laurent self-inversion, ERH `8/3` exponent lock, and `A5` characteristic-`λ` rank-drop threshold (`m ≥ 36`).
- `CMKummerQuotient.lean`: exact `p ≥ 7` local depth floor identity, exact `5 log M` amplification identity, general central `-I` cohomology vanishing `H¹(G, A) = 0`, exact Frobenius 5th-power discriminant `gcd(Δ₁₁, Δ₃₁) = 2^{12} 3^4 5^{21} 11^4`, and `p = 11` fifth-power / Weil-pairing non-square closure.
