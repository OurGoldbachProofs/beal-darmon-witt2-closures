# Community Tasks Manifest — Wave 14B (`BealWave14B`)

Six standalone, pure-Mathlib Lean `v4.36.0` (`mathlib` rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) community task interfaces (`import Mathlib` only, zero `open`, zero custom imports), each ready for `480`-point publishing on `www.goldbach.tech` and plug-in directly into `lean/BealWave14B/CommunityInterfaces.lean` & `MainAssembly.lean`.

| Task File | Points (`points_base`) | Target Interface in `CommunityInterfaces.lean` | Core Mathematical Input | Downstream Lean Assembly Consumer |
| --- | ---: | --- | --- | --- |
| `Task01_KhareThorneCofiniteModularityLadder.lean` | `480` | `KhareThorneCofiniteModularityLadder` | Rigid comparison + cyclic base change + Faltings + two Khare–Thorne Thm 1.1 lifts for `A^0_{2r,q,t} → M_{2r}(t) → L_t` | `theorem_C_cofinite_modularity`, `theorem_C_rqp_asymptotic_closure`, `wave14b_master_theorem_bundle` |
| `Task02_DarmonBigImageAndFreyMazurElimination.lean` | `480` | `DarmonBigImageAndFreyMazurElimination` | Baker–Rabinoff monodromy + Breuil–Diamond Thm 3.2.2 + Shimura realization + `#16` Thms I–II | `asymptotic_beal_closure_of_realization`, `theorem_A_3qp_asymptotic_closure`, `theorem_B_25p_complete_asymptotic_closure`, `theorem_C_rqp_asymptotic_closure` |
| `Task03_FourCuspQSqrt5LegendreElimination.lean` | `480` | `FourCuspQSqrt5LegendreElimination` | 4-cusp Legendre Frey curve `E'/ℚ(√5)` (`v_l(j(E')) < 0` at `l \| 5`), Freitas–Le Hung–Siksek modularity, `S`-unit finiteness for `(2,5,p)` | `beal_25p_reducible_branch_finite_ratios`, `theorem_B_25p_complete_asymptotic_closure`, `asymptotic_beal_closure_4qp_of_2qp` |
| `Task04_Aurifeuillean2AdicSteinbergReciprocity.lean` | `480` | `Aurifeuillean2AdicSteinbergReciprocity` | Lemma 1 2-adic wild Hilbert reciprocity over `ℚ_2(2^(1/p))`, Aurifeuillean norms/`L_5`, `#16` Thm VII halving descent for `a^5+b^5=c^p` | `beal_55p_thue_morse_closure` |
| `Task05_ThueMorseArtinPrimeDensity.lean` | `480` | `ThueMorseArtinPrimeDensity` | Martin–Mauduit–Rivat prime binary-digit-sum equidistribution mod 60 + Dedekind ERH (`384`) over `K_r = ℚ(ζ_r, 5^{1/r})` + Brun–Titchmarsh | `beal_55p_prescreen_density_ge_one_twelfth`, `wave14b_master_theorem_bundle` |
| `Task06_GrossZagierKolyvaginJnsRankBridge.lean` | `480` | `GrossZagierKolyvaginJnsRankBridge` | Chen isogeny `J_ns^+(p) ~ J_0^{new}(p^2)^+`, Mellin `L'(f,1)/2`, outward-rounded Bernstein reduction + Gross–Zagier / Kolyvagin–Logachev rank-1 theorem | `proposition_4_jns_plus_ranks`, `wave14b_master_theorem_bundle` |

## Compilation & Verification Discipline
- **Inside `lean/`**: ZERO `sorry`, `admit`, `native_decide`, `axiom`, or `Float`. Every theorem compiles with 0 errors and 0 warnings, and `#print axioms` is strictly `⊆ [propext, Classical.choice, Quot.sound]`.
- **Inside `community_tasks/`**: Each standalone file imports `Mathlib` only (zero `open`, zero custom imports), elaborates cleanly under `lean` v4.36.0 on `moark` with only the single intentional target `sorry`, and uses exact verbatim interface signatures matching `lean/BealWave14B/CommunityInterfaces.lean`.
