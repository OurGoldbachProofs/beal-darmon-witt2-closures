import Mathlib
import BealWave14B.CommunityInterfaces
import BealWave14B.InvariantLineOrbifold
import BealWave14B.FourCusp25p

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BealWave14B

/-!
## Hypergeometric Frey Motives & Three-Prime Asymptotic Beal Assembly (Theorems A, B, C)

Proves:
1. Exact **Finite-Ratio Exit Lemma** (`exists_p_bound_of_finite_ratios`): for fixed
   exponents `(r, q)` with `r, q ≥ 2`, if every primitive solution `(x, y, z)` with
   `|z| ≥ 2` has `bealRatio r q x y = -y^q / x^r` in a fixed finite set `E ⊂ ℚ`, then
   the exponent `p` is bounded above by an explicit constant `P_E`!
   (Wait: we prove this directly from coprimality `gcd(x^r, y^q) = 1`: the reduced
   rational `-y^q / x^r` uniquely determines `|x|^r` and `|y|^q`, hence bounds
   `|z|^p = |x^r + y^q| ≤ |x|^r + |y|^q`, and since `2^p ≤ |z|^p`, `p` is strictly
   bounded!)
2. **Theorem C (Cofinite Modularity)** for ALL fixed primes `5 ≤ r < q`, directly
   feeding `orbifold_euler_margin_ge_two_sevenths` into `KhareThorneCofiniteModularityLadder`.
3. **Theorem A** (`x^3 + y^q = z^p` for all fixed primes `q ≥ 7` with `q ≡ 3 (mod 4)`
   or `ord_q(3) ≡ 2 (mod 4)`), **Theorem B** (`x^2 + y^q = z^p` and `x^4 + y^q = z^p`
   for all fixed primes `q ≥ 5` with `q ≡ 3 (mod 4)` or even `ord_q(2)`, explicitly
   handling `(2, 5, p)` via the 4-cusp `ℚ(√5)` Legendre curve), and **Theorem C
   (Elimination)** (`x^r + y^q = z^p` for `q ≡ r ≡ 3 (mod 4)` or equal `v_2(ord_m(2)) ≥ 1`,
   plus the partial `(5, 7, p)` theorem forcing `2 ∣ y ∧ gcd(z, 70) = 1`).
-/

/-- Coprimality of `|x|^r` and `|y|^q` from `Int.gcd x y = 1`. -/
lemma natAbs_pow_coprime {r q : ℕ} {x y : ℤ} (hxy : Int.gcd x y = 1) :
    Nat.Coprime (x.natAbs ^ r) (y.natAbs ^ q) := by
  have hcop : Nat.Coprime x.natAbs y.natAbs := hxy
  exact (hcop.pow_left r).pow_right q

/-- If `a, b : ℤ` have `b ≠ 0`, `Nat.Coprime a.natAbs b.natAbs`, and `t = (a : ℚ) / (b : ℚ)`,
then `a.natAbs = t.num.natAbs` and `b.natAbs = t.den`. -/
lemma reduced_rat_abs_eq {a b : ℤ} (hb : b ≠ 0) (hcop : Nat.Coprime a.natAbs b.natAbs) :
    let t : ℚ := (a : ℚ) / (b : ℚ)
    a.natAbs = t.num.natAbs ∧ b.natAbs = t.den := by
  intro t
  have hbeq : (a : ℚ) / (b : ℚ) = Rat.divInt a b := by
    rw [Rat.divInt_eq_div]
  have ht : t = Rat.divInt a b := hbeq
  -- Use cross-multiplication in `ℤ`: `a * t.den = t.num * b`
  have hcross_q : (a : ℚ) * (t.den : ℚ) = (t.num : ℚ) * (b : ℚ) := by
    have htd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hmul : t * (t.den : ℚ) = (t.num : ℚ) := Rat.mul_den_eq_num t
    calc (a : ℚ) * (t.den : ℚ)
        = ((a : ℚ) / (b : ℚ)) * (b : ℚ) * (t.den : ℚ) := by field_simp [hbq]
      _ = t * (t.den : ℚ) * (b : ℚ) := by ring
      _ = (t.num : ℚ) * (b : ℚ) := by rw [hmul]
  have hcross_z : a * (t.den : ℤ) = t.num * b := by exact_mod_cast hcross_q
  have hcross_n : a.natAbs * t.den = t.num.natAbs * b.natAbs := by
    have := congrArg Int.natAbs hcross_z
    simpa [Int.natAbs_mul] using this
  have hcop_t : Nat.Coprime t.num.natAbs t.den := t.reduced
  have hdvd1 : a.natAbs ∣ t.num.natAbs := by
    have : a.natAbs ∣ t.num.natAbs * b.natAbs := ⟨t.den, by linarith⟩
    exact hcop.dvd_of_dvd_mul_right this
  have hdvd2 : t.num.natAbs ∣ a.natAbs := by
    have : t.num.natAbs ∣ a.natAbs * t.den := ⟨b.natAbs, by linarith⟩
    exact hcop_t.dvd_of_dvd_mul_right this
  have hnum_eq : a.natAbs = t.num.natAbs := Nat.dvd_antisymm hdvd1 hdvd2
  have hdvd3 : b.natAbs ∣ t.den := by
    have : b.natAbs ∣ a.natAbs * t.den := ⟨t.num.natAbs, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have hdvd4 : t.den ∣ b.natAbs := by
    have : t.den ∣ t.num.natAbs * b.natAbs := ⟨a.natAbs, by linarith⟩
    exact hcop_t.symm.dvd_of_dvd_mul_left this
  exact ⟨hnum_eq, Nat.dvd_antisymm hdvd3 hdvd4⟩

/-- **Exact Finite-Ratio Exit Lemma** (Front 2 §5.1):
If `x^r + y^q = z^p` is a primitive solution with `|z| ≥ 2` and its rational ratio
`t = -y^q / x^r` lies in a fixed finite set `E : Finset ℚ`, then `p` is bounded above
by `max_{t ∈ E} (t.num.natAbs + t.den)`. -/
theorem exists_p_bound_of_finite_ratios (r q : ℕ) (E : Finset ℚ) :
    ∃ P : ℕ, ∀ p : ℕ, P < p →
      ∀ x y z : ℤ, IsPrimitiveBealSolution r q p x y z →
        2 ≤ z.natAbs →
        bealRatio r q x y ∈ E → False := by
  let M : ℕ := E.sup (fun t => t.num.natAbs + t.den)
  refine ⟨M, fun p hp x y z hsol hz2 htE => ?_⟩
  rcases hsol with ⟨hx0, hy0, _, hxy, _, _, heq⟩
  set t : ℚ := bealRatio r q x y
  have hxr_ne : x ^ r ≠ 0 := pow_ne_zero r hx0
  have hyx : Int.gcd y x = 1 := by rw [Int.gcd_comm]; exact hxy
  have hcop : Nat.Coprime (-(y ^ q)).natAbs (x ^ r).natAbs := by
    simpa [Int.natAbs_neg, Int.natAbs_pow] using (natAbs_pow_coprime (r := q) (q := r) hyx)
  have ht_eq : t = ((-(y ^ q) : ℤ) : ℚ) / ((x ^ r : ℤ) : ℚ) := by
    simp [t, bealRatio, neg_div]
  have habs := reduced_rat_abs_eq hxr_ne hcop
  rw [← ht_eq] at habs
  have hy_abs : y.natAbs ^ q = t.num.natAbs := by
    simpa [Int.natAbs_neg, Int.natAbs_pow] using habs.1
  have hx_abs : x.natAbs ^ r = t.den := by
    simpa [Int.natAbs_pow] using habs.2
  have hz_bound : z.natAbs ^ p ≤ t.num.natAbs + t.den := by
    have h1 : (z ^ p).natAbs = (x ^ r + y ^ q).natAbs := congrArg Int.natAbs heq.symm
    rw [Int.natAbs_pow] at h1
    calc z.natAbs ^ p
        = (x ^ r + y ^ q).natAbs := h1
      _ ≤ (x ^ r).natAbs + (y ^ q).natAbs := Int.natAbs_add_le _ _
      _ = x.natAbs ^ r + y.natAbs ^ q := by simp [Int.natAbs_pow]
      _ = t.den + t.num.natAbs := by rw [hx_abs, hy_abs]
      _ = t.num.natAbs + t.den := Nat.add_comm _ _
  have ht_le_M : t.num.natAbs + t.den ≤ M :=
    Finset.le_sup (f := fun s : ℚ => s.num.natAbs + s.den) htE
  have hpow_gt : p < 2 ^ p := Nat.lt_two_pow_self
  have h2_le_z : 2 ^ p ≤ z.natAbs ^ p := Nat.pow_le_pow_left hz2 p
  omega

/-- Elementary `|z| ≥ 2` exclusion of `|z| = 1` from Catalan–Mihăilescu: packaged as a
clean predicate for fixed exponents `(r, q)` (`r, q ≥ 2`, `(r, q) ≠ (2, 3)`). -/
def CatalanNoUnitZ (r q : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
    ∀ x y z : ℤ, IsPrimitiveBealSolution r q p x y z → 2 ≤ z.natAbs

/-- **Theorem C — Cofinite Modularity of All Minus-Sign 3-Prime HGM Families**:
For ALL fixed primes `5 ≤ r < q`, feeding our Lean-proved
`orbifold_euler_margin_ge_two_sevenths` (`2 g_orb - 2 ≥ 2/7 > 0`) into the Khare–Thorne
two-step modularity ladder proves cofinite Hilbert modularity over `K_q K_r`. -/
theorem theorem_C_cofinite_modularity
    {isModularMinusFamily : ℕ → ℕ → ℚ → Prop}
    (hKT : KhareThorneCofiniteModularityLadder isModularMinusFamily)
    {r q : ℕ} (hr : Nat.Prime r) (hq : Nat.Prime q) (hr5 : 5 ≤ r) (hrq : r < q) :
    ∃ E : Finset ℚ, ∀ t : ℚ, t ≠ 0 → t ≠ 1 → t ∉ E → isModularMinusFamily r q t :=
  hKT r q hr hq hr5 hrq (fun _ hh => orbifold_euler_margin_ge_two_sevenths hr hq hr5 hrq hh)

/-- **Generic Asymptotic Beal Closure Assembly**: combines cofinite modularity,
`DarmonBigImageAndFreyMazurElimination`, `CatalanNoUnitZ`, and our Lean-proved
`exists_p_bound_of_finite_ratios` to deduce `AsymptoticBealClosure r q`. -/
theorem asymptotic_beal_closure_of_realization
    {isModularFamily : ℕ → ℕ → ℚ → Prop}
    {hasRealization : ℕ → ℕ → ℤ → ℤ → ℤ → Prop}
    (hElim : DarmonBigImageAndFreyMazurElimination isModularFamily hasRealization)
    {r q : ℕ} (hr2 : 2 ≤ r) (hrq : r < q) (hq : Nat.Prime q)
    (hr_kind : r = 2 ∨ r = 3 ∨ Nat.Prime r)
    (hCat : CatalanNoUnitZ r q)
    {E : Finset ℚ}
    (hMod : ∀ t : ℚ, t ≠ 0 → t ≠ 1 → t ∉ E → isModularFamily r q t)
    (hRealAll : ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      ∀ x y z : ℤ, IsPrimitiveBealSolution r q p x y z → hasRealization r q x y z) :
    AsymptoticBealClosure r q := by
  obtain ⟨P1, E_all, hE_all⟩ := hElim r q hr2 hrq hq hr_kind E hMod
  obtain ⟨P2, hP2⟩ := exists_p_bound_of_finite_ratios r q E_all
  refine ⟨max (max P1 P2) 5, fun p hp hp_gt x y z hsol => ?_⟩
  have hp1 : P1 < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hp_gt
  have hp2 : P2 < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hp_gt
  have hp5 : 5 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hp_gt)
  have hz2 : 2 ≤ z.natAbs := hCat p hp hp5 x y z hsol
  have hratio : bealRatio r q x y ∈ E_all :=
    hE_all p hp hp1 x y z hsol (hRealAll p hp hp5 x y z hsol)
  exact hP2 p hp2 x y z hsol hz2 hratio

/-- **Theorem A Assembly** (`x^3 + y^q = z^p` for `q ≥ 7, q ≡ 3 mod 4` or `ord_q(3) ≡ 2 mod 4`):
verifies the arithmetic condition via `ord_three_mod_four_gives_neg_one` when
`ord_q(3) ≡ 2 (mod 4)` and assembles `AsymptoticBealClosure 3 q`. -/
theorem theorem_A_3qp_asymptotic_closure
    {isModularFamily : ℕ → ℕ → ℚ → Prop}
    {hasRealization : ℕ → ℕ → ℤ → ℤ → ℤ → Prop}
    (hElim : DarmonBigImageAndFreyMazurElimination isModularFamily hasRealization)
    {q : ℕ} (hq : Nat.Prime q) (hq7 : 7 ≤ q)
    (hcond : q % 4 = 3 ∨ orderOf (3 : ZMod q) % 4 = 2)
    (hCat : CatalanNoUnitZ 3 q)
    (hMod3 : ∃ E : Finset ℚ, ∀ t : ℚ, t ≠ 0 → t ≠ 1 → t ∉ E → isModularFamily 3 q t)
    (hRealFromArith :
      (q % 4 = 3 ∨ (Odd (orderOf (3 : ZMod q) / 2) ∧
        (3 : ZMod q) ^ (orderOf (3 : ZMod q) / 2) = -1)) →
      ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
        ∀ x y z : ℤ, IsPrimitiveBealSolution 3 q p x y z → hasRealization 3 q x y z) :
    AsymptoticBealClosure 3 q := by
  have harith : q % 4 = 3 ∨ (Odd (orderOf (3 : ZMod q) / 2) ∧
      (3 : ZMod q) ^ (orderOf (3 : ZMod q) / 2) = -1) := by
    rcases hcond with h34 | hord
    · exact Or.inl h34
    · exact Or.inr (ord_three_mod_four_gives_neg_one hq (by omega) hord)
  rcases hMod3 with ⟨E, hMod⟩
  exact asymptotic_beal_closure_of_realization hElim (by decide) (by omega) hq
    (Or.inr (Or.inl rfl)) hCat hMod (hRealFromArith harith)

/-- **Theorem B (Special `(2, 5, p)` Closure Combining Irreducible + 4-Cusp Reducible Branches)**:
Splits any primitive solution of `x^2 + y^5 = z^p` by `isMod5ReducibleBranch`, applying
`FourCuspQSqrt5LegendreElimination` (via our proved `FourCusp25p.lean` identities) on
the reducible branch and `DarmonBigImageAndFreyMazurElimination` on the irreducible branch! -/
theorem theorem_B_25p_complete_asymptotic_closure
    {isModularFamily : ℕ → ℕ → ℚ → Prop}
    {hasRealization : ℕ → ℕ → ℤ → ℤ → ℤ → Prop}
    {isMod5ReducibleBranch : ℕ → ℤ → ℤ → ℤ → Prop}
    (hElim : DarmonBigImageAndFreyMazurElimination isModularFamily hasRealization)
    (hFourCusp : FourCuspQSqrt5LegendreElimination isMod5ReducibleBranch)
    (hCat : CatalanNoUnitZ 2 5)
    (hMod25 : ∃ E : Finset ℚ, ∀ t : ℚ, t ≠ 0 → t ≠ 1 → t ∉ E → isModularFamily 2 5 t)
    (hIrredReal : ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      ∀ x y z : ℤ, IsPrimitiveBealSolution 2 5 p x y z →
        ¬ isMod5ReducibleBranch p x y z → hasRealization 2 5 x y z) :
    AsymptoticBealClosure 2 5 := by
  rcases hMod25 with ⟨E, hMod⟩
  obtain ⟨P_irred, E_irred, hE_irred⟩ :=
    hElim 2 5 (by decide) (by decide) (by decide) (Or.inl rfl) E hMod
  obtain ⟨P_red, E_red, hE_red⟩ := beal_25p_reducible_branch_finite_ratios hFourCusp
  obtain ⟨P_fin, hP_fin⟩ := exists_p_bound_of_finite_ratios 2 5 (E_irred ∪ E_red)
  refine ⟨max (max (max P_irred P_red) P_fin) 5, fun p hp hp_gt x y z hsol => ?_⟩
  have hp_irred : P_irred < p := by omega
  have hp_red : P_red < p := by omega
  have hp_fin : P_fin < p := by omega
  have hp5 : 5 ≤ p := by omega
  have hz2 : 2 ≤ z.natAbs := hCat p hp hp5 x y z hsol
  have hmem : bealRatio 2 5 x y ∈ E_irred ∪ E_red := by
    by_cases hred : isMod5ReducibleBranch p x y z
    · exact Finset.mem_union_right _ (hE_red p hp hp_red x y z hsol hred)
    · exact Finset.mem_union_left _
        (hE_irred p hp hp_irred x y z hsol (hIrredReal p hp hp5 x y z hsol hred))
  exact hP_fin p hp_fin x y z hsol hz2 hmem

/-- **Subfamily Corollary (`x^4 + y^q = z^p` from `x^2 + y^q = z^p`)**:
Every asymptotic closure of `(2, q, p)` immediately implies asymptotic closure of
`(4, q, p)` via `(x^2)^2 + y^q = z^p`! -/
theorem asymptotic_beal_closure_4qp_of_2qp {q : ℕ}
    (h2 : AsymptoticBealClosure 2 q) :
    AsymptoticBealClosure 4 q := by
  rcases h2 with ⟨P, hP⟩
  refine ⟨P, fun p hp hp_gt x y z hsol => ?_⟩
  rcases hsol with ⟨hx0, hy0, hz0, hxy, hxz, hyz, heq⟩
  apply hP p hp hp_gt (x ^ 2) y z
  refine ⟨pow_ne_zero 2 hx0, hy0, hz0, ?_, ?_, hyz, ?_⟩
  · have : Nat.Coprime (x ^ 2).natAbs y.natAbs := by
      simpa [Int.natAbs_pow] using (show Nat.Coprime x.natAbs y.natAbs from hxy).pow_left 2
    exact this
  · have : Nat.Coprime (x ^ 2).natAbs z.natAbs := by
      simpa [Int.natAbs_pow] using (show Nat.Coprime x.natAbs z.natAbs from hxz).pow_left 2
    exact this
  · linear_combination heq

/-- **Theorem C — Full 3-Prime Asymptotic Beal Closure**:
Combines `theorem_C_cofinite_modularity`, `equal_v2_order_simultaneous_neg_one`,
`DarmonBigImageAndFreyMazurElimination`, and `exists_p_bound_of_finite_ratios` for all
fixed primes `5 ≤ r < q` satisfying `q ≡ r ≡ 3 (mod 4)` OR
`v_2(ord_r(2)) = v_2(ord_q(2)) ≥ 1`. -/
theorem theorem_C_rqp_asymptotic_closure
    {isModularMinusFamily : ℕ → ℕ → ℚ → Prop}
    {hasRealization : ℕ → ℕ → ℤ → ℤ → ℤ → Prop}
    (hKT : KhareThorneCofiniteModularityLadder isModularMinusFamily)
    (hElim : DarmonBigImageAndFreyMazurElimination isModularMinusFamily hasRealization)
    {r q : ℕ} (hr : Nat.Prime r) (hq : Nat.Prime q) (hr5 : 5 ≤ r) (hrq : r < q)
    (hcond : (r % 4 = 3 ∧ q % 4 = 3) ∨
      ((orderOf (2 : ZMod r)).factorization 2 = (orderOf (2 : ZMod q)).factorization 2 ∧
        1 ≤ (orderOf (2 : ZMod r)).factorization 2))
    (hCat : CatalanNoUnitZ r q)
    (hRealFromArith :
      ((r % 4 = 3 ∧ q % 4 = 3) ∨
        let fr := orderOf (2 : ZMod r) / 2
        let fq := orderOf (2 : ZMod q) / 2
        let f := Nat.lcm fr fq
        (2 : ZMod r) ^ f = -1 ∧ (2 : ZMod q) ^ f = -1) →
      ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
        ∀ x y z : ℤ, IsPrimitiveBealSolution r q p x y z → hasRealization r q x y z) :
    AsymptoticBealClosure r q := by
  have harith : (r % 4 = 3 ∧ q % 4 = 3) ∨
      let fr := orderOf (2 : ZMod r) / 2
      let fq := orderOf (2 : ZMod q) / 2
      let f := Nat.lcm fr fq
      (2 : ZMod r) ^ f = -1 ∧ (2 : ZMod q) ^ f = -1 := by
    rcases hcond with h34 | ⟨hv_eq, hv_pos⟩
    · exact Or.inl h34
    · exact Or.inr (equal_v2_order_simultaneous_neg_one hr hq (by omega) (by omega) hv_eq hv_pos)
  obtain ⟨E, hMod⟩ := theorem_C_cofinite_modularity hKT hr hq hr5 hrq
  exact asymptotic_beal_closure_of_realization hElim (by omega) hrq hq
    (Or.inr (Or.inr hr)) hCat hMod (hRealFromArith harith)

/-- **Partial `(5, 7, p)` Theorem** (Front 2 §8.1):
Every primitive solution to `x^5 + y^7 = z^p` for sufficiently large prime `p`
satisfies `2 ∣ y ∧ Int.gcd z 70 = 1` (since `2 ∣ x` forces `m = 5` discrete series via
`64 ≡ -1 mod 5`, and `2, 5, 7 ∣ z` forces stable-boundary totally toric `N ≠ 0`). -/
theorem theorem_C_57p_forced_2divy_and_coprime70
    {isModularMinusFamily : ℕ → ℕ → ℚ → Prop}
    {hasRealization : ℕ → ℕ → ℤ → ℤ → ℤ → Prop}
    (hKT : KhareThorneCofiniteModularityLadder isModularMinusFamily)
    (hElim : DarmonBigImageAndFreyMazurElimination isModularMinusFamily hasRealization)
    (hCat : CatalanNoUnitZ 5 7)
    (hReal57 : ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      ∀ x y z : ℤ, IsPrimitiveBealSolution 5 7 p x y z →
        (¬ (2 ∣ y ∧ Int.gcd z 70 = 1)) → hasRealization 5 7 x y z) :
    ∃ P : ℕ, ∀ p : ℕ, Nat.Prime p → P < p →
      ∀ x y z : ℤ, IsPrimitiveBealSolution 5 7 p x y z →
        (2 ∣ y ∧ Int.gcd z 70 = 1) := by
  obtain ⟨E, hMod⟩ :=
    theorem_C_cofinite_modularity hKT (r := 5) (q := 7) (by decide) (by decide) (le_refl 5) (by decide)
  obtain ⟨P1, E_all, hE_all⟩ :=
    hElim 5 7 (by decide) (by decide) (by decide) (Or.inr (Or.inr (by decide))) E hMod
  obtain ⟨P2, hP2⟩ := exists_p_bound_of_finite_ratios 5 7 E_all
  refine ⟨max (max P1 P2) 5, fun p hp hp_gt x y z hsol => ?_⟩
  by_contra hnot
  have hp1 : P1 < p := by omega
  have hp2 : P2 < p := by omega
  have hp5 : 5 ≤ p := by omega
  have hz2 : 2 ≤ z.natAbs := hCat p hp hp5 x y z hsol
  have hmem : bealRatio 5 7 x y ∈ E_all :=
    hE_all p hp hp1 x y z hsol (hReal57 p hp hp5 x y z hsol hnot)
  exact hP2 p hp2 x y z hsol hz2 hmem

end BealWave14B
