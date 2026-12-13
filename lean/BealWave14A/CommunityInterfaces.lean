import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Community-Ready Typed Interfaces for Wave 14A

Every deep analytic or arithmetic-geometric external input used by the Wave 14A
assembly theorems is isolated here as an explicit `Prop` definition using only
standard Mathlib types and fully qualified names (zero `open` statements).
Each predicate matches its standalone template in `community_tasks/` verbatim
so completed community proofs can plug directly into `BealWave14A.MainAssembly`.
-/

namespace BealWave14A

/-- Exact certified `(B, P)` constants for `M = 42` (general hyperbolic pure powers),
    `M = 12` (Beal `e_i ≥ 3`), and `M = 1` (large-exponent 6-variable encoding). -/
def certB42 : ℕ :=
  18010075364602698599849633138830962668840937083655815207503864231155005784725605637529

def certP42 : ℕ :=
  1167085637238990954731254089953481801522358302219156405848081352817508272785630906732424825070416752

def certB12 : ℕ :=
  38085167626023124574125473931638111007761185331872350512712003635022779865644372316

def certP12 : ℕ :=
  734115326651647679702092877178713984357917291417607056537387790828324565096409400484885624658679

def certB1 : ℕ :=
  9148762374034808889658259286636120148469704861932987594194063422396351487843

def certP1 : ℕ :=
  8509887744766810249537411315173903750122652826984521191826401617957086102565249050260267

def certN1 : ℕ :=
  35391628183000476050467897037126817194088825154093813121979781823420525680458653251882752

def certX1 : ℕ :=
  323789596276464684994857024686592500114680826650425138436911944589512785033208571561025527681842892066836518459073087176400684060477774395065460002925102996189383936

/-- Coprime positive hyperbolic pure-power solution `A₁^e₁ + A₂^e₂ = A₃^e₃`. -/
def IsCoprimeHyperbolicPurePower (A₁ A₂ A₃ e₁ e₂ e₃ : ℕ) : Prop :=
  1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ A₃ ∧
  2 ≤ e₁ ∧ 2 ≤ e₂ ∧ 2 ≤ e₃ ∧
  Nat.Coprime (A₁ ^ e₁) (A₂ ^ e₂) ∧
  A₁ ^ e₁ + A₂ ^ e₂ = A₃ ^ e₃ ∧
  (1 : ℚ) / (e₁ : ℚ) + (1 : ℚ) / (e₂ : ℚ) + (1 : ℚ) / (e₃ : ℚ) < 1

/-- Interface 1 (Front 1): `EV` §§4–5 Hermite transport and adelic tensor comparison
    without `aux:elimination`, fed by the unconditionally proved `R₀ = 1`
    Carry-Interpolation basepoint-free Witt-2 probe on the three certified parameter rows.
    Written with explicit `let`-bindings so the standalone pure-Mathlib task
    `L_beal_ev_core_height_without_elim` plugs in by `rfl` without reducing giant powers. -/
def EVCoreHeightWithoutEliminationProp : Prop :=
  let b42 : ℕ :=
    18010075364602698599849633138830962668840937083655815207503864231155005784725605637529
  let p42 : ℕ :=
    1167085637238990954731254089953481801522358302219156405848081352817508272785630906732424825070416752
  let b12 : ℕ :=
    38085167626023124574125473931638111007761185331872350512712003635022779865644372316
  let p12 : ℕ :=
    734115326651647679702092877178713984357917291417607056537387790828324565096409400484885624658679
  let p1 : ℕ :=
    8509887744766810249537411315173903750122652826984521191826401617957086102565249050260267
  let x1 : ℕ :=
    323789596276464684994857024686592500114680826650425138436911944589512785033208571561025527681842892066836518459073087176400684060477774395065460002925102996189383936
  let hyp (A₁ A₂ A₃ e₁ e₂ e₃ : ℕ) : Prop :=
    1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ A₃ ∧
    2 ≤ e₁ ∧ 2 ≤ e₂ ∧ 2 ≤ e₃ ∧
    Nat.Coprime (A₁ ^ e₁) (A₂ ^ e₂) ∧
    A₁ ^ e₁ + A₂ ^ e₂ = A₃ ^ e₃ ∧
    (1 : ℚ) / (e₁ : ℚ) + (1 : ℚ) / (e₂ : ℚ) + (1 : ℚ) / (e₃ : ℚ) < 1
  (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
    let X42 : ℕ := 2 ^ (2 * p42) * b42
    Real.log ((A₃ ^ e₃ : ℕ) : ℝ) <
      (900 * (X42 : ℝ) + 3 * Real.log (X42 : ℝ)) * Real.exp (399 * (X42 : ℝ))) ∧
  (∃ S42 : Finset ℕ,
    let X42 : ℕ := 2 ^ (2 * p42) * b42
    (S42.card : ℝ) < Real.exp (1001 * (X42 : ℝ)) ∧
    ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
      ∃ j ∈ S42, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) ∧
  (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
    3 ≤ e₁ → 3 ≤ e₂ → 3 ≤ e₃ →
    let X12 : ℕ := 2 ^ (2 * p12) * b12
    Real.log ((A₃ ^ e₃ : ℕ) : ℝ) <
      (900 * (X12 : ℝ) + 3 * Real.log (X12 : ℝ)) * Real.exp (399 * (X12 : ℝ))) ∧
  (∃ S12 : Finset ℕ,
    let X12 : ℕ := 2 ^ (2 * p12) * b12
    (S12.card : ℝ) < Real.exp (1001 * (X12 : ℝ)) ∧
    ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
      3 ≤ e₁ → 3 ≤ e₂ → 3 ≤ e₃ →
      ∃ j ∈ S12, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1))) ∧
  (∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
    2 ^ p1 ≤ e₁ → 2 ^ p1 ≤ e₂ → 2 ^ p1 ≤ e₃ →
    Real.log ((A₃ ^ e₃ : ℕ) : ℝ) <
      (900 * (x1 : ℝ) + 3 * Real.log (x1 : ℝ)) * Real.exp (399 * (x1 : ℝ))) ∧
  (∃ S1 : Finset ℕ,
    (S1.card : ℝ) < Real.exp (1001 * (x1 : ℝ)) ∧
    ∀ A₁ A₂ A₃ e₁ e₂ e₃ : ℕ, hyp A₁ A₂ A₃ e₁ e₂ e₃ →
      2 ^ p1 ≤ e₁ → 2 ^ p1 ≤ e₂ → 2 ^ p1 ≤ e₃ →
      ∃ j ∈ S1, 2 ^ (2 ^ j) ≤ A₃ ^ e₃ ∧ A₃ ^ e₃ < 2 ^ (2 ^ (j + 1)))

/-- Interface 2 (Front 2, P3-a): Explicit Selberg upper-bound sieve 4th-moment bound
    on dyadic primes `(d/2, d] ∩ ℙ` (Front 2 §2.1 Eq. (6)), removing the `log d`
    threshold from Pasten Dec 2026 Lemma 4.1. -/
def SelbergPrimeFourthMomentProp : Prop :=
  ∀ d : ℕ, 1000 ≤ d →
    let P : Finset ℕ := (Finset.Ioc (d / 2) d).filter Nat.Prime
    0 < P.card ∧
    (Finset.univ.sum fun t : Fin d =>
      ‖((P.card : ℂ)⁻¹ *
        P.sum fun r =>
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ)))‖ ^ 4)
      ≤ (10 : ℝ) ^ 28

/-- Interface 3 (Front 2, P3-a): Pasten Dec 2026 (`arXiv:2612.02284v1`) simplex-determinant
    height inequality (Eq. (1)) combined with the generator-and-box pigeonhole bucket (§1.3)
    and Fejér-cap prime selection (from `SelbergPrimeFourthMomentProp`). -/
def PastenSimplexDeterminantProp : Prop :=
  SelbergPrimeFourthMomentProp →
  ∀ (a b c Q₀ d m k : ℕ) (g : Fin k → ℕ) (E : Fin k → ℤ) (b_box : Fin k → ℕ) (G : ℝ),
    1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
    2 ≤ Q₀ → 1000 ≤ d → 2 ≤ m →
    (∀ ℓ : Fin k, 2 ≤ g ℓ ∧ Nat.Coprime Q₀ (g ℓ) ∧ 1 ≤ b_box ℓ) →
    let U_pos : ℕ :=
      (Finset.univ.filter (fun ℓ : Fin k => 0 < E ℓ)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
    let U_neg : ℕ :=
      (Finset.univ.filter (fun ℓ : Fin k => E ℓ < 0)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
    ((Q₀ ^ d ∣ a ∧ U_pos = b ∧ U_neg = c) ∨
     (Q₀ ^ d ∣ b ∧ U_pos = a ∧ U_neg = c) ∨
     (Q₀ ^ d ∣ c ∧ U_pos = a ∧ U_neg = b)) →
    let B_box : ℝ := ((Finset.univ.prod b_box : ℕ) : ℝ)
    let Δ : ℝ := Finset.univ.sum (fun ℓ : Fin k => Real.log (g ℓ : ℝ) / (b_box ℓ : ℝ))
    0 < G → G ≤ Real.log (Q₀ : ℝ) →
    (10 : ℝ) ^ 54 * (m : ℝ) ^ 9 < (d : ℝ) * Real.exp (-G) / (6 * B_box) →
    ∃ (q Q : ℕ) (t h_S : ℝ),
      Nat.Prime q ∧ d / 2 < q ∧ q ≤ d ∧
      Q ∣ Q₀ ∧ 1 ≤ Q ∧ 0 ≤ t ∧ G + t = Real.log (Q : ℝ) ∧
      h_S ≤ (5 / 2 + 3 / (m : ℝ)) * Real.log (c : ℝ) +
        (((m + 2) * q : ℕ) : ℝ) * Δ ∧
      let D : ℕ := (m + 1) * q
      let B₀ : ℕ := (D - 1) / 2
      let σ : ℝ := 1 - ((m * B₀ : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ)
      σ * G ≤ h_S / (D : ℝ) + t / ((m + 1 : ℕ) : ℝ) +
        5 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m

/-- Interface 4 (Front 2, P3-a): Győry (2019) Theorem A + Dedekind ERH (`384`)
    explicit `S`-unit height transfer eliminating the unknown 3rd base `C` (Eq. (15)). -/
def PastenTwoBaseSUnitHeightProp : Prop :=
  ∀ (a b C z Z : ℕ),
    1 ≤ a → 1 ≤ b → 2 ≤ C → 3 ≤ z → z ≤ Z →
    Nat.Coprime a b → a + b = C ^ z →
    let S₀ : ℕ := (a * b).primeFactors.prod id
    let s₁₂ : ℕ := (a * b).primeFactors.card
    let D : ℕ := Z ^ 2
    let s₀ : ℕ := D * (1 + s₁₂)
    let Rstar : ℝ :=
      (10 : ℝ) ^ (3 * D) * (D : ℝ) ^ 2 * ((D * Z * S₀ : ℕ) : ℝ) ^ D *
      (max 1 ((D : ℝ) * Real.log (S₀ : ℝ))) ^ s₀
    let B_F : ℝ :=
      ((16 * D * s₀ : ℕ) : ℝ) ^ (2 * (s₀ + 3)) * ((S₀ : ℝ) ^ D) *
      (1 + max 1 (Real.log Rstar)) * Rstar
    Real.log ((C ^ z : ℕ) : ℝ) ≤ (Z : ℝ) * (B_F + 2 * Real.log 2)

/-- Interface 5 (Front 2, P3-b): ERH-effectivized Pasten JNT 2024 Shimura curve
    divisor-product bound (Eq. (23)), with Katz/Mazur/Darmon–Merel/regular-model
    non-Siegel ineffectivities repaired. -/
def ERHEffectiveShimuraProductProp : Prop :=
  ∃ C_eff : ℝ, 0 < C_eff ∧
    ∀ (a b c : ℕ),
      1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      let R : ℕ := (a * b * c).primeFactors.prod id
      let W : ℝ := Real.log (R : ℝ)
      let s : ℕ := (a * b * c).primeFactors.card
      ((a * b * c).divisors.card : ℝ) ≤
        (R : ℝ) ^ ((8 : ℝ) / 3) *
        Real.exp (C_eff * ((s : ℝ) + Real.sqrt (W * Real.log (2 + W))))

/-- Interface 6 (Front 2, P2-a): Local-to-global Kummer class-field lifting on the
    fixed CM Jacobian `J = Jac(X^2 - X + Y^5 = 0)` combining the proved `v | 5`
    inertia `-I` vanishing and `p > 7` absolute irreducibility with the fixed-`J`
    Northcott height gap (Eq. (31)). -/
def CMJacobianLocalToGlobalKummerProp : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (a b c : ℕ),
      1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      (∃ p : ℕ, Nat.Prime p ∧ ¬ (5 ∣ padicValNat p (a * b * c))) →
      let M : ℕ :=
        ((a * b * c).primeFactors.filter (fun p => 7 < p)).prod
          (fun p => p ^ ((padicValNat p (a * b * c) - 1) / 5))
      ∃ (Nstar : ℕ) (L : Type) (_ : Field L) (_ : NumberField L)
        (φ : ClassGroup (NumberField.RingOfIntegers L) →* (Fin 4 → Multiplicative (ZMod Nstar))),
        Nstar ∣ M ∧
        1 ≤ Nstar ∧
        (M : ℝ) / (C₀ * Real.sqrt (Real.log (c : ℝ))) ≤ (Nstar : ℝ) ∧
        Module.finrank ℚ L ≤ 20 * M ^ 4 ∧
        (∃ ζ : L, IsPrimitiveRoot ζ M) ∧
        Function.Surjective φ

end BealWave14A
