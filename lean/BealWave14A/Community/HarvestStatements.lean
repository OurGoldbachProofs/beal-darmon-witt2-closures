import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Exact harvested statement definitions for the 6 clean non-shell community-proved
tasks integrated into Manuscript 16 (`BealWave14A` and Sections 3, 4, 7, 11, 12, 15).

Each `Prop` definition below matches the corresponding harvested theorem in
`lean/Harvested/Conjectures/Erdos/Beal16*.lean` verbatim (`import Mathlib` only,
zero `open`).
-/

namespace BealWave14A.Community

noncomputable section

/-- L-erdos-beal16-selberg-prime-fourth-moment (§12.1): Explicit Selberg upper-bound sieve fourth moment on dyadic primes `(d/2, d]`. -/
def CommunityBeal16SelbergPrimeFourthMomentStmt : Prop :=
  (
  ∀ d : ℕ, 1000 ≤ d →
    let P : Finset ℕ := (Finset.Ioc (d / 2) d).filter Nat.Prime
    0 < P.card ∧
    (Finset.univ.sum fun t : Fin d =>
      ‖((P.card : ℂ)⁻¹ *
        P.sum fun r =>
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ)))‖ ^ 4)
      ≤ (10 : ℝ) ^ 28)

/-- L-erdos-beal16-pasten-simplex-determinant (§12.2): Pasten simplex-determinant height inequality with generator-box pigeonhole and Fejér-cap prime selection. -/
def CommunityBeal16PastenSimplexDeterminantStmt : Prop :=
  ((∀ d : ℕ, 1000 ≤ d →
    let P : Finset ℕ := (Finset.Ioc (d / 2) d).filter Nat.Prime
    0 < P.card ∧
    (Finset.univ.sum fun t : Fin d =>
      ‖((P.card : ℂ)⁻¹ *
        P.sum fun r =>
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ)))‖ ^ 4)
      ≤ (10 : ℝ) ^ 28) →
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
        5 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m)

/-- L-erdos-beal16-ev-discrepancy-split-and-jet-translation-core (§§11.2 & 11.4): Multivariate Taylor-shift jet invertibility, Hermite grid sums, discrepancy-split attenuation, and B-choice contradiction. -/
def CommunityBeal16EvDiscrepancySplitAndJetTranslationCoreStmt : Prop :=
  ((∀ (A : Type) [CommRing A] (f J L : ℕ), J ≤ L →
        let rowSet : Finset (Fin f → ℕ) :=
          (Fintype.piFinset (fun _ : Fin f => Finset.range (L + 1))).filter
            (fun I => Finset.univ.sum I ≤ L)
        let colSet : Finset (Fin f → ℕ) :=
          (Fintype.piFinset (fun _ : Fin f => Finset.range (J + 1))).filter
            (fun R => Finset.univ.sum R ≤ J)
        rowSet.card = Nat.choose (f + L) f ∧
        colSet.card = Nat.choose (f + J) f ∧
        ∀ (h : MvPolynomial (Fin f) A) (z : Fin f → A),
          IsUnit (MvPolynomial.eval z h) →
          let shiftPoly : MvPolynomial (Fin f) A →ₐ[A] MvPolynomial (Fin f) A :=
            MvPolynomial.aeval (fun i : Fin f => MvPolynomial.C (z i) + MvPolynomial.X i)
          let S : (Fin f → ℕ) → (Fin f → ℕ) → A := fun I R =>
            AddMonoidAlgebra.coeff
              (shiftPoly (h * Finset.univ.prod (fun i : Fin f => MvPolynomial.X i ^ (I i))))
              (Finsupp.equivFunOnFinite.symm R)
          ∃ W : (Fin f → ℕ) → (Fin f → ℕ) → A,
            ∀ R₁ ∈ colSet, ∀ R₂ ∈ colSet,
              rowSet.sum (fun I => W R₁ I * S I R₂) = if R₁ = R₂ then (1 : A) else 0) ∧
      (∀ (f K T L_a L_b : ℕ) (ρ : ℝ),
        1 ≤ K → 0 < ρ → ρ ≤ 1 → (6 : ℝ) ≤ ρ * (T : ℝ) →
        L_a ≤ 8 * K * T → L_b ≤ 8 * K * T →
        let J : ℕ := Nat.floor (ρ * (T : ℝ))
        let jstar : ℕ := J / 2
        ρ * (T : ℝ) / 3 ≤ (jstar : ℝ) ∧
        Nat.choose (f + L_a) f + Nat.choose (f + L_b) f ≤ 2 * (8 * K * T + 1) ^ f ∧
        (((Nat.choose (f + L_a) f + Nat.choose (f + L_b) f : ℕ) : ℝ) /
          (Nat.choose (f + jstar) f : ℝ)) ≤ 2 * (48 * (K : ℝ) / ρ) ^ f) ∧
      (∀ (m : ℕ) (Lstar Lprime η : ℝ),
        (1024 : ℝ) ≤ Lstar → 0 ≤ η →
        let r0 : ℝ := (17 : ℝ) / 16
        let Lk : ℕ → ℝ := fun k => Lstar * r0 ^ k
        Lk m ≤ Lprime →
        let σk : ℕ → ℝ := fun k =>
          Real.exp (-(Lk k) / 32) + Real.exp (-Lstar / 32) * Real.sqrt (Lk k / Lprime) + η
        (Finset.range (m + 1)).sum (fun k => Real.sqrt (Lk k / Lprime)) ≤ 48 ∧
        (Finset.range (m + 1)).sum (fun k => Real.exp (-(Lk k) / 64)) ≤
          2 * Real.exp (-Lstar / 64) ∧
        (Finset.range (m + 1)).sum (fun k => Lk k / σk k) ≤
          48 * Real.exp (Lstar / 32) * Lprime) ∧
      (∀ (n : ℕ) (B lam β u₁ u₂ : ℝ),
        1 ≤ n → 0 < B → 0 < lam → 0 < β → 0 ≤ u₁ → 0 ≤ u₂ →
        β * (n : ℝ) < u₁ + u₂ →
        let X : ℝ := (n : ℝ) * B
        let κ : ℝ := 10000 / β
        let Nstar : ℕ := Nat.ceil (Real.exp (1000 * X))
        Real.exp (-(lam * B * u₁)) * min (1 : ℝ) ((Nstar : ℝ) * Real.exp (-(κ * B * u₂))) ≤
          max (Real.exp (-(lam * β * X / 2))) (2 * Real.exp (-(4000 * X)))) ∧
      (∀ (n : ℕ) (e L_c l_M s_A C_dim w : ℝ),
        1 ≤ n → 0 < e → 0 ≤ L_c → 0 ≤ w →
        let B : ℕ :=
          1 + Nat.floor ((L_c + l_M + s_A * Real.log C_dim + (2 * w + e) * Real.log 2) / (85 * e))
        ¬ (85 * e * (n : ℝ) * (B : ℝ) ≤
            L_c + (n : ℝ) * (l_M + s_A * Real.log C_dim) + (2 * w + e) * Real.log 2)))

/-- L-erdos-beal16-darmon-cartan-lagrangians-and-local-denominator-exclusion (Theorem I §§3.1–3.2): Non-maximal lattice counterexample, trace-determinant symplectic pairing, split/non-split Cartan Lagrangians, and local DVR denominator exclusion. -/
def CommunityBeal16DarmonCartanLagrangiansAndLocalDenominatorExclusionStmt : Prop :=
  (
  letI := Classical.propDecidable;
  (∀ (p : ℕ) [Fact (Nat.Prime p)],
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 1 + (p : ℤ)]]
    let P : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of ![![1, -((p : ℚ)⁻¹)], ![0, (p : ℚ)⁻¹]]
    let Pinv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, (p : ℚ)]]
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1 + (p : ℤ)]]
    Pinv * P = 1 ∧ P * Pinv = 1 ∧
    Pinv * (A.map (Int.castRingHom ℚ)) * P = B.map (Int.castRingHom ℚ) ∧
    A.map (Int.castRingHom (ZMod p)) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∧
    let Bmod : Matrix (Fin 2) (Fin 2) (ZMod p) := B.map (Int.castRingHom (ZMod p))
    Bmod = Matrix.of ![![1, 1], ![0, 1]] ∧
    Bmod ≠ 1 ∧ (Bmod - 1) ^ 2 = 0) ∧
  (∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
    ∀ (k : Type) [Field k] [Fintype k] [Algebra (ZMod p) k] (c : k), c ≠ 0 →
      let V := Fin 2 → k
      let e : V → V → ZMod p := fun x y =>
        Algebra.trace (ZMod p) k (c * (x 0 * y 1 - x 1 * y 0))
      let E : (V × V) → (V × V) → ZMod p := fun a b => e a.1 b.1 + e a.2 b.2
      (∀ x : V, e x x = 0) ∧
      (∀ x : V, (∀ y : V, e x y = 0) → x = 0) ∧
      (∀ v : V, v ≠ 0 →
        let L : Set V := {x : V | ∃ a : k, x = a • v}
        (∀ x ∈ L, ∀ y ∈ L, e x y = 0) ∧
        (∀ w : V, (∀ x ∈ L, e x w = 0) ↔ w ∈ L)) ∧
      (let splitMap : kˣ → Matrix (Fin 2) (Fin 2) k := fun u =>
        Matrix.of ![![(u : k), 0], ![0, -((u⁻¹ : kˣ) : k)]]
       let splitGraph : kˣ → Set (V × V) := fun u =>
        {z : V × V | z.2 = (splitMap u).mulVec z.1}
       Fintype.card kˣ = Fintype.card k - 1 ∧
       Function.Injective splitGraph ∧
       ∀ u : kˣ,
         Matrix.det (splitMap u) = -1 ∧
         (∀ a d : k,
           splitMap u * Matrix.of ![![a, 0], ![0, d]] =
           Matrix.of ![![a, 0], ![0, d]] * splitMap u) ∧
         (∀ z : V × V, (∀ w ∈ splitGraph u, E w z = 0) ↔ z ∈ splitGraph u)) ∧
      (∀ (k₂ : Type) [Field k₂] [Fintype k₂] [Algebra k k₂],
        Module.finrank k k₂ = 2 →
        let S : Finset k₂ˣ := Finset.univ.filter (fun β : k₂ˣ => Algebra.norm k (β : k₂) = -1)
        S.card = Fintype.card k + 1 ∧
        ∀ (e₂ : k₂ ≃ₗ[k] V),
          let mulLin : k₂ → (V →ₗ[k] V) := fun γ =>
            e₂.toLinearMap.comp ((Algebra.lmul k k₂ γ).comp e₂.symm.toLinearMap)
          let nsGraph : k₂ˣ → Set (V × V) := fun β =>
            {z : V × V | z.2 = mulLin (β : k₂) z.1}
          Function.Injective nsGraph ∧
          ∀ β ∈ S,
            LinearMap.det (mulLin (β : k₂)) = -1 ∧
            (∀ γ : k₂, (mulLin (β : k₂)).comp (mulLin γ) = (mulLin γ).comp (mulLin (β : k₂))) ∧
            (∀ z : V × V, (∀ w ∈ nsGraph β, E w z = 0) ↔ z ∈ nsGraph β))) ∧
  (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (_ : Irreducible ϖ) (α β : Matrix (Fin 2) (Fin 2) R),
    let K := FractionRing R
    let ι : R →+* K := algebraMap R K
    let kRes := R ⧸ Ideal.span ({ϖ} : Set R)
    let πRes : R →+* kRes := Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R))
    (¬ ∃ c : kRes, β.map πRes = c • (1 : Matrix (Fin 2) (Fin 2) kRes)) →
    let L : Matrix (Fin 2) (Fin 2) R → Set ((Fin 2 → K) × (Fin 2 → K)) := fun M =>
      {z | ∃ x y : Fin 2 → R,
        (∀ i : Fin 2, ι ϖ * z.1 i = ι (x i)) ∧
        (∀ i : Fin 2, ι ϖ * z.2 i = ι (y i)) ∧
        (∀ i : Fin 2, πRes (y i) = ((M.map πRes).mulVec (fun j => πRes (x j))) i)}
    let actU : Matrix (Fin 2) (Fin 2) K → (Fin 2 → K) × (Fin 2 → K) →
        (Fin 2 → K) × (Fin 2 → K) := fun U z =>
      (fun i => U 0 0 * z.1 i + U 0 1 * z.2 i,
       fun i => U 1 0 * z.1 i + U 1 1 * z.2 i)
    ∀ U : Matrix (Fin 2) (Fin 2) K,
      (∀ z ∈ L α, actU U z ∈ L β) →
      ∀ i j : Fin 2, ∃ r : R, ι r = U i j))

/-- L-erdos-beal16-rigid-unipotent-pair-dickson-cover-and-2adic-q8 (§4.3, §§7.1 & 7.3, Wave 14B Lemma 15.1): Rigid rank-2 unipotent pair classification, Dickson double cover, cyclotomic quotient bounds, Newton-slope -7/4 quartic irreducibility, and 2-adic Q_8 containment. -/
def CommunityBeal16RigidUnipotentPairDicksonCoverAnd2adicQ8Stmt : Prop :=
  letI := Classical.propDecidable;
      let dickson : ∀ (R : Type) [CommRing R], ℕ → R → R → R := fun R _ n X u =>
        let pair : R × R :=
          Nat.rec ((2 : R), X) (fun _ acc => (acc.2, X * acc.2 - u * acc.1)) n
        pair.1;
      (∀ (k : Type) [Field k] (U V : Matrix (Fin 2) (Fin 2) k) (c : k),
        U ≠ 1 → (U - 1) ^ 2 = 0 → V ≠ 1 → (V - 1) ^ 2 = 0 →
        Matrix.trace (U * V) = c → c ≠ 2 →
        (Matrix.det U = 1 ∧ Matrix.det V = 1) ∧
        (∀ v : Fin 2 → k, U.mulVec v = v → V.mulVec v = v → v = 0) ∧
        (∃ P : Matrix.GeneralLinearGroup (Fin 2) k,
          P⁻¹.val * U * P.val = Matrix.of ![![1, 1], ![0, 1]] ∧
          P⁻¹.val * V * P.val = Matrix.of ![![1, 0], ![c - 2, 1]]) ∧
        (∀ M : Matrix (Fin 2) (Fin 2) k,
          M * U = U * M → M * V = V * M → ∃ s : k, M = s • (1 : Matrix (Fin 2) (Fin 2) k)) ∧
        (∀ W : Submodule k (Fin 2 → k),
          (∀ x ∈ W, U.mulVec x ∈ W) → (∀ x ∈ W, V.mulVec x ∈ W) → W = ⊥ ∨ W = ⊤)) ∧
      (∀ (k : Type) [Field k] (G : Type) [Group G] (n₁ n₂ : G)
        (N : Subgroup G), N = Subgroup.closure ({n₁, n₂} : Set G) → N.Normal →
        ∀ (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 2) k) (c : k),
          (∀ g : G, Matrix.det (ρ₁ g).val = Matrix.det (ρ₂ g).val) →
          (ρ₁ n₁).val ≠ 1 → ((ρ₁ n₁).val - 1) ^ 2 = 0 →
          (ρ₁ n₂).val ≠ 1 → ((ρ₁ n₂).val - 1) ^ 2 = 0 →
          (ρ₂ n₁).val ≠ 1 → ((ρ₂ n₁).val - 1) ^ 2 = 0 →
          (ρ₂ n₂).val ≠ 1 → ((ρ₂ n₂).val - 1) ^ 2 = 0 →
          Matrix.trace ((ρ₁ n₁).val * (ρ₁ n₂).val) = c →
          Matrix.trace ((ρ₂ n₁).val * (ρ₂ n₂).val) = c →
          c ≠ 2 →
          ∃! η : G →* kˣ,
            (∀ g : G, η g ^ 2 = 1) ∧
            (∀ n ∈ N, η n = 1) ∧
            ∃ Q : Matrix.GeneralLinearGroup (Fin 2) k,
              ∀ g : G, (ρ₂ g).val = (η g : k) • (Q.val * (ρ₁ g).val * Q⁻¹.val)) ∧
      (∀ (R : Type) [CommRing R] (n : ℕ) (Z : Rˣ) (u : R),
        dickson R n ((Z : R) + u * ((Z⁻¹ : Rˣ) : R)) u =
          (Z : R) ^ n + u ^ n * ((Z⁻¹ : Rˣ) : R) ^ n) ∧
      (∀ (K : Type) [Field K] (g : ℕ) (Z Y u s : K),
        Z ≠ 0 → Y ^ 2 = Z * (Z ^ (2 * (2 * g + 1)) + s * Z ^ (2 * g + 1) - u ^ (2 * g + 1)) →
        (Y / Z ^ (g + 1)) ^ 2 = dickson K (2 * g + 1) (Z - u * Z⁻¹) (-u) + s) ∧
      (∀ (K : Type) [Field K] (n q : ℕ) (t s U V : K),
        t ≠ 0 → s ≠ 0 → 1 - s ≠ 0 → 1 - t * s ≠ 0 → U ≠ 0 → V ≠ 0 →
        let Rval : K := (1 - t * s) / (1 - s)
        U ^ n = s * Rval → V ^ q = Rval / (t * s) →
        dickson K n (U + U⁻¹) 1 + 2 = t * (dickson K q (V + V⁻¹) 1 + 2)) ∧
      (∀ (r : ℕ) (a b : ℤ),
        Nat.Prime r → 5 ≤ r → (2 : ℤ) ∣ a → b % 4 = 1 → Int.gcd a b = 1 →
        2 ≤ max a.natAbs b.natAbs →
        let H₀ : ℕ := max a.natAbs b.natAbs
        let Φ : ℤ := (Finset.range r).sum (fun j => (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ j)
        a + b ≠ 0 ∧
        (a + b) * Φ = a ^ r + b ^ r ∧
        Odd Φ ∧
        ¬ ((r : ℤ) ^ 2 ∣ Φ) ∧
        (H₀ : ℤ) ^ (r - 1) ≤ 2 * Φ ∧
        (r : ℤ) < Φ) ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (ϖ δ : R), Irreducible ϖ → Associated (2 : R) ϖ → Associated δ (ϖ ^ 5) →
        let K := FractionRing R
        let ι : R →+* K := algebraMap R K
        let f : Polynomial K :=
          Polynomial.C (3 : K) * Polynomial.X ^ 4 -
          Polynomial.C (4 : K) * Polynomial.X ^ 3 +
          Polynomial.C (6 * ι δ) * Polynomial.X ^ 2 -
          Polynomial.C (12 * ι δ) * Polynomial.X +
          Polynomial.C (4 * ι δ - ι δ ^ 2)
        f = Polynomial.C (3 : K) * (Polynomial.X - 1) ^ 4 +
            Polynomial.C (8 : K) * (Polynomial.X - 1) ^ 3 +
            Polynomial.C (6 * (1 + ι δ)) * (Polynomial.X - 1) ^ 2 -
            Polynomial.C ((1 + ι δ) ^ 2) ∧
        f.natDegree = 4 ∧
        Irreducible f) ∧
      (let SL2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
       ∃ Q : Subgroup SL2,
         Q.Normal ∧
         Nat.card Q = 8 ∧
         Nonempty (Q ≃* QuaternionGroup 2) ∧
         (∀ g : SL2, g ∈ Q ↔ Matrix.trace g.val = 0 ∨ g = 1 ∨ g = -1) ∧
         (∀ g : SL2, g ≠ 1 → g ^ 2 = 1 → g = -1) ∧
         (∀ H : Subgroup SL2,
           (∀ L₁ L₂ : Submodule (ZMod 3) (Fin 2 → ZMod 3),
             Module.finrank (ZMod 3) L₁ = 1 → Module.finrank (ZMod 3) L₂ = 1 →
             ∃ h : H, L₁.map (Matrix.toLin' (h.1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) = L₂) →
           Q ≤ H))

/-- L-erdos-beal16-pasten-manin-graph-propagation-and-cyclic-divisor-avg (§12.5): Pasten–Manin regular-model component-graph propagation, cyclic divisor-product averaging, small/large exponent splitting, and Jensen log-concavity. -/
def CommunityBeal16PastenManinGraphPropagationAndCyclicDivisorAvgStmt : Prop :=
  (letI := Classical.propDecidable;
  (∀ (V Vt : Type) [Fintype V] [Fintype Vt]
    (π : Vt → V) (a d u : Vt → ℝ) (I : Vt → Vt → ℝ) (w : V → V → ℝ) (c : V → ℝ),
    Function.Surjective π →
    (∀ C : Vt, 0 < a C) →
    (∀ C : Vt, 0 < d C) →
    (∀ C C' : Vt, C ≠ C' → 0 ≤ I C C') →
    (∀ C : Vt, Finset.univ.sum (fun C' : Vt => a C' * I C C') = 0) →
    (∀ C : Vt, ∀ B' : V, B' ≠ π C →
      (Finset.univ.filter (fun C' : Vt => π C' = B')).sum (fun C' => a C' * I C C') =
        d C * w (π C) B') →
    (∀ C : Vt, Finset.univ.sum (fun C' : Vt => a C' * u C' * I C C') ≤ d C * c (π C)) →
    let v : V → ℝ := fun B => sInf (Set.image u {C : Vt | π C = B})
    (∀ B B' : V, B ≠ B' → 0 ≤ w B B') ∧
    (∀ B : V,
      (∀ C : Vt, π C = B → v B ≤ u C) ∧
      (∃ C : Vt, π C = B ∧ u C = v B) ∧
      (Finset.univ.filter (fun B' : V => B' ≠ B)).sum (fun B' => w B B' * (v B' - v B)) ≤ c B)) ∧
  (∀ (V : Type) [Fintype V] [Nonempty V]
    (w : V → V → ℝ) (v : V → ℝ) (D0 D1 : ℝ),
    0 ≤ D0 → 1 ≤ D1 →
    (∀ x y : V, 0 ≤ w x y) →
    (∀ x y : V, w x y = 0 ∨ 1 ≤ w x y) →
    (∀ x : V, Finset.univ.sum (fun y : V => w x y) ≤ D1) →
    (∀ x : V, Finset.univ.sum (fun y : V => w x y * (v y - v x)) ≤ D0) →
    (∀ (x0 xinf : V) (k r : ℕ) (p : Fin (k + 1) → V),
      (∀ z : V, v x0 ≤ v z) →
      0 ≤ v xinf →
      k ≤ r →
      p 0 = x0 →
      p (Fin.last k) = xinf →
      (∀ i : Fin k, 0 < w (p i.castSucc) (p i.succ)) →
      ∀ z : V, -v z ≤ D0 * (Finset.range r).sum (fun j => D1 ^ j)) ∧
    ((∀ a b : V, Relation.ReflTransGen (fun x y => 0 < w x y) a b) →
      (∃ xinf : V, 0 ≤ v xinf) →
      ∀ z : V, -v z ≤ D0 * (Finset.range (Fintype.card V - 1)).sum (fun j => D1 ^ j))) ∧
  (∀ (r : ℕ) (D0 D1 : ℝ),
    0 ≤ D0 → (D1 = 1 ∨ 2 ≤ D1) →
    let w : Fin (r + 1) → Fin (r + 1) → ℝ := fun x y =>
      if x.val < r ∧ y.val = x.val + 1 then 1
      else if 1 ≤ x.val ∧ x.val < r ∧ y.val = 0 then D1 - 1
      else if 1 ≤ r ∧ x.val = r ∧ y.val = 0 then 1
      else 0
    let U : ℕ → ℝ := fun k => D0 * (Finset.range k).sum (fun j => D1 ^ j)
    let v : Fin (r + 1) → ℝ := fun x => U x.val - U r
    (∀ x y : Fin (r + 1), 0 ≤ w x y) ∧
    (∀ x y : Fin (r + 1), w x y = 0 ∨ 1 ≤ w x y) ∧
    (∀ x : Fin (r + 1), Finset.univ.sum (fun y : Fin (r + 1) => w x y) ≤ D1) ∧
    (∀ x : Fin (r + 1), Finset.univ.sum (fun y : Fin (r + 1) => w x y * (v y - v x)) ≤ D0) ∧
    (∀ a b : Fin (r + 1), Relation.ReflTransGen (fun x y => 0 < w x y) a b) ∧
    (∀ x : Fin (r + 1), v 0 ≤ v x) ∧
    v (Fin.last r) = 0 ∧
    -v 0 = D0 * (Finset.range r).sum (fun j => D1 ^ j) ∧
    (∀ (k : ℕ) (p : Fin (k + 1) → Fin (r + 1)),
      p 0 = 0 → p (Fin.last k) = Fin.last r →
      (∀ i : Fin k, 0 < w (p i.castSucc) (p i.succ)) → r ≤ k)) ∧
  (∀ (n' N R : ℕ) (p e : Fin n' → ℕ) (K : ℝ),
    5 ≤ n' →
    1 ≤ N →
    1 ≤ R →
    N ≤ 2 ^ 8 * R →
    0 < K →
    Function.Injective p →
    (∀ i : Fin n', Nat.Prime (p i) ∧ Odd (p i) ∧ p i ∣ N) →
    (∀ i : Fin n', 1 ≤ e i) →
    let b0 : ℕ := if Even n' then 2 else 3
    let M : Fin n' → Finset (Fin n') := fun j =>
      Finset.univ.filter (fun i : Fin n' => (i.val + n' - j.val) % n' < b0)
    (∀ j : Fin n',
      ((Finset.univ.filter (fun i : Fin n' => i ∉ M j)).prod (fun i => (2 * e i : ℝ))) ≤
        K * (N : ℝ) ^ ((8 : ℝ) / 3) *
          ((M j).prod (fun i => (p i : ℝ)))) →
    Even (n' - b0) ∧
    2 ≤ n' - b0 ∧
    (∀ j : Fin n', (M j).card = b0) ∧
    (∀ i : Fin n', (Finset.univ.filter (fun j : Fin n' => i ∈ M j)).card = b0) ∧
    (∀ i : Fin n', (Finset.univ.filter (fun j : Fin n' => i ∉ M j)).card = n' - b0) ∧
    Finset.univ.prod p ≤ N ∧
    Finset.univ.prod (fun i : Fin n' => (1 + e i : ℝ)) ≤
      Finset.univ.prod (fun i : Fin n' => (2 * e i : ℝ)) ∧
    Finset.univ.prod (fun i : Fin n' => (2 * e i : ℝ)) ≤
      K ^ ((n' : ℝ) / ((n' - b0 : ℕ) : ℝ)) *
        (N : ℝ) ^ ((8 : ℝ) / 3 + 11 * (b0 : ℝ) / (3 * ((n' - b0 : ℕ) : ℝ))) ∧
    Real.log (Finset.univ.prod (fun i : Fin n' => (1 + e i : ℝ))) ≤
      ((n' : ℝ) / ((n' - b0 : ℕ) : ℝ)) * Real.log K +
        ((8 : ℝ) / 3 + 11 * (b0 : ℝ) / (3 * ((n' - b0 : ℕ) : ℝ))) *
          (Real.log (R : ℝ) + 8 * Real.log 2)) ∧
  (∀ (s R : ℕ) (p e : Fin s → ℕ) (Y K3 : ℝ),
    1 ≤ R →
    0 < Y →
    0 < K3 →
    Function.Injective p →
    (∀ i : Fin s, Nat.Prime (p i) ∧ p i ∣ R) →
    (∀ i : Fin s, 1 ≤ e i) →
    Finset.univ.prod (fun i : Fin s => (e i : ℝ)) ≤ K3 * (R : ℝ) ^ 3 →
    let W : ℝ := Real.log (R : ℝ)
    let smallSet : Finset (Fin s) :=
      Finset.univ.filter (fun i : Fin s => (e i : ℝ) ≤ Real.exp Y)
    let largeSet : Finset (Fin s) :=
      Finset.univ.filter (fun i : Fin s => Real.exp Y < (e i : ℝ))
    Real.log (((smallSet.prod (fun i => p i ^ e i) : ℕ) : ℝ)) ≤ W * Real.exp Y ∧
    (largeSet.card : ℝ) ≤ (3 * W + Real.log K3) / Y) ∧
  (∀ (s : ℕ) (x : Fin s → ℝ) (W : ℝ),
    1 ≤ s →
    (∀ i : Fin s, 0 < x i) →
    Finset.univ.sum x = W →
    Finset.univ.prod (fun i : Fin s => 2 + x i) ≤ (2 + W / (s : ℝ)) ^ s ∧
    Finset.univ.sum (fun i : Fin s => Real.log (2 + x i)) ≤
      (s : ℝ) * Real.log (2 + W / (s : ℝ)) ∧
    (Finset.univ.sum (fun i : Fin s => Real.log (2 + x i)) =
      (s : ℝ) * Real.log (2 + W / (s : ℝ)) ↔
        ∀ i : Fin s, x i = W / (s : ℝ))))

abbrev SelbergPrimeFourthMomentStmt : Prop := CommunityBeal16SelbergPrimeFourthMomentStmt
abbrev PastenSimplexDeterminantStmt : Prop := CommunityBeal16PastenSimplexDeterminantStmt
abbrev EvDiscrepancySplitAndJetTranslationCoreStmt : Prop := CommunityBeal16EvDiscrepancySplitAndJetTranslationCoreStmt
abbrev DarmonCartanLagrangiansAndLocalDenominatorExclusionStmt : Prop := CommunityBeal16DarmonCartanLagrangiansAndLocalDenominatorExclusionStmt
abbrev RigidUnipotentPairDicksonCoverAnd2adicQ8Stmt : Prop := CommunityBeal16RigidUnipotentPairDicksonCoverAnd2adicQ8Stmt
abbrev PastenManinGraphPropagationAndCyclicDivisorAvgStmt : Prop := CommunityBeal16PastenManinGraphPropagationAndCyclicDivisorAvgStmt

end
end BealWave14A.Community
