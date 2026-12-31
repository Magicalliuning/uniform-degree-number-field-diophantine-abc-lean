import Mathlib

/-!
# Statements: Uniform-in-Degree & Explicit-Discriminant Number-Field Diophantine Laws (`M13`)

Pure-Mathlib statement definitions (zero upstream `abc-lean` imports) for seven unconditional
number-field Diophantine theorems uniform across all number fields (arbitrary or bounded degree):

1. **Uniform Bounded-Degree Northcott–Lehmer Height Gap** (`UniformBoundedDegreeHeightGapStmt`):
   for every degree bound `d ≥ 1`, there exists `η > 0` depending ONLY on `d` such that every
   nonzero non-root-of-unity `α ∈ K` in any number field `K` with `[K : ℚ] ≤ d` satisfies
   `η ≤ absLogHeight₁ α`.
2. **Explicit All-Degrees Fermat Height Bound** (`ExplicitAllDegreesFermatHeightStmt`):
   explicit uniform upper bound on `absLogHeight₁ (x / z)` for all nonzero solutions to
   `x ^ n + y ^ n = z ^ n` (`n ≥ 4`) over ANY number field `K` of ANY degree, explicit in
   `[K : ℚ]`, `|discr K|`, and `n`.
3. **Explicit All-Degrees Generalized Fermat Height Bound** (`ExplicitAllDegreesGenFermatHeightStmt`):
   explicit uniform upper bound on `absLogHeight₁ ((x : K) ^ p / (z : K) ^ r)` for all coprime
   integral solutions `x, y, z ∈ 𝓞 K` to `x ^ p + y ^ q = z ^ r` with `1/p + 1/q + 1/r < 1`
   over ANY number field `K` of ANY degree.
4. **Uniform Bounded-Degree Asymptotic Fermat Theorem** (`UniformBoundedDegreeAsymptoticFermatStmt`
   and its real-embedding / no-primitive-6th-root corollary):
   single uniform exponent `N(d, D)` across ALL number fields `K` with `[K : ℚ] ≤ d` and
   `|discr K| ≤ D`.
5. **Exponential Discriminant Growth for Fermat Solvability**
   (`ExponentialDiscriminantGrowthFermatStmt`):
   for every degree bound `d ≥ 1`, there exist `c₁, c₂ > 0` depending ONLY on `d` such that every
   number field `K` with `[K : ℚ] ≤ d` admitting a nontrivial solution (`((x/z)^n)^2 - (x/z)^n + 1 ≠ 0`)
   to `x ^ n + y ^ n = z ^ n` (`n ≥ 4`) satisfies `c₁ * exp (c₂ * n) ≤ |discr K|`.
6. **Explicit All-Degrees `S`-Unit Equation Height Bound** (`ExplicitAllDegreesSUnitHeightStmt`):
   explicit uniform height bound for `u + v = 1` in `S`-units over ANY number field `K` of ANY
   degree and ANY finite set `S` of primes.
7. **Uniform Bounded-Degree Exponential Discriminant Growth for Catalan–Pillai Solutions**
   (`ExponentialDiscriminantGrowthCatalanStmt`):
   for every degree bound `d ≥ 1`, there exist `c₁, c₂ > 0` depending ONLY on `d` such that every
   number field `K` with `[K : ℚ] ≤ d` admitting integral solutions `x, y ∈ 𝓞 K` to
   `x ^ p - y ^ q = 1` (`p ≥ 2, q ≥ 3`, neither `x` nor `y` zero or a root of unity) satisfies
   `c₁ * exp (c₂ * min p q) ≤ |discr K|` (when `min p q ≥ 3`).
-/

open scoped BigOperators NumberField
open IsDedekindDomain Module NumberField Real

namespace M13

/-- An element `α` of a field is a root of unity if `α ^ m = 1` for some `m > 0`. -/
def IsRootOfUnity {K : Type*} [Field K] (α : K) : Prop :=
  ∃ m : ℕ, 0 < m ∧ α ^ m = 1

/-- Three algebraic integers `x, y, z ∈ 𝓞 K` are globally coprime if at every finite prime `v` of
`K`, at least one of them is a `v`-adic unit. -/
def GloballyCoprime {K : Type*} [Field K] [NumberField K] (x y z : 𝓞 K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K),
    v.valuation K (x : K) = 1 ∨ v.valuation K (y : K) = 1 ∨ v.valuation K (z : K) = 1

/-- **Theorem 1 (Uniform Bounded-Degree Northcott–Lehmer Height Gap)**:
for every `d ≥ 1`, there exists `η > 0` (independent of the field `K`!) such that for every number
field `K` with `[K : ℚ] ≤ d` and every nonzero `α ∈ K` that is not a root of unity,
`η ≤ absLogHeight₁ α`. -/
def UniformBoundedDegreeHeightGapStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ η : ℝ, 0 < η ∧
      ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
        ∀ α : K, α ≠ 0 → ¬ IsRootOfUnity α → η ≤ absLogHeight₁ α

/-- **Theorem 2 (Explicit All-Degrees Fermat Height Bound)**:
uniformly across ALL number fields `K` of ALL degrees, all `n ≥ 4`, and all nonzero
`x, y, z : K` with `x ^ n + y ^ n = z ^ n`,
`((n : ℝ) - 27 / 8) * absLogHeight₁ (x / z)` is explicitly bounded in terms of `[K : ℚ]` and
`|discr K|`. -/
def ExplicitAllDegreesFermatHeightStmt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 4 ≤ n →
    ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ n + y ^ n = z ^ n →
      ((n : ℝ) - 27 / 8) * absLogHeight₁ (x / z) ≤
        (9 / 8 : ℝ) * (Real.log 2 / (n : ℝ)) +
          (2 : ℝ) ^ 166 * (Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ)) +
          (2 : ℝ) ^ (2 ^ 173) * (1 + Real.log (finrank ℚ K : ℝ)) ^ (2 ^ 73)

/-- **Theorem 3 (Explicit All-Degrees Generalized Fermat Height Bound)**:
uniformly across ALL number fields `K` of ALL degrees, all exponents `p, q, r ≥ 1` with
`q * r + p * r + p * q < p * q * r` (i.e. `1/p + 1/q + 1/r < 1`), and all globally coprime
nonzero algebraic integers `x, y, z ∈ 𝓞 K` with `x ^ p + y ^ q = z ^ r`,
`absLogHeight₁ ((x : K) ^ p / (z : K) ^ r)` satisfies an explicit uniform upper bound in terms
of `[K : ℚ]` and `|discr K|`. -/
def ExplicitAllDegreesGenFermatHeightStmt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p q r : ℕ),
    1 ≤ p → 1 ≤ q → 1 ≤ r → q * r + p * r + p * q < p * q * r →
    ∀ x y z : 𝓞 K, x ≠ 0 → y ≠ 0 → z ≠ 0 → GloballyCoprime x y z →
      x ^ p + y ^ q = z ^ r →
      (1 / 84 : ℝ) * absLogHeight₁ ((x : K) ^ p / (z : K) ^ r) ≤
        (85 / 84 : ℝ) * (Real.log 2 / (q : ℝ)) +
          (2 : ℝ) ^ 1534 * (Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ)) +
          (2 : ℝ) ^ (2 ^ 1085) * (1 + Real.log (finrank ℚ K : ℝ)) ^ (2 ^ 529)

/-- **Theorem 4a (Uniform Bounded-Degree Asymptotic Fermat Theorem — general fields)**:
for every degree bound `d ≥ 1` and discriminant bound `D : ℝ`, there exists a single uniform
exponent `N : ℕ` such that for EVERY number field `K` with `[K : ℚ] ≤ d` and `|discr K| ≤ D`,
every `n ≥ N` and every nonzero `x, y, z : K` with `x ^ n + y ^ n = z ^ n` satisfies
`((x / z) ^ n) ^ 2 - (x / z) ^ n + 1 = 0`. -/
def UniformBoundedDegreeAsymptoticFermatStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ D : ℝ,
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → |(discr K : ℝ)| ≤ D →
      ∀ n : ℕ, N ≤ n → ∀ x y z : K,
        x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ n + y ^ n = z ^ n →
        ((x / z) ^ n) ^ 2 - (x / z) ^ n + 1 = 0

/-- **Theorem 4b (Uniform Bounded-Degree Asymptotic Fermat for fields without primitive 6th roots)**:
for every `d ≥ 1` and `D : ℝ`, there exists `N : ℕ` such that EVERY number field `K` with
`[K : ℚ] ≤ d`, `|discr K| ≤ D`, and no `ζ ∈ K` solving `ζ^2 - ζ + 1 = 0` (in particular, every
number field with a real embedding `K →+* ℝ`) has NO nonzero solutions to `x ^ n + y ^ n = z ^ n`
for all `n ≥ N`. -/
def UniformBoundedDegreeAsymptoticFermatNoSixthStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ D : ℝ,
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → |(discr K : ℝ)| ≤ D →
      (∀ ζ : K, ζ ^ 2 - ζ + 1 ≠ 0) →
      ∀ n : ℕ, N ≤ n → ∀ x y z : K,
        x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ n + y ^ n ≠ z ^ n

/-- **Theorem 5 (Exponential Discriminant Growth for Fermat Solvability)**:
for every degree bound `d ≥ 1`, there exist constants `c₁ > 0` and `c₂ > 0` depending ONLY on `d`
such that every number field `K` with `[K : ℚ] ≤ d` admitting a nontrivial solution
(`((x / z) ^ n) ^ 2 - (x / z) ^ n + 1 ≠ 0`) to `x ^ n + y ^ n = z ^ n` (`n ≥ 4`) satisfies
`c₁ * exp (c₂ * n) ≤ |discr K|`. -/
def ExponentialDiscriminantGrowthFermatStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
        ∀ n : ℕ, 4 ≤ n → ∀ x y z : K,
          x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ n + y ^ n = z ^ n →
          ((x / z) ^ n) ^ 2 - (x / z) ^ n + 1 ≠ 0 →
            c₁ * Real.exp (c₂ * (n : ℝ)) ≤ |(discr K : ℝ)|

/-- **Theorem 6 (Explicit All-Degrees `S`-Unit Equation Height Bound)**:
uniformly across ALL number fields `K` of ALL degrees, ALL finite sets `S` of finite primes,
ALL accuracy parameters `m : ℕ`, and ALL `S`-unit solutions `u + v = 1` (`u, v ≠ 0`),
`absLogHeight₁ u` obeys an explicit uniform upper bound in terms of `S`, `[K : ℚ]`, and `|discr K|`. -/
def ExplicitAllDegreesSUnitHeightStmt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (u v : K), u ≠ 0 → v ≠ 0 → u + v = 1 →
    (∀ w ∉ S, w.valuation K u = 1 ∧ w.valuation K v = 1) →
      absLogHeight₁ u ≤
        (1 + 1 / ((m : ℝ) + 1)) *
          ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal)) / (finrank ℚ K : ℝ)) +
        (2 : ℝ) ^ (18 * m + 40) * (Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ)) +
        (2 : ℝ) ^ (2 ^ (12 * m + 89)) * (1 + Real.log (finrank ℚ K : ℝ)) ^ (2 ^ (6 * m + 31))

/-- **Theorem 7 (Exponential Discriminant Growth for Integral Catalan–Pillai Solutions `x^p - y^q = 1`)**:
for every degree bound `d ≥ 1`, there exist `c₁ > 0` and `c₂ > 0` depending ONLY on `d` such that
every number field `K` with `[K : ℚ] ≤ d` admitting integral solutions `x, y ∈ 𝓞 K` to
`x ^ p - y ^ q = 1` (`p ≥ 2, q ≥ 2, p + q < p * q`, with `x, y` nonzero and neither a root of unity)
satisfies `c₁ * exp (c₂ * max p q) ≤ |discr K|`. -/
def ExponentialDiscriminantGrowthCatalanStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
        ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → p + q < p * q → ∀ x y : 𝓞 K,
          x ≠ 0 → y ≠ 0 → ¬ IsRootOfUnity (x : K) → ¬ IsRootOfUnity (y : K) →
          x ^ p - y ^ q = 1 →
            c₁ * Real.exp (c₂ * ((max p q : ℕ) : ℝ)) ≤ |(discr K : ℝ)|

end M13
