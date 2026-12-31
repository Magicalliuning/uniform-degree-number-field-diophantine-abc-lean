# Uniform-in-Degree & Explicit-Discriminant Number-Field Diophantine Laws (`M13`)

An unconditional Lean 4 (`v4.36.0`) formalization combining [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (`Theorems.abc_numberField_all_degrees` and `Theorems.abc_numberField_explicit`, MIT-verified at `https://math.mit.edu/~drew/abc-lean/`) with a self-contained proof of the **Uniform Bounded-Degree Northcott–Lehmer Height Gap** to prove eight uniform number-field Diophantine theorems with **zero `sorry`, zero `admit`, zero custom axioms**:

1. **Uniform Bounded-Degree Northcott–Lehmer Height Gap** (`M13.unconditional_uniform_bounded_degree_height_gap`):
   for every degree bound `d ≥ 1`, there exists a single uniform constant `η > 0` (**independent of the number field `K`**) such that every nonzero non-root-of-unity `α ∈ K` in any number field `K` with `[K : ℚ] ≤ d` satisfies `η ≤ absLogHeight₁ α`.
2. **Explicit All-Degrees Fermat Height Bound** (`M13.unconditional_explicit_all_degrees_fermat_height`):
   uniformly across **ALL** number fields `K` of **ALL** degrees, all `n ≥ 4`, and all nonzero `x, y, z : K` with `x ^ n + y ^ n = z ^ n`,
   ```
   (n - 27/8) * absLogHeight₁ (x / z) ≤
     (9/8) * (log 2 / n) + 2^166 * (log |discr K| / [K : ℚ]) + 2^(2^173) * (1 + log [K : ℚ])^(2^73).
   ```
3. **Explicit All-Degrees Generalized Fermat Height Bound** (`M13.unconditional_explicit_all_degrees_gen_fermat_height`):
   uniformly across **ALL** number fields `K` of **ALL** degrees, all exponents `p, q, r ≥ 1` with `1/p + 1/q + 1/r < 1`, and all globally coprime nonzero algebraic integers `x, y, z ∈ 𝓞 K` with `x ^ p + y ^ q = z ^ r`,
   ```
   (1/84) * absLogHeight₁ (x^p / z^r) ≤
     (85/84) * (log 2 / q) + 2^1534 * (log |discr K| / [K : ℚ]) + 2^(2^1085) * (1 + log [K : ℚ])^(2^529).
   ```
4. **Uniform Bounded-Degree Asymptotic Fermat Theorem** (`M13.unconditional_uniform_bounded_degree_asymptotic_fermat` & `M13.unconditional_uniform_bounded_degree_asymptotic_fermat_no_sixth`):
   for every degree bound `d ≥ 1` and discriminant bound `D : ℝ`, there exists a single uniform exponent `N(d, D)` such that for **EVERY** number field `K` with `[K : ℚ] ≤ d` and `|discr K| ≤ D`, every nonzero solution to `x ^ n + y ^ n = z ^ n` (`n ≥ N`) satisfies `((x / z) ^ n) ^ 2 - (x / z) ^ n + 1 = 0` — hence **no nonzero solutions at all** whenever `K` has no primitive 6th root of unity (including every number field with a real embedding).
5. **Exponential Discriminant Growth for Fermat Solvability** (`M13.unconditional_exponential_discriminant_growth_fermat`):
   for every degree bound `d ≥ 1`, there exist `c₁, c₂ > 0` depending **ONLY on `d`** such that every number field `K` with `[K : ℚ] ≤ d` admitting a nontrivial solution (`((x / z) ^ n) ^ 2 - (x / z) ^ n + 1 ≠ 0`) to `x ^ n + y ^ n = z ^ n` (`n ≥ 4`) satisfies
   ```
   c₁ * exp (c₂ * n) ≤ |discr K|.
   ```
6. **Explicit All-Degrees `S`-Unit Equation Height Bound** (`M13.unconditional_explicit_all_degrees_sunit_height`):
   uniformly across **ALL** number fields `K` of **ALL** degrees, all finite sets `S` of primes, and all accuracy parameters `m : ℕ`, every `S`-unit solution `u + v = 1` satisfies an explicit height bound in `∑_{w ∈ S} log N(w)`, `[K : ℚ]`, and `|discr K|`.
7. **Exponential Discriminant Growth for Integral Catalan–Pillai Solutions** (`M13.unconditional_exponential_discriminant_growth_catalan`):
   for every degree bound `d ≥ 1`, there exist `c₁, c₂ > 0` depending **ONLY on `d`** such that every number field `K` with `[K : ℚ] ≤ d` admitting integral solutions `x, y ∈ 𝓞 K` to `x ^ p - y ^ q = 1` (`p, q ≥ 2`, `p + q < p * q`, neither `x` nor `y` zero or a root of unity) satisfies
   ```
   c₁ * exp (c₂ * max p q) ≤ |discr K|.
   ```

## Architecture

- [`M13/Statement.lean`](M13/Statement.lean): 100% pure-Mathlib definitions and all eight theorem statement types (zero upstream `abc-lean` imports).
- [`M13/NorthcottGap.lean`](M13/NorthcottGap.lean): Kronecker's theorem + Uniform Bounded-Degree Northcott–Lehmer Height Gap via `NumberField.exists_nat_le_mulHeight₁`, complex embedding height bounds, Vieta coefficient bounds on `minpoly ℤ (n * α)`, and `absLogHeight₁_map`.
- [`M13/UniformDiophantine.lean`](M13/UniformDiophantine.lean): prime-average radical bounds and unconditional proofs of Theorems 2–7.
- [`M13/Audit.lean`](M13/Audit.lean): signature verification and `#guard_msgs in #print axioms` for all eight theorems.
- [`M13.lean`](M13.lean): root umbrella module.

## Verification Status

- **Author-verified** on Lean `v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, upstream `lsernau/abc-lean` commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`): 4/4 modules + root `M13.lean` compile with **0 errors, 0 warnings**, default `200000` heartbeats, `CLEAN_ZERO_FORBIDDEN`, and `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`. See [`VERIFICATION.md`](VERIFICATION.md) and [`replay.sh`](replay.sh).
- **Status note**: Published on GitHub with Palomar manifest files prepared; not yet submitted to or independently accepted by Palomar.
