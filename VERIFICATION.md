# Verification Receipt (`M13`)

- **Date**: 2026-12-31
- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Pinned Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Pinned Upstream**: `lsernau/abc-lean` @ `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (independently verified at `https://math.mit.edu/~drew/abc-lean/`)
- **Build Command**: `lean -j2 -M8704 -o .build/<mod>.olean <mod>.lean` (default `maxHeartbeats = 200000`, `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1`)

## Module Build Summary (0 errors, 0 warnings)

| Module | Lines | Elapsed | Peak RSS | Result |
|---|---:|---:|---:|---|
| `M13/Statement.lean` | 163 | 38.34s | 6.89 GiB | PASS |
| `M13/NorthcottGap.lean` | 291 | 44.45s | 6.94 GiB | PASS |
| `M13/UniformDiophantine.lean` | 963 | 169.48s | 7.46 GiB | PASS |
| `M13/Audit.lean` | 66 | 33.78s | 7.28 GiB | PASS |
| `M13.lean` | 4 | 32.17s | 7.27 GiB | PASS |
| **Total** | **1,487** | **318.22s** | **≤ 7.46 GiB** | **ALL PASSED** |

## Axiom & Hygiene Checks

- Forbidden-token scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `maxHeartbeats`): **`CLEAN_ZERO_FORBIDDEN`** across all 5 Lean source files.
- `#guard_msgs in #print axioms` in `M13/Audit.lean` confirms all eight main theorems depend solely on `[propext, Classical.choice, Quot.sound]`:
  - `M13.unconditional_uniform_bounded_degree_height_gap`
  - `M13.unconditional_explicit_all_degrees_fermat_height`
  - `M13.unconditional_explicit_all_degrees_gen_fermat_height`
  - `M13.unconditional_uniform_bounded_degree_asymptotic_fermat`
  - `M13.unconditional_uniform_bounded_degree_asymptotic_fermat_no_sixth`
  - `M13.unconditional_exponential_discriminant_growth_fermat`
  - `M13.unconditional_explicit_all_degrees_sunit_height`
  - `M13.unconditional_exponential_discriminant_growth_catalan`

## Verified Source SHA-256 Checksums (100% local/remote parity)

```
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
1e749b5ed522af1282968badae2b6e47aee4daad7fe1c743b64cd1e8f1856b9b  lakefile.toml
78217adf6d656b045dc0961fcab36b06e414d8442630f74500cdbc504279e413  M13.lean
d0c193d232086a7b40dbb57c7fedce4dac932ee8cd574ec6563f238824d723cb  M13/Statement.lean
5c638bd5d37067bf669ffca2cbf85567611662e0435beaf13722be5e2400b462  M13/NorthcottGap.lean
661b5b6b09900d593ca1c5e3af77ebef44ba324a8ccaec68192bfe34620685fa  M13/UniformDiophantine.lean
65b998e380d3dd0fec1617a1fcd9d3bacfd6015f415c6932661fd0800d3ef5be  M13/Audit.lean
```

## Verification Scope Honesty

This receipt documents **author verification** and **GitHub publication**. It has not yet been submitted to or independently accepted by Palomar.
