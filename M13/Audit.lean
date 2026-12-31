import M13.UniformDiophantine

/-!
# Audit (`M13.Audit`)

Type-checks all eight theorem signatures against `M13.Statement` and verifies via
`#guard_msgs in #print axioms` that every theorem depends solely on the three standard
Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace M13.Audit

example : M13.UniformBoundedDegreeHeightGapStmt :=
  M13.unconditional_uniform_bounded_degree_height_gap
example : M13.ExplicitAllDegreesFermatHeightStmt :=
  M13.unconditional_explicit_all_degrees_fermat_height
example : M13.ExplicitAllDegreesGenFermatHeightStmt :=
  M13.unconditional_explicit_all_degrees_gen_fermat_height
example : M13.UniformBoundedDegreeAsymptoticFermatStmt :=
  M13.unconditional_uniform_bounded_degree_asymptotic_fermat
example : M13.UniformBoundedDegreeAsymptoticFermatNoSixthStmt :=
  M13.unconditional_uniform_bounded_degree_asymptotic_fermat_no_sixth
example : M13.ExponentialDiscriminantGrowthFermatStmt :=
  M13.unconditional_exponential_discriminant_growth_fermat
example : M13.ExplicitAllDegreesSUnitHeightStmt :=
  M13.unconditional_explicit_all_degrees_sunit_height
example : M13.ExponentialDiscriminantGrowthCatalanStmt :=
  M13.unconditional_exponential_discriminant_growth_catalan

/-- info: 'M13.unconditional_uniform_bounded_degree_height_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M13.unconditional_uniform_bounded_degree_height_gap

/-- info: 'M13.unconditional_explicit_all_degrees_fermat_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M13.unconditional_explicit_all_degrees_fermat_height

/-- info: 'M13.unconditional_explicit_all_degrees_gen_fermat_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M13.unconditional_explicit_all_degrees_gen_fermat_height

/-- info: 'M13.unconditional_uniform_bounded_degree_asymptotic_fermat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M13.unconditional_uniform_bounded_degree_asymptotic_fermat

/--
info: 'M13.unconditional_uniform_bounded_degree_asymptotic_fermat_no_sixth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms M13.unconditional_uniform_bounded_degree_asymptotic_fermat_no_sixth

/-- info: 'M13.unconditional_exponential_discriminant_growth_fermat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M13.unconditional_exponential_discriminant_growth_fermat

/-- info: 'M13.unconditional_explicit_all_degrees_sunit_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M13.unconditional_explicit_all_degrees_sunit_height

/-- info: 'M13.unconditional_exponential_discriminant_growth_catalan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M13.unconditional_exponential_discriminant_growth_catalan

end M13.Audit
