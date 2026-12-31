import Mathlib
import Theorems.AbcNumberField
import Lib.Height.Absolute
import Lib.Height.Combination
import M13.Statement
import M13.NorthcottGap

/-!
# Uniform-in-Degree & Explicit-Discriminant Number-Field Diophantine Laws (`M13.UniformDiophantine`)

Proves Theorems 2–7 of `M13.Statement` unconditionally from `lsernau/abc-lean`
(`Theorems.abc_numberField_all_degrees` and `Theorems.abc_numberField_explicit`) combined with
`M13.unconditional_uniform_bounded_degree_height_gap`.
-/

open scoped BigOperators NumberField
open Height IsDedekindDomain Module NumberField Real

noncomputable section

namespace M13

/-! ### 1. Prime-average radical bounds -/

private lemma h1_ord_pow {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : K) (m : ℕ) : v.ord (x ^ m) = (m : ℤ) * v.ord x :=
  Valuation.ord_pow (v.valuation K) x m

private lemma h1_ord_div {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x / y) = v.ord x - v.ord y :=
  Valuation.ord_div (v.valuation K) hx hy

private lemma h1_ord_pos_iff {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {x : K} (hx : x ≠ 0) : 0 < v.ord x ↔ v.valuation K x < 1 :=
  Valuation.ord_pos_iff (v.valuation K) hx

private lemma hasFiniteSupport_ord {K : Type*} [Field K] [NumberField K] (x : K) :
    Function.HasFiniteSupport (fun v : HeightOneSpectrum (𝓞 K) => v.ord x) := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun v : HeightOneSpectrum (𝓞 K) => v.ord (0 : K)) = 0 := by ext v; simp
    rw [h0]; exact Function.hasFiniteSupport_zero
  · have hfin := HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) hx
    refine hfin.subset fun v hv => ?_
    change v.valuation K x ≠ 1
    intro h1
    exact hv ((v.ord_eq_zero_iff hx).mpr h1)

private lemma primeAverage_posPart_neg_ord_le {K : Type*} [Field K] [NumberField K] (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) => (((-v.ord x)⁺ : ℤ) : ℝ)) ≤
      absLogHeight₁ x := by
  rw [absLogHeight₁_eq_embeddings_add_primeAverage]
  have harch : 0 ≤ (∑ σ : K →+* ℂ, log⁺ ‖σ x‖) / (finrank ℚ K : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => posLog_nonneg) (Nat.cast_nonneg _)
  linarith

private lemma primeAverage_posPart_ord_le {K : Type*} [Field K] [NumberField K] (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) => (((v.ord x)⁺ : ℤ) : ℝ)) ≤
      absLogHeight₁ x := by
  have h := primeAverage_posPart_neg_ord_le (x⁻¹)
  rw [absLogHeight₁_inv] at h
  convert h using 2
  ext v
  simp [Valuation.ord_inv]

private lemma logRadical_le_of_primeAverage {K : Type*} [Field K] [NumberField K]
    {x : K} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) {b : HeightOneSpectrum (𝓞 K) → ℝ}
    (hb_nn : ∀ v, 0 ≤ b v) (hb_fin : Function.HasFiniteSupport b)
    (hpt : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1) → 1 ≤ b v) :
    logRadical x ≤ primeAverage b := by
  classical
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1}
  have hS_fin : S.Finite :=
    (HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) hx₀).union
      (HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) (sub_ne_zero.mpr hx₁))
  let T : Finset (HeightOneSpectrum (𝓞 K)) := hS_fin.toFinset
  let U : Finset (HeightOneSpectrum (𝓞 K)) := T ∪ hb_fin.toFinset
  have hrad : logRadical x = (∑ v ∈ T, v.logNorm) / (finrank ℚ K : ℝ) := by
    rw [logRadical, truncatedCount]
    congr 1
    rw [finsum_mem_eq_finite_toFinset_sum _ hS_fin]
  have hpa : primeAverage b = (∑ v ∈ U, b v * v.logNorm) / (finrank ℚ K : ℝ) := by
    refine primeAverage_eq_sum fun v hv => ?_
    by_contra hne
    have hmem : v ∈ hb_fin.toFinset := hb_fin.mem_toFinset.mpr hne
    exact hv (Finset.mem_union_right T hmem)
  rw [hrad, hpa]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc ∑ v ∈ T, v.logNorm
      ≤ ∑ v ∈ T, b v * v.logNorm := by
        refine Finset.sum_le_sum fun v hv => ?_
        have h1 : 1 ≤ b v := hpt v (hS_fin.mem_toFinset.mp hv)
        have hpos : 0 ≤ v.logNorm := v.logNorm_pos.le
        nlinarith
    _ ≤ ∑ v ∈ U, b v * v.logNorm :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun v _ _ => mul_nonneg (hb_nn v) v.logNorm_pos.le

private lemma logRadical_le_sum_finset {K : Type*} [Field K] [NumberField K]
    {x : K} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ w ∉ S, w.valuation K x = 1 ∧ w.valuation K (1 - x) = 1) :
    logRadical x ≤ (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal)) / (finrank ℚ K : ℝ) := by
  classical
  let R : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1}
  have hR_fin : R.Finite :=
    (HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) hx₀).union
      (HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) (sub_ne_zero.mpr hx₁))
  have hsub : hR_fin.toFinset ⊆ S := by
    intro v hv
    by_contra hvS
    have hmem : v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1 := hR_fin.mem_toFinset.mp hv
    obtain ⟨hxw, h1xw⟩ := hS v hvS
    have hxm1 : v.valuation K (x - 1) = 1 := by
      rw [show x - 1 = -(1 - x) by ring, Valuation.map_neg, h1xw]
    rcases hmem with h | h
    · exact h hxw
    · exact h hxm1
  rw [logRadical, truncatedCount, finsum_mem_eq_finite_toFinset_sum _ hR_fin]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => v.logNorm_pos.le

private lemma absLogHeight₁_one_sub_le {K : Type*} [Field K] [NumberField K] (u : K) :
    absLogHeight₁ (1 - u) ≤ absLogHeight₁ u + Real.log 2 := by
  have h := absLogHeight₁_sub_le (1 : K) u
  rw [absLogHeight₁_one, zero_add] at h
  exact h

private lemma absLogHeight₁_sub_one_le {K : Type*} [Field K] [NumberField K] (u : K) :
    absLogHeight₁ (u - 1) ≤ absLogHeight₁ u + Real.log 2 := by
  have h := absLogHeight₁_sub_le u (1 : K)
  rw [absLogHeight₁_one, add_zero] at h
  exact h

private lemma log_rootDiscr_eq {K : Type*} [Field K] [NumberField K] :
    Real.log (rootDiscr K) = Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ) :=
  log_rootDiscr K

private lemma one_le_abs_discr {K : Type*} [Field K] [NumberField K] :
    (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have hnn : 0 ≤ Real.log (rootDiscr K) := log_rootDiscr_nonneg K
  rw [log_rootDiscr_eq] at hnn
  have hd_pos : (0 : ℝ) < (finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlog_nn : 0 ≤ Real.log |(discr K : ℝ)| := by
    have := mul_nonneg hnn hd_pos.le
    rwa [div_mul_cancel₀ _ hd_pos.ne'] at this
  have hne : (discr K : ℤ) ≠ 0 := NumberField.discr_ne_zero K
  have hpos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
  calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (Real.log |(discr K : ℝ)|) := Real.exp_le_exp.mpr hlog_nn
    _ = |(discr K : ℝ)| := Real.exp_log hpos

private lemma fermat_radical_bound {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (heq : x ^ n + y ^ n = z ^ n) :
    logRadical ((x / z) ^ n) ≤ 3 * absLogHeight₁ (x / z) + Real.log 2 / (n : ℝ) := by
  set a : K := x / z
  set b : K := y / z
  set u : K := a ^ n
  have ha : a ≠ 0 := div_ne_zero hx hz
  have hb : b ≠ 0 := div_ne_zero hy hz
  have hsum : a ^ n + b ^ n = 1 := by
    dsimp only [a, b]
    rw [div_pow, div_pow, ← add_div, heq, div_self (pow_ne_zero n hz)]
  have hu0 : u ≠ 0 := pow_ne_zero n ha
  have h1u : 1 - u = b ^ n := by linear_combination -hsum
  have hu1 : u ≠ 1 := by
    intro h1
    have : b ^ n = 0 := by rw [← h1u, h1, sub_self]
    exact pow_ne_zero n hb this
  have hum1 : u - 1 = -(b ^ n) := by linear_combination hsum
  let f1 : HeightOneSpectrum (𝓞 K) → ℝ := fun v => (((v.ord a)⁺ : ℤ) : ℝ)
  let f2 : HeightOneSpectrum (𝓞 K) → ℝ := fun v => (((-v.ord a)⁺ : ℤ) : ℝ)
  let f3 : HeightOneSpectrum (𝓞 K) → ℝ := fun v => (((v.ord b)⁺ : ℤ) : ℝ)
  have hf1_fin : Function.HasFiniteSupport f1 := ((hasFiniteSupport_ord a).posPart).intCast
  have hf2_fin : Function.HasFiniteSupport f2 := (((hasFiniteSupport_ord a).fun_neg).posPart).intCast
  have hf3_fin : Function.HasFiniteSupport f3 := ((hasFiniteSupport_ord b).posPart).intCast
  have hf_sum_fin : Function.HasFiniteSupport (fun v => f1 v + f2 v + f3 v) :=
    ((hf1_fin.union hf2_fin).union hf3_fin).subset fun v hv => by
      by_contra h
      simp only [Set.mem_union, not_or] at h
      have h1 : f1 v = 0 := Function.notMem_support.mp h.1.1
      have h2 : f2 v = 0 := Function.notMem_support.mp h.1.2
      have h3 : f3 v = 0 := Function.notMem_support.mp h.2
      exact hv (by simp [h1, h2, h3])
  have hrad_pa : logRadical u ≤ primeAverage (fun v => f1 v + f2 v + f3 v) := by
    refine logRadical_le_of_primeAverage hu0 hu1 (fun v => ?_) hf_sum_fin (fun v hv => ?_)
    · have h1 : 0 ≤ f1 v := by dsimp only [f1]; exact_mod_cast posPart_nonneg (v.ord a)
      have h2 : 0 ≤ f2 v := by dsimp only [f2]; exact_mod_cast posPart_nonneg (-v.ord a)
      have h3 : 0 ≤ f3 v := by dsimp only [f3]; exact_mod_cast posPart_nonneg (v.ord b)
      linarith
    · have h1_nn : 0 ≤ f1 v := by dsimp only [f1]; exact_mod_cast posPart_nonneg (v.ord a)
      have h2_nn : 0 ≤ f2 v := by dsimp only [f2]; exact_mod_cast posPart_nonneg (-v.ord a)
      have h3_nn : 0 ≤ f3 v := by dsimp only [f3]; exact_mod_cast posPart_nonneg (v.ord b)
      by_cases ha0 : v.ord a ≠ 0
      · rcases lt_or_gt_of_ne ha0 with hlt | hgt
        · have hge1 : (1 : ℝ) ≤ f2 v := by
            have : (1 : ℤ) ≤ (-v.ord a)⁺ := by
              rw [posPart_def]; exact le_max_of_le_left (by omega)
            dsimp only [f2]; exact_mod_cast this
          linarith
        · have hge1 : (1 : ℝ) ≤ f1 v := by
            have : (1 : ℤ) ≤ (v.ord a)⁺ := by
              rw [posPart_def]; exact le_max_of_le_left (by omega)
            dsimp only [f1]; exact_mod_cast this
          linarith
      · push Not at ha0
        have hva1 : v.valuation K a = 1 := (v.ord_eq_zero_iff ha).mp ha0
        have hvu1 : v.valuation K u = 1 := by simp [u, hva1]
        have hvum1 : v.valuation K (u - 1) ≠ 1 := hv.resolve_left (not_not.mpr hvu1)
        rw [hum1, Valuation.map_neg] at hvum1
        have hvb_le : v.valuation K (b ^ n) ≤ 1 := by
          rw [← h1u]
          have htri := (v.valuation K).map_add 1 (-u)
          rw [Valuation.map_neg, map_one, hvu1, max_self] at htri
          simpa [sub_eq_add_neg] using htri
        have hvb_lt : v.valuation K (b ^ n) < 1 := lt_of_le_of_ne hvb_le hvum1
        have hord_bn : 0 < v.ord (b ^ n) := (h1_ord_pos_iff v (pow_ne_zero n hb)).mpr hvb_lt
        rw [h1_ord_pow] at hord_bn
        have hnz : (0 : ℤ) < (n : ℤ) := by omega
        have hord_b_pos : 0 < v.ord b := by nlinarith
        have hge1 : (1 : ℝ) ≤ f3 v := by
          have : (1 : ℤ) ≤ (v.ord b)⁺ := by
            rw [posPart_def]; exact le_max_of_le_left (by omega)
          dsimp only [f3]; exact_mod_cast this
        linarith
  have hpa_le : primeAverage (fun v => f1 v + f2 v + f3 v) ≤
      2 * absLogHeight₁ a + absLogHeight₁ b := by
    have h12 : Function.HasFiniteSupport (fun v => f1 v + f2 v) :=
      (hf1_fin.union hf2_fin).subset fun v hv => by
        by_contra h; simp only [Set.mem_union, not_or] at h
        exact hv (by simp [Function.notMem_support.mp h.1, Function.notMem_support.mp h.2])
    rw [primeAverage_add h12 hf3_fin, primeAverage_add hf1_fin hf2_fin]
    have h1 := primeAverage_posPart_ord_le a
    have h2 := primeAverage_posPart_neg_ord_le a
    have h3 := primeAverage_posPart_ord_le b
    linarith
  have hb_le : absLogHeight₁ b ≤ absLogHeight₁ a + Real.log 2 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : (n : ℝ) * absLogHeight₁ b ≤ (n : ℝ) * absLogHeight₁ a + Real.log 2 := by
      calc (n : ℝ) * absLogHeight₁ b
          = absLogHeight₁ (b ^ n) := (absLogHeight₁_pow b n).symm
        _ = absLogHeight₁ (1 - u) := by rw [h1u]
        _ ≤ absLogHeight₁ u + Real.log 2 := absLogHeight₁_one_sub_le u
        _ = (n : ℝ) * absLogHeight₁ a + Real.log 2 := by rw [absLogHeight₁_pow]
    have h2 := (le_div_iff₀ hn_pos).mpr (by linarith : absLogHeight₁ b * (n : ℝ) ≤ (n : ℝ) * absLogHeight₁ a + Real.log 2)
    have h3 : ((n : ℝ) * absLogHeight₁ a + Real.log 2) / (n : ℝ) =
        absLogHeight₁ a + Real.log 2 / (n : ℝ) := by field_simp
    linarith
  linarith

/-! ### 2. Theorem 2: Explicit All-Degrees Fermat Height Bound -/

/-- **Theorem 2 (Explicit All-Degrees Fermat Height Bound)** — unconditional. -/
theorem unconditional_explicit_all_degrees_fermat_height : ExplicitAllDegreesFermatHeightStmt := by
  intro K _ _ n hn x y z hx hy hz heq
  set a : K := x / z
  set b : K := y / z
  set u : K := a ^ n
  have ha : a ≠ 0 := div_ne_zero hx hz
  have hb : b ≠ 0 := div_ne_zero hy hz
  have hsum : a ^ n + b ^ n = 1 := by
    dsimp only [a, b]
    rw [div_pow, div_pow, ← add_div, heq, div_self (pow_ne_zero n hz)]
  have hu0 : u ≠ 0 := pow_ne_zero n ha
  have hu1 : u ≠ 1 := by
    intro h1
    have : b ^ n = 0 := by linear_combination hsum - h1
    exact pow_ne_zero n hb this
  have habc := Theorems.abc_numberField_all_degrees 7 hu0 hu1
  have hrad := fermat_radical_bound (by omega : 1 ≤ n) hx hy hz heq
  rw [absLogHeight₁_pow, log_rootDiscr_eq] at habc
  rw [show (1 : ℝ) + 1 / ((7 : ℕ) + 1 : ℝ) = 9 / 8 by norm_num,
    show 18 * 7 + 40 = 166 by norm_num,
    show 12 * 7 + 89 = 173 by norm_num,
    show 6 * 7 + 31 = 73 by norm_num] at habc
  generalize (2 : ℝ) ^ 166 * (Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ)) = Dterm at habc ⊢
  generalize (2 : ℝ) ^ (2 ^ 173) * (1 + Real.log (finrank ℚ K : ℝ)) ^ (2 ^ 73) = Eterm at habc ⊢
  linarith only [habc, hrad]

/-! ### 3. Theorem 3: Explicit All-Degrees Generalized Fermat Height Bound -/

private lemma inv_sum_le_41_42_of_ordered {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hlt : b * c + a * c + a * b < a * b * c) :
    (1 : ℝ) / (a : ℝ) + 1 / (b : ℝ) + 1 / (c : ℝ) ≤ 41 / 42 := by
  have ha2 : 2 ≤ a := by
    by_contra h
    have ha1 : a = 1 := by omega
    subst ha1
    nlinarith
  by_cases ha_eq2 : a = 2
  · subst ha_eq2
    have hb3 : 3 ≤ b := by nlinarith
    by_cases hb_eq3 : b = 3
    · subst hb_eq3
      have hc7 : 7 ≤ c := by nlinarith
      have hc_le : (1 : ℝ) / (c : ℝ) ≤ 1 / 7 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc7)
      linarith
    · by_cases hb_eq4 : b = 4
      · subst hb_eq4
        have hc5 : 5 ≤ c := by nlinarith
        have hc_le : (1 : ℝ) / (c : ℝ) ≤ 1 / 5 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc5)
        linarith
      · have hb5 : 5 ≤ b := by omega
        have hc5 : 5 ≤ c := by omega
        have hb_le : (1 : ℝ) / (b : ℝ) ≤ 1 / 5 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb5)
        have hc_le : (1 : ℝ) / (c : ℝ) ≤ 1 / 5 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc5)
        linarith
  · by_cases ha_eq3 : a = 3
    · subst ha_eq3
      have hb3 : 3 ≤ b := by omega
      have hc4 : 4 ≤ c := by nlinarith
      have hb_le : (1 : ℝ) / (b : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb3)
      have hc_le : (1 : ℝ) / (c : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc4)
      linarith
    · have ha4 : 4 ≤ a := by omega
      have hb4 : 4 ≤ b := by omega
      have hc4 : 4 ≤ c := by omega
      have ha_le : (1 : ℝ) / (a : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha4)
      have hb_le : (1 : ℝ) / (b : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb4)
      have hc_le : (1 : ℝ) / (c : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc4)
      linarith

private lemma inv_sum_le_41_42 {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hlt : q * r + p * r + p * q < p * q * r) :
    (1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) ≤ 41 / 42 := by
  rcases le_total p q with hpq | hqp
  · rcases le_total q r with hqr | hrq
    · exact inv_sum_le_41_42_of_ordered hp hpq hqr hlt
    · rcases le_total p r with hpr | hrp
      · have h := inv_sum_le_41_42_of_ordered hp hpr hrq (by nlinarith)
        linarith
      · have h := inv_sum_le_41_42_of_ordered hr hrp hpq (by nlinarith)
        linarith
  · rcases le_total p r with hpr | hrp
    · have h := inv_sum_le_41_42_of_ordered hq hqp hpr (by nlinarith)
      linarith
    · rcases le_total q r with hqr | hrq
      · have h := inv_sum_le_41_42_of_ordered hq hqr hrp (by nlinarith)
        linarith
      · have h := inv_sum_le_41_42_of_ordered hr hrq hqp (by nlinarith)
        linarith

private lemma gen_fermat_radical_bound {K : Type*} [Field K] [NumberField K]
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {x y z : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hcop : GloballyCoprime x y z) (heq : x ^ p + y ^ q = z ^ r) :
    logRadical ((x : K) ^ p / (z : K) ^ r) ≤
      ((1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) *
        absLogHeight₁ ((x : K) ^ p / (z : K) ^ r) + Real.log 2 / (q : ℝ) := by
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx
  have hyK : (y : K) ≠ 0 := by exact_mod_cast hy
  have hzK : (z : K) ≠ 0 := by exact_mod_cast hz
  have heqK : (x : K) ^ p + (y : K) ^ q = (z : K) ^ r := by exact_mod_cast heq
  set u : K := (x : K) ^ p / (z : K) ^ r
  have hu0 : u ≠ 0 := div_ne_zero (pow_ne_zero p hxK) (pow_ne_zero r hzK)
  have h1u : 1 - u = (y : K) ^ q / (z : K) ^ r := by
    dsimp only [u]
    have hzr : (z : K) ^ r ≠ 0 := pow_ne_zero r hzK
    field_simp
    linear_combination heqK.symm
  have hu1 : u ≠ 1 := by
    intro h1
    have h0 : (y : K) ^ q / (z : K) ^ r = 0 := by rw [← h1u, h1, sub_self]
    exact (div_ne_zero (pow_ne_zero q hyK) (pow_ne_zero r hzK)) h0
  let f1 : HeightOneSpectrum (𝓞 K) → ℝ := fun v => (1 / (p : ℝ)) * (((v.ord u)⁺ : ℤ) : ℝ)
  let f2 : HeightOneSpectrum (𝓞 K) → ℝ := fun v => (1 / (r : ℝ)) * (((-v.ord u)⁺ : ℤ) : ℝ)
  let f3 : HeightOneSpectrum (𝓞 K) → ℝ := fun v => (1 / (q : ℝ)) * (((v.ord (1 - u))⁺ : ℤ) : ℝ)
  have hf1_fin : Function.HasFiniteSupport f1 :=
    (((hasFiniteSupport_ord u).posPart).intCast).fun_comp (g := fun t : ℝ => (1 / (p : ℝ)) * t) (by simp)
  have hf2_fin : Function.HasFiniteSupport f2 :=
    ((((hasFiniteSupport_ord u).fun_neg).posPart).intCast).fun_comp (g := fun t : ℝ => (1 / (r : ℝ)) * t) (by simp)
  have hf3_fin : Function.HasFiniteSupport f3 :=
    (((hasFiniteSupport_ord (1 - u)).posPart).intCast).fun_comp (g := fun t : ℝ => (1 / (q : ℝ)) * t) (by simp)
  have hf_sum_fin : Function.HasFiniteSupport (fun v => f1 v + f2 v + f3 v) :=
    ((hf1_fin.union hf2_fin).union hf3_fin).subset fun v hv => by
      by_contra h
      simp only [Set.mem_union, not_or] at h
      exact hv (by simp [Function.notMem_support.mp h.1.1,
        Function.notMem_support.mp h.1.2, Function.notMem_support.mp h.2])
  have hrad_pa : logRadical u ≤ primeAverage (fun v => f1 v + f2 v + f3 v) := by
    refine logRadical_le_of_primeAverage hu0 hu1 (fun v => ?_) hf_sum_fin (fun v hv => ?_)
    · have h1 : 0 ≤ f1 v := mul_nonneg (by positivity) (by exact_mod_cast posPart_nonneg _)
      have h2 : 0 ≤ f2 v := mul_nonneg (by positivity) (by exact_mod_cast posPart_nonneg _)
      have h3 : 0 ≤ f3 v := mul_nonneg (by positivity) (by exact_mod_cast posPart_nonneg _)
      linarith
    · have h1_nn : 0 ≤ f1 v := mul_nonneg (by positivity) (by exact_mod_cast posPart_nonneg _)
      have h2_nn : 0 ≤ f2 v := mul_nonneg (by positivity) (by exact_mod_cast posPart_nonneg _)
      have h3_nn : 0 ≤ f3 v := mul_nonneg (by positivity) (by exact_mod_cast posPart_nonneg _)
      have hox_nn : 0 ≤ v.ord (x : K) := v.ord_algebraMap_nonneg x
      have hoy_nn : 0 ≤ v.ord (y : K) := v.ord_algebraMap_nonneg y
      have hoz_nn : 0 ≤ v.ord (z : K) := v.ord_algebraMap_nonneg z
      have hcop_v : v.ord (x : K) = 0 ∨ v.ord (y : K) = 0 ∨ v.ord (z : K) = 0 := by
        rcases hcop v with h | h | h
        · exact Or.inl ((v.ord_eq_zero_iff hxK).mpr h)
        · exact Or.inr (Or.inl ((v.ord_eq_zero_iff hyK).mpr h))
        · exact Or.inr (Or.inr ((v.ord_eq_zero_iff hzK).mpr h))
      -- At most one of `x, y, z` can have positive valuation order at `v`
      have hpz : (0 : ℤ) < (p : ℤ) := by omega
      have hqz : (0 : ℤ) < (q : ℤ) := by omega
      have hrz : (0 : ℤ) < (r : ℤ) := by omega
      have hxy_disj : v.ord (x : K) = 0 ∨ v.ord (y : K) = 0 := by
        by_contra h
        push Not at h
        have hxp : v.valuation K ((x : K) ^ p) < 1 := by
          rw [← h1_ord_pos_iff v (pow_ne_zero p hxK), h1_ord_pow]
          exact mul_pos hpz (by omega)
        have hyq : v.valuation K ((y : K) ^ q) < 1 := by
          rw [← h1_ord_pos_iff v (pow_ne_zero q hyK), h1_ord_pow]
          exact mul_pos hqz (by omega)
        have hzr : v.valuation K ((z : K) ^ r) < 1 := by
          rw [← heqK]
          exact lt_of_le_of_lt ((v.valuation K).map_add _ _) (max_lt hxp hyq)
        have hzr_pos : 0 < v.ord ((z : K) ^ r) :=
          (h1_ord_pos_iff v (pow_ne_zero r hzK)).mpr hzr
        rw [h1_ord_pow] at hzr_pos
        rcases hcop_v with hx0 | hy0 | hz0
        · exact h.1 hx0
        · exact h.2 hy0
        · rw [hz0, mul_zero] at hzr_pos; exact lt_irrefl 0 hzr_pos
      have hxz_disj : v.ord (x : K) = 0 ∨ v.ord (z : K) = 0 := by
        by_contra h
        push Not at h
        have hxp : v.valuation K ((x : K) ^ p) < 1 := by
          rw [← h1_ord_pos_iff v (pow_ne_zero p hxK), h1_ord_pow]
          exact mul_pos hpz (by omega)
        have hzr : v.valuation K ((z : K) ^ r) < 1 := by
          rw [← h1_ord_pos_iff v (pow_ne_zero r hzK), h1_ord_pow]
          exact mul_pos hrz (by omega)
        have hyq : v.valuation K ((y : K) ^ q) < 1 := by
          rw [show (y : K) ^ q = (z : K) ^ r + -((x : K) ^ p) by linear_combination heqK]
          refine lt_of_le_of_lt ((v.valuation K).map_add _ _) ?_
          rw [Valuation.map_neg]
          exact max_lt hzr hxp
        have hyq_pos : 0 < v.ord ((y : K) ^ q) :=
          (h1_ord_pos_iff v (pow_ne_zero q hyK)).mpr hyq
        rw [h1_ord_pow] at hyq_pos
        rcases hcop_v with hx0 | hy0 | hz0
        · exact h.1 hx0
        · rw [hy0, mul_zero] at hyq_pos; exact lt_irrefl 0 hyq_pos
        · exact h.2 hz0
      have hyz_disj : v.ord (y : K) = 0 ∨ v.ord (z : K) = 0 := by
        by_contra h
        push Not at h
        have hyq : v.valuation K ((y : K) ^ q) < 1 := by
          rw [← h1_ord_pos_iff v (pow_ne_zero q hyK), h1_ord_pow]
          exact mul_pos hqz (by omega)
        have hzr : v.valuation K ((z : K) ^ r) < 1 := by
          rw [← h1_ord_pos_iff v (pow_ne_zero r hzK), h1_ord_pow]
          exact mul_pos hrz (by omega)
        have hxp : v.valuation K ((x : K) ^ p) < 1 := by
          rw [show (x : K) ^ p = (z : K) ^ r + -((y : K) ^ q) by linear_combination heqK]
          refine lt_of_le_of_lt ((v.valuation K).map_add _ _) ?_
          rw [Valuation.map_neg]
          exact max_lt hzr hyq
        have hxp_pos : 0 < v.ord ((x : K) ^ p) :=
          (h1_ord_pos_iff v (pow_ne_zero p hxK)).mpr hxp
        rw [h1_ord_pow] at hxp_pos
        rcases hcop_v with hx0 | hy0 | hz0
        · rw [hx0, mul_zero] at hxp_pos; exact lt_irrefl 0 hxp_pos
        · exact h.1 hy0
        · exact h.2 hz0
      have hord_u : v.ord u = (p : ℤ) * v.ord (x : K) - (r : ℤ) * v.ord (z : K) := by
        dsimp only [u]
        rw [h1_ord_div v (pow_ne_zero p hxK) (pow_ne_zero r hzK), h1_ord_pow, h1_ord_pow]
      have hord_1u : v.ord (1 - u) = (q : ℤ) * v.ord (y : K) - (r : ℤ) * v.ord (z : K) := by
        rw [h1u, h1_ord_div v (pow_ne_zero q hyK) (pow_ne_zero r hzK), h1_ord_pow, h1_ord_pow]
      by_cases hxp : 0 < v.ord (x : K)
      · have hz0 : v.ord (z : K) = 0 := hxz_disj.resolve_left (ne_of_gt hxp)
        have hge : (p : ℤ) ≤ (v.ord u)⁺ := by
          rw [hord_u, hz0, mul_zero, sub_zero, posPart_def]
          exact le_max_of_le_left (by nlinarith)
        have hf1_ge : 1 ≤ f1 v := by
          dsimp only [f1]
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
          have hge_r : (p : ℝ) ≤ (((v.ord u)⁺ : ℤ) : ℝ) := by exact_mod_cast hge
          calc (1 : ℝ) = (1 / (p : ℝ)) * (p : ℝ) := by field_simp
            _ ≤ (1 / (p : ℝ)) * (((v.ord u)⁺ : ℤ) : ℝ) :=
              mul_le_mul_of_nonneg_left hge_r (by positivity)
        linarith
      · by_cases hzp : 0 < v.ord (z : K)
        · have hx0 : v.ord (x : K) = 0 := hxz_disj.resolve_right (ne_of_gt hzp)
          have hge : (r : ℤ) ≤ (-v.ord u)⁺ := by
            rw [hord_u, hx0, mul_zero, zero_sub, neg_neg, posPart_def]
            exact le_max_of_le_left (by nlinarith)
          have hf2_ge : 1 ≤ f2 v := by
            dsimp only [f2]
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
            have hge_r : (r : ℝ) ≤ (((-v.ord u)⁺ : ℤ) : ℝ) := by exact_mod_cast hge
            calc (1 : ℝ) = (1 / (r : ℝ)) * (r : ℝ) := by field_simp
              _ ≤ (1 / (r : ℝ)) * (((-v.ord u)⁺ : ℤ) : ℝ) :=
                mul_le_mul_of_nonneg_left hge_r (by positivity)
          linarith
        · by_cases hyp : 0 < v.ord (y : K)
          · have hz0 : v.ord (z : K) = 0 := hyz_disj.resolve_left (ne_of_gt hyp)
            have hge : (q : ℤ) ≤ (v.ord (1 - u))⁺ := by
              rw [hord_1u, hz0, mul_zero, sub_zero, posPart_def]
              exact le_max_of_le_left (by nlinarith)
            have hf3_ge : 1 ≤ f3 v := by
              dsimp only [f3]
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
              have hge_r : (q : ℝ) ≤ (((v.ord (1 - u))⁺ : ℤ) : ℝ) := by exact_mod_cast hge
              calc (1 : ℝ) = (1 / (q : ℝ)) * (q : ℝ) := by field_simp
                _ ≤ (1 / (q : ℝ)) * (((v.ord (1 - u))⁺ : ℤ) : ℝ) :=
                  mul_le_mul_of_nonneg_left hge_r (by positivity)
            linarith
          · have hx0 : v.ord (x : K) = 0 := by omega
            have hy0 : v.ord (y : K) = 0 := by omega
            have hz0 : v.ord (z : K) = 0 := by omega
            have hu_eq : v.valuation K u = 1 := (v.ord_eq_zero_iff hu0).mp (by simp [hord_u, hx0, hz0])
            have h1u_eq : v.valuation K (1 - u) = 1 :=
              (v.ord_eq_zero_iff (sub_ne_zero.mpr hu1.symm)).mp (by simp [hord_1u, hy0, hz0])
            have hum1_eq : v.valuation K (u - 1) = 1 := by
              rw [show u - 1 = -(1 - u) by ring, Valuation.map_neg, h1u_eq]
            rcases hv with h | h
            · exact absurd hu_eq h
            · exact absurd hum1_eq h
  have h12 : Function.HasFiniteSupport (fun v => f1 v + f2 v) :=
    (hf1_fin.union hf2_fin).subset fun v hv => by
      by_contra h; simp only [Set.mem_union, not_or] at h
      exact hv (by simp [Function.notMem_support.mp h.1, Function.notMem_support.mp h.2])
  have hpa_eq : primeAverage (fun v => f1 v + f2 v + f3 v) =
      (1 / (p : ℝ)) * primeAverage (fun v : HeightOneSpectrum (𝓞 K) => (((v.ord u)⁺ : ℤ) : ℝ)) +
      (1 / (r : ℝ)) * primeAverage (fun v : HeightOneSpectrum (𝓞 K) => (((-v.ord u)⁺ : ℤ) : ℝ)) +
      (1 / (q : ℝ)) * primeAverage (fun v : HeightOneSpectrum (𝓞 K) => (((v.ord (1 - u))⁺ : ℤ) : ℝ)) := by
    rw [primeAverage_add h12 hf3_fin, primeAverage_add hf1_fin hf2_fin]
    simp only [f1, f2, f3, primeAverage_const_mul]
  have h1 := primeAverage_posPart_ord_le u
  have h2 := primeAverage_posPart_neg_ord_le u
  have h3 := (primeAverage_posPart_ord_le (1 - u)).trans (absLogHeight₁_one_sub_le u)
  have hp_nn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hq_nn : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have hr_nn : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
  have hm1 := mul_le_mul_of_nonneg_left h1 hp_nn
  have hm2 := mul_le_mul_of_nonneg_left h2 hr_nn
  have hm3 := mul_le_mul_of_nonneg_left h3 hq_nn
  have hring : (1 / (p : ℝ)) * absLogHeight₁ u + (1 / (r : ℝ)) * absLogHeight₁ u +
      (1 / (q : ℝ)) * (absLogHeight₁ u + Real.log 2) =
      ((1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) * absLogHeight₁ u + Real.log 2 / (q : ℝ) := by
    ring
  linarith

/-- **Theorem 3 (Explicit All-Degrees Generalized Fermat Height Bound)** — unconditional. -/
theorem unconditional_explicit_all_degrees_gen_fermat_height :
    ExplicitAllDegreesGenFermatHeightStmt := by
  intro K _ _ p q r hp hq hr hlt x y z hx hy hz hcop heq
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx
  have hyK : (y : K) ≠ 0 := by exact_mod_cast hy
  have hzK : (z : K) ≠ 0 := by exact_mod_cast hz
  have heqK : (x : K) ^ p + (y : K) ^ q = (z : K) ^ r := by exact_mod_cast heq
  set u : K := (x : K) ^ p / (z : K) ^ r
  have hu0 : u ≠ 0 := div_ne_zero (pow_ne_zero p hxK) (pow_ne_zero r hzK)
  have hu1 : u ≠ 1 := by
    intro h1
    have hzr : (z : K) ^ r ≠ 0 := pow_ne_zero r hzK
    have hxz : (x : K) ^ p = (z : K) ^ r := (div_eq_one_iff_eq hzr).mp h1
    have hy0 : (y : K) ^ q = 0 := by linear_combination heqK - hxz
    exact pow_ne_zero q hyK hy0
  have habc := Theorems.abc_numberField_all_degrees 83 hu0 hu1
  have hrad := gen_fermat_radical_bound hp hq hr hx hy hz hcop heq
  have h4142 := inv_sum_le_41_42 hp hq hr hlt
  have hhu_nn : 0 ≤ absLogHeight₁ u := absLogHeight₁_nonneg u
  have hrad_le : logRadical u ≤ (41 / 42 : ℝ) * absLogHeight₁ u + Real.log 2 / (q : ℝ) := by
    have := mul_le_mul_of_nonneg_right h4142 hhu_nn
    linarith
  rw [log_rootDiscr_eq] at habc
  rw [show (1 : ℝ) + 1 / ((83 : ℕ) + 1 : ℝ) = 85 / 84 by norm_num,
    show 18 * 83 + 40 = 1534 by norm_num,
    show 12 * 83 + 89 = 1085 by norm_num,
    show 6 * 83 + 31 = 529 by norm_num] at habc
  generalize (2 : ℝ) ^ 1534 * (Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ)) = Dterm at habc ⊢
  generalize (2 : ℝ) ^ (2 ^ 1085) * (1 + Real.log (finrank ℚ K : ℝ)) ^ (2 ^ 529) = Eterm at habc ⊢
  linarith only [habc, hrad_le, hhu_nn]

/-! ### 4. Theorem 5 (Exponential Discriminant Growth for Fermat) & Theorems 4a, 4b -/

private lemma norm_eq_one_of_isRootOfUnity_complex {w : ℂ} (hw : IsRootOfUnity w) : ‖w‖ = 1 := by
  obtain ⟨m, hm, hwm⟩ := hw
  have hpow : ‖w‖ ^ m = 1 := by rw [← norm_pow, hwm, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖w‖ ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (norm_nonneg w) (by omega)
    rw [one_pow] at this; linarith
  · have : (1 : ℝ) ^ m < ‖w‖ ^ m := pow_lt_pow_left₀ hgt zero_le_one (by omega)
    rw [one_pow] at this; linarith

private lemma sixth_root_of_unit_sum {K : Type*} [Field K] [NumberField K] {u : K}
    (hu : IsRootOfUnity u) (h1u : IsRootOfUnity (1 - u)) : u ^ 2 - u + 1 = 0 := by
  let v₀ : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  let φ : K →+* ℂ := v₀.embedding
  set w : ℂ := φ u
  have hw_rou : IsRootOfUnity w := by
    obtain ⟨m, hm, h⟩ := hu
    exact ⟨m, hm, by rw [← map_pow, h, map_one]⟩
  have h1w_rou : IsRootOfUnity (1 - w) := by
    obtain ⟨m, hm, h⟩ := h1u
    refine ⟨m, hm, ?_⟩
    have h1 : 1 - w = φ (1 - u) := by simp [w]
    rw [h1, ← map_pow, h, map_one]
  have hw1 : ‖w‖ = 1 := norm_eq_one_of_isRootOfUnity_complex hw_rou
  have h1w1 : ‖1 - w‖ = 1 := norm_eq_one_of_isRootOfUnity_complex h1w_rou
  have hnsq1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw1, one_pow]
  have hnsq2 : Complex.normSq (1 - w) = 1 := by rw [Complex.normSq_eq_norm_sq, h1w1, one_pow]
  rw [Complex.normSq_apply] at hnsq1 hnsq2
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hnsq2
  have hre : w.re = 1 / 2 := by nlinarith
  have him : w.im * w.im = 3 / 4 := by nlinarith
  have hw_eq : w ^ 2 - w + 1 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      nlinarith
    · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      nlinarith
  have hmap : φ (u ^ 2 - u + 1) = 0 := by
    simpa [w] using hw_eq
  exact (map_eq_zero_iff φ φ.injective).mp hmap

private lemma exp_discr_fermat_one_side {d : ℕ} (_hd : 1 ≤ d) {η : ℝ} (hη : 0 < η)
    {K : Type} [Field K] [NumberField K] (hdeg : finrank ℚ K ≤ d)
    {n : ℕ} (hn : 4 ≤ n) {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (heq : x ^ n + y ^ n = z ^ n) (hheight : η ≤ absLogHeight₁ (x / z)) :
    let C_d : ℝ := (2 : ℝ) ^ (2 ^ ((d + 3).factorial ^ 160 * 81))
    Real.exp (-(Real.log 2 + (8 / 9 : ℝ) * C_d)) * Real.exp (((5 / 36 : ℝ) * η) * (n : ℝ)) ≤
      |(discr K : ℝ)| := by
  intro C_d
  set a : K := x / z
  set b : K := y / z
  set u : K := a ^ n
  have ha : a ≠ 0 := div_ne_zero hx hz
  have hb : b ≠ 0 := div_ne_zero hy hz
  have hsum : a ^ n + b ^ n = 1 := by
    dsimp only [a, b]
    rw [div_pow, div_pow, ← add_div, heq, div_self (pow_ne_zero n hz)]
  have hu0 : u ≠ 0 := pow_ne_zero n ha
  have hu1 : u ≠ 1 := by
    intro h1
    have : b ^ n = 0 := by linear_combination hsum - h1
    exact pow_ne_zero n hb this
  have habc := Theorems.abc_numberField_explicit 7 hu0 hu1
  have hrad := fermat_radical_bound (by omega : 1 ≤ n) hx hy hz heq
  rw [absLogHeight₁_pow, log_rootDiscr_eq] at habc
  have hCd_mono : (2 : ℝ) ^ (2 ^ ((finrank ℚ K + 3).factorial ^ 160 * (7 + 2) ^ 2)) ≤ C_d := by
    dsimp only [C_d]
    have hfac : (finrank ℚ K + 3).factorial ≤ (d + 3).factorial :=
      Nat.factorial_le (Nat.add_le_add_right hdeg 3)
    have hpow1 : (finrank ℚ K + 3).factorial ^ 160 * (7 + 2) ^ 2 ≤
        (d + 3).factorial ^ 160 * 81 := by
      have h1 := Nat.pow_le_pow_left hfac 160
      rw [show (7 + 2) ^ 2 = 81 by norm_num]
      exact Nat.mul_le_mul_right 81 h1
    have hpow2 : 2 ^ ((finrank ℚ K + 3).factorial ^ 160 * (7 + 2) ^ 2) ≤
        2 ^ ((d + 3).factorial ^ 160 * 81) := Nat.pow_le_pow_right (by omega) hpow1
    exact pow_le_pow_right₀ (by norm_num) hpow2
  have hlogD_nn : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg one_le_abs_discr
  have hfin_ge1 : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hdivD_le : Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ) ≤ Real.log |(discr K : ℝ)| :=
    div_le_self hlogD_nn hfin_ge1
  have hlog2_div : Real.log 2 / (n : ℝ) ≤ Real.log 2 :=
    div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast (by omega : 1 ≤ n))
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgap_ge : (5 / 32 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 27 / 8 := by linarith
  have hgap_η : (5 / 32 : ℝ) * (n : ℝ) * η ≤ ((n : ℝ) - 27 / 8) * absLogHeight₁ a := by
    have h1 : (5 / 32 : ℝ) * (n : ℝ) * η ≤ ((n : ℝ) - 27 / 8) * η :=
      mul_le_mul_of_nonneg_right hgap_ge hη.le
    have h2 : ((n : ℝ) - 27 / 8) * η ≤ ((n : ℝ) - 27 / 8) * absLogHeight₁ a :=
      mul_le_mul_of_nonneg_left hheight (by linarith)
    exact h1.trans h2
  have habc' : (n : ℝ) * absLogHeight₁ a ≤
      (9 / 8 : ℝ) * (logRadical u + Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ)) + C_d := by
    rw [show (1 : ℝ) + 1 / ((7 : ℕ) + 1 : ℝ) = 9 / 8 by norm_num] at habc
    exact habc.trans (add_le_add le_rfl hCd_mono)
  generalize C_d = Cconst at habc' ⊢
  have hmain : ((n : ℝ) - 27 / 8) * absLogHeight₁ a ≤
      (9 / 8 : ℝ) * Real.log 2 + (9 / 8 : ℝ) * Real.log |(discr K : ℝ)| + Cconst := by
    linarith only [habc', hrad, hdivD_le, hlog2_div]
  have hlog_ineq : -(Real.log 2 + (8 / 9 : ℝ) * Cconst) + ((5 / 36 : ℝ) * η) * (n : ℝ) ≤
      Real.log |(discr K : ℝ)| := by linarith only [hmain, hgap_η]
  have hdiscr_pos : (0 : ℝ) < |(discr K : ℝ)| := lt_of_lt_of_le zero_lt_one one_le_abs_discr
  calc Real.exp (-(Real.log 2 + (8 / 9 : ℝ) * Cconst)) * Real.exp (((5 / 36 : ℝ) * η) * (n : ℝ))
      = Real.exp (-(Real.log 2 + (8 / 9 : ℝ) * Cconst) + ((5 / 36 : ℝ) * η) * (n : ℝ)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (Real.log |(discr K : ℝ)|) := Real.exp_le_exp.mpr hlog_ineq
    _ = |(discr K : ℝ)| := Real.exp_log hdiscr_pos

/-- **Theorem 5 (Exponential Discriminant Growth for Fermat Solvability)** — unconditional. -/
theorem unconditional_exponential_discriminant_growth_fermat :
    ExponentialDiscriminantGrowthFermatStmt := by
  intro d hd
  obtain ⟨η, hη, hgap⟩ := unconditional_uniform_bounded_degree_height_gap d hd
  let C_d : ℝ := (2 : ℝ) ^ (2 ^ ((d + 3).factorial ^ 160 * 81))
  let c₁ : ℝ := Real.exp (-(Real.log 2 + (8 / 9 : ℝ) * C_d))
  let c₂ : ℝ := (5 / 36 : ℝ) * η
  refine ⟨c₁, c₂, Real.exp_pos _, by positivity, fun K _ _ hdeg n hn x y z hx hy hz heq hnot6 => ?_⟩
  by_cases hrx : IsRootOfUnity (x / z)
  · by_cases hry : IsRootOfUnity (y / z)
    · exfalso
      apply hnot6
      have hru : IsRootOfUnity ((x / z) ^ n) := by
        obtain ⟨m, hm, h⟩ := hrx
        exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩
      have hr1u : IsRootOfUnity (1 - (x / z) ^ n) := by
        have h1u : 1 - (x / z) ^ n = (y / z) ^ n := by
          rw [div_pow, div_pow]
          have hzr : z ^ n ≠ 0 := pow_ne_zero n hz
          field_simp
          linear_combination heq.symm
        rw [h1u]
        obtain ⟨m, hm, h⟩ := hry
        exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩
      exact sixth_root_of_unit_sum hru hr1u
    · have hy_h : η ≤ absLogHeight₁ (y / z) := hgap K hdeg (y / z) (div_ne_zero hy hz) hry
      exact exp_discr_fermat_one_side hd hη hdeg hn hy hx hz (by rw [add_comm]; exact heq) hy_h
  · have hx_h : η ≤ absLogHeight₁ (x / z) := hgap K hdeg (x / z) (div_ne_zero hx hz) hrx
    exact exp_discr_fermat_one_side hd hη hdeg hn hx hy hz heq hx_h

/-- **Theorem 4a (Uniform Bounded-Degree Asymptotic Fermat Theorem)** — unconditional. -/
theorem unconditional_uniform_bounded_degree_asymptotic_fermat :
    UniformBoundedDegreeAsymptoticFermatStmt := by
  intro d hd D
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ := unconditional_exponential_discriminant_growth_fermat d hd
  let N : ℕ := max 4 (Nat.ceil (Real.log ((max 1 D) / c₁) / c₂) + 1)
  refine ⟨N, fun K _ _ hdeg hdiscr n hn x y z hx hy hz heq => ?_⟩
  by_contra hnot6
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hexp := hbound K hdeg n hn4 x y z hx hy hz heq hnot6
  have hD_pos : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left 1 D)
  have hlt_n : Real.log ((max 1 D) / c₁) / c₂ < (n : ℝ) := by
    have h1 : Nat.ceil (Real.log ((max 1 D) / c₁) / c₂) + 1 ≤ n := (le_max_right _ _).trans hn
    have h2 : Real.log ((max 1 D) / c₁) / c₂ ≤ (Nat.ceil (Real.log ((max 1 D) / c₁) / c₂) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil (Real.log ((max 1 D) / c₁) / c₂) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hlt_mul : Real.log ((max 1 D) / c₁) < c₂ * (n : ℝ) := by
    have := (div_lt_iff₀ hc₂).mp hlt_n
    linarith
  have hgt_D : max 1 D < c₁ * Real.exp (c₂ * (n : ℝ)) := by
    have h1 : (max 1 D) / c₁ < Real.exp (c₂ * (n : ℝ)) := by
      rw [← Real.exp_log (div_pos hD_pos hc₁)]
      exact Real.exp_lt_exp.mpr hlt_mul
    have := (div_lt_iff₀ hc₁).mp h1
    linarith
  have hD_le : D ≤ max 1 D := le_max_right 1 D
  linarith

/-- **Theorem 4b (Uniform Bounded-Degree Asymptotic Fermat for fields without primitive 6th roots)**
— unconditional. -/
theorem unconditional_uniform_bounded_degree_asymptotic_fermat_no_sixth :
    UniformBoundedDegreeAsymptoticFermatNoSixthStmt := by
  intro d hd D
  obtain ⟨N, hN⟩ := unconditional_uniform_bounded_degree_asymptotic_fermat d hd D
  exact ⟨N, fun K _ _ hdeg hdiscr hno6 n hn x y z hx hy hz heq =>
    hno6 ((x / z) ^ n) (hN K hdeg hdiscr n hn x y z hx hy hz heq)⟩

/-! ### 5. Theorem 6: Explicit All-Degrees `S`-Unit Equation Height Bound -/

/-- **Theorem 6 (Explicit All-Degrees `S`-Unit Equation Height Bound)** — unconditional. -/
theorem unconditional_explicit_all_degrees_sunit_height : ExplicitAllDegreesSUnitHeightStmt := by
  intro K _ _ S m u v hu hv huv hS
  have hu1 : u ≠ 1 := by
    intro h1
    have : v = 0 := by linear_combination huv - h1
    exact hv this
  have h1u : 1 - u = v := by linear_combination -huv
  have hS' : ∀ w ∉ S, w.valuation K u = 1 ∧ w.valuation K (1 - u) = 1 := fun w hw => by
    rw [h1u]; exact hS w hw
  have habc := Theorems.abc_numberField_all_degrees m hu hu1
  have hrad := logRadical_le_sum_finset hu hu1 hS'
  rw [log_rootDiscr_eq] at habc
  have hcoeff_nn : (0 : ℝ) ≤ 1 + 1 / ((m : ℝ) + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hrad hcoeff_nn
  generalize (2 : ℝ) ^ (18 * m + 40) * (Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ)) = Dterm at habc ⊢
  generalize (2 : ℝ) ^ (2 ^ (12 * m + 89)) * (1 + Real.log (finrank ℚ K : ℝ)) ^ (2 ^ (6 * m + 31)) = Eterm at habc ⊢
  linarith only [habc, hmul]

/-! ### 6. Theorem 7: Exponential Discriminant Growth for Integral Catalan–Pillai Solutions -/

private lemma inv_sum_two_le_five_sixths {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hlt : p + q < p * q) :
    (1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) ≤ 5 / 6 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hq3 : 3 ≤ q := by nlinarith
    have hq_le : (1 : ℝ) / (q : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq3)
    linarith
  · have hp3 : 3 ≤ p := by omega
    have hp_le : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3)
    have hq_le : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
    linarith

private lemma catalan_radical_bound {K : Type*} [Field K] [NumberField K]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) (heq : x ^ p - y ^ q = 1) :
    logRadical ((x : K) ^ p) ≤
      ((1 : ℝ) / (p : ℝ) + 1 / (q : ℝ)) * absLogHeight₁ ((x : K) ^ p) + Real.log 2 / (q : ℝ) := by
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx
  have hyK : (y : K) ≠ 0 := by exact_mod_cast hy
  have heqK : (x : K) ^ p - (y : K) ^ q = 1 := by exact_mod_cast heq
  set u : K := (x : K) ^ p
  have hu0 : u ≠ 0 := pow_ne_zero p hxK
  have hum1 : u - 1 = (y : K) ^ q := by linear_combination heqK
  have hu1 : u ≠ 1 := by
    intro h1
    have : (y : K) ^ q = 0 := by rw [← hum1, h1, sub_self]
    exact pow_ne_zero q hyK this
  let f1 : HeightOneSpectrum (𝓞 K) → ℝ := fun v => (((v.ord (x : K))⁺ : ℤ) : ℝ)
  let f2 : HeightOneSpectrum (𝓞 K) → ℝ := fun v => (((v.ord (y : K))⁺ : ℤ) : ℝ)
  have hf1_fin : Function.HasFiniteSupport f1 := ((hasFiniteSupport_ord (x : K)).posPart).intCast
  have hf2_fin : Function.HasFiniteSupport f2 := ((hasFiniteSupport_ord (y : K)).posPart).intCast
  have hf_sum_fin : Function.HasFiniteSupport (fun v => f1 v + f2 v) :=
    (hf1_fin.union hf2_fin).subset fun v hv => by
      by_contra h; simp only [Set.mem_union, not_or] at h
      exact hv (by simp [Function.notMem_support.mp h.1, Function.notMem_support.mp h.2])
  have hrad_pa : logRadical u ≤ primeAverage (fun v => f1 v + f2 v) := by
    refine logRadical_le_of_primeAverage hu0 hu1 (fun v => ?_) hf_sum_fin (fun v hv => ?_)
    · have h1 : 0 ≤ f1 v := by dsimp only [f1]; exact_mod_cast posPart_nonneg (v.ord (x : K))
      have h2 : 0 ≤ f2 v := by dsimp only [f2]; exact_mod_cast posPart_nonneg (v.ord (y : K))
      linarith
    · have h1_nn : 0 ≤ f1 v := by dsimp only [f1]; exact_mod_cast posPart_nonneg (v.ord (x : K))
      have h2_nn : 0 ≤ f2 v := by dsimp only [f2]; exact_mod_cast posPart_nonneg (v.ord (y : K))
      have hox_nn : 0 ≤ v.ord (x : K) := v.ord_algebraMap_nonneg x
      have hoy_nn : 0 ≤ v.ord (y : K) := v.ord_algebraMap_nonneg y
      by_cases hxp : 0 < v.ord (x : K)
      · have hge : (1 : ℝ) ≤ f1 v := by
          have : (1 : ℤ) ≤ (v.ord (x : K))⁺ := by
            rw [posPart_def]; exact le_max_of_le_left (by omega)
          dsimp only [f1]; exact_mod_cast this
        linarith
      · by_cases hyp : 0 < v.ord (y : K)
        · have hge : (1 : ℝ) ≤ f2 v := by
            have : (1 : ℤ) ≤ (v.ord (y : K))⁺ := by
              rw [posPart_def]; exact le_max_of_le_left (by omega)
            dsimp only [f2]; exact_mod_cast this
          linarith
        · have hx0 : v.ord (x : K) = 0 := by omega
          have hy0 : v.ord (y : K) = 0 := by omega
          have hu_eq : v.valuation K u = 1 :=
            (v.ord_eq_zero_iff hu0).mp (by simp [u, hx0])
          have hum1_eq : v.valuation K (u - 1) = 1 :=
            (v.ord_eq_zero_iff (sub_ne_zero.mpr hu1)).mp (by simp [hum1, hy0])
          rcases hv with h | h
          · exact absurd hu_eq h
          · exact absurd hum1_eq h
  have hpa_le : primeAverage (fun v => f1 v + f2 v) ≤
      absLogHeight₁ (x : K) + absLogHeight₁ (y : K) := by
    rw [primeAverage_add hf1_fin hf2_fin]
    exact add_le_add (primeAverage_posPart_ord_le (x : K)) (primeAverage_posPart_ord_le (y : K))
  have hx_eq : absLogHeight₁ (x : K) = (1 / (p : ℝ)) * absLogHeight₁ u := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    rw [show u = (x : K) ^ p from rfl, absLogHeight₁_pow]
    field_simp
  have hy_le : absLogHeight₁ (y : K) ≤ (1 / (q : ℝ)) * absLogHeight₁ u + Real.log 2 / (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 : (q : ℝ) * absLogHeight₁ (y : K) ≤ absLogHeight₁ u + Real.log 2 := by
      calc (q : ℝ) * absLogHeight₁ (y : K)
          = absLogHeight₁ ((y : K) ^ q) := (absLogHeight₁_pow (y : K) q).symm
        _ = absLogHeight₁ (u - 1) := by rw [hum1]
        _ ≤ absLogHeight₁ u + Real.log 2 := absLogHeight₁_sub_one_le u
    have h2 := (le_div_iff₀ hq_pos).mpr (by linarith : absLogHeight₁ (y : K) * (q : ℝ) ≤ absLogHeight₁ u + Real.log 2)
    have h3 : (absLogHeight₁ u + Real.log 2) / (q : ℝ) =
        (1 / (q : ℝ)) * absLogHeight₁ u + Real.log 2 / (q : ℝ) := by ring
    linarith
  linarith

/-- **Theorem 7 (Exponential Discriminant Growth for Integral Catalan–Pillai Solutions)**
— unconditional. -/
theorem unconditional_exponential_discriminant_growth_catalan :
    ExponentialDiscriminantGrowthCatalanStmt := by
  intro d hd
  obtain ⟨η, hη, hgap⟩ := unconditional_uniform_bounded_degree_height_gap d hd
  let C_d : ℝ := (2 : ℝ) ^ (2 ^ ((d + 3).factorial ^ 160 * 169))
  let c₁ : ℝ := Real.exp (-(Real.log 2 + (7 / 78 : ℝ) * Real.log 2 + (12 / 13 : ℝ) * C_d))
  let c₂ : ℝ := (7 / 78 : ℝ) * η
  refine ⟨c₁, c₂, Real.exp_pos _, by positivity,
    fun K _ _ hdeg p q hp hq hlt x y hx hy hrx hry heq => ?_⟩
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx
  have hyK : (y : K) ≠ 0 := by exact_mod_cast hy
  have heqK : (x : K) ^ p - (y : K) ^ q = 1 := by exact_mod_cast heq
  set u : K := (x : K) ^ p
  have hu0 : u ≠ 0 := pow_ne_zero p hxK
  have hum1 : u - 1 = (y : K) ^ q := by linear_combination heqK
  have hu1 : u ≠ 1 := by
    intro h1
    have : (y : K) ^ q = 0 := by rw [← hum1, h1, sub_self]
    exact pow_ne_zero q hyK this
  have habc := Theorems.abc_numberField_explicit 11 hu0 hu1
  have hrad := catalan_radical_bound (by omega : 1 ≤ p) (by omega : 1 ≤ q) hx hy heq
  have h56 := inv_sum_two_le_five_sixths hp hq hlt
  have hhu_nn : 0 ≤ absLogHeight₁ u := absLogHeight₁_nonneg u
  have hrad_le : logRadical u ≤ (5 / 6 : ℝ) * absLogHeight₁ u + Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right h56 hhu_nn
    have h2 : Real.log 2 / (q : ℝ) ≤ Real.log 2 :=
      div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast (by omega : 1 ≤ q))
    linarith
  have hCd_mono : (2 : ℝ) ^ (2 ^ ((finrank ℚ K + 3).factorial ^ 160 * (11 + 2) ^ 2)) ≤ C_d := by
    dsimp only [C_d]
    have hfac : (finrank ℚ K + 3).factorial ≤ (d + 3).factorial :=
      Nat.factorial_le (Nat.add_le_add_right hdeg 3)
    have hpow1 : (finrank ℚ K + 3).factorial ^ 160 * (11 + 2) ^ 2 ≤
        (d + 3).factorial ^ 160 * 169 := by
      have h1 := Nat.pow_le_pow_left hfac 160
      rw [show (11 + 2) ^ 2 = 169 by norm_num]
      exact Nat.mul_le_mul_right 169 h1
    have hpow2 : 2 ^ ((finrank ℚ K + 3).factorial ^ 160 * (11 + 2) ^ 2) ≤
        2 ^ ((d + 3).factorial ^ 160 * 169) := Nat.pow_le_pow_right (by omega) hpow1
    exact pow_le_pow_right₀ (by norm_num) hpow2
  have hlogD_nn : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg one_le_abs_discr
  have hfin_ge1 : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hdivD_le : Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ) ≤ Real.log |(discr K : ℝ)| :=
    div_le_self hlogD_nn hfin_ge1
  rw [log_rootDiscr_eq] at habc
  have habc' : absLogHeight₁ u ≤
      (13 / 12 : ℝ) * (logRadical u + Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ)) + C_d := by
    rw [show (1 : ℝ) + 1 / ((11 : ℕ) + 1 : ℝ) = 13 / 12 by norm_num] at habc
    exact habc.trans (add_le_add le_rfl hCd_mono)
  have hlog_ineq : -(Real.log 2 + (7 / 78 : ℝ) * Real.log 2 + (12 / 13 : ℝ) * C_d) +
      ((7 / 78 : ℝ) * η) * ((max p q : ℕ) : ℝ) ≤ Real.log |(discr K : ℝ)| := by
    have hx_h : η ≤ absLogHeight₁ (x : K) := hgap K hdeg (x : K) hxK hrx
    have hy_h : η ≤ absLogHeight₁ (y : K) := hgap K hdeg (y : K) hyK hry
    have hhu_lb_p : (p : ℝ) * η - Real.log 2 ≤ absLogHeight₁ u := by
      have h1 : (p : ℝ) * η ≤ (p : ℝ) * absLogHeight₁ (x : K) :=
        mul_le_mul_of_nonneg_left hx_h (Nat.cast_nonneg p)
      have h2 : (p : ℝ) * absLogHeight₁ (x : K) = absLogHeight₁ u := (absLogHeight₁_pow (x : K) p).symm
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith only [h1, h2, hlog2]
    have hhu_lb_q : (q : ℝ) * η - Real.log 2 ≤ absLogHeight₁ u := by
      have h1 : (q : ℝ) * η ≤ (q : ℝ) * absLogHeight₁ (y : K) :=
        mul_le_mul_of_nonneg_left hy_h (Nat.cast_nonneg q)
      have h2 : (q : ℝ) * absLogHeight₁ (y : K) = absLogHeight₁ (u - 1) := by
        rw [hum1, absLogHeight₁_pow]
      have h3 := absLogHeight₁_sub_one_le u
      linarith only [h1, h2, h3]
    have hhu_lb : ((max p q : ℕ) : ℝ) * η - Real.log 2 ≤ absLogHeight₁ u := by
      rcases le_total p q with hpq | hqp
      · rw [max_eq_right hpq]; exact hhu_lb_q
      · rw [max_eq_left hqp]; exact hhu_lb_p
    generalize C_d = Cconst at habc' ⊢
    linarith only [habc', hrad_le, hdivD_le, hhu_lb]
  have hdiscr_pos : (0 : ℝ) < |(discr K : ℝ)| := lt_of_lt_of_le zero_lt_one one_le_abs_discr
  calc c₁ * Real.exp (c₂ * ((max p q : ℕ) : ℝ))
      = Real.exp (-(Real.log 2 + (7 / 78 : ℝ) * Real.log 2 + (12 / 13 : ℝ) * C_d) +
          ((7 / 78 : ℝ) * η) * ((max p q : ℕ) : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (Real.log |(discr K : ℝ)|) := Real.exp_le_exp.mpr hlog_ineq
    _ = |(discr K : ℝ)| := Real.exp_log hdiscr_pos

end M13
