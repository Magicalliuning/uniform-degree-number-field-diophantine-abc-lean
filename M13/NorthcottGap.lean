import Mathlib
import Lib.Height.Absolute
import M13.Statement

/-!
# Uniform Bounded-Degree Northcott–Lehmer Height Gap (`M13.NorthcottGap`)

Proves `M13.unconditional_uniform_bounded_degree_height_gap`: for every degree bound `d ≥ 1`,
there exists a single uniform constant `η > 0` (independent of the number field `K`) such that
every nonzero non-root-of-unity `α ∈ K` with `[K : ℚ] ≤ d` satisfies `η ≤ absLogHeight₁ α`.

This is proved purely via Mathlib's `NumberField.exists_nat_le_mulHeight₁`, complex embeddings,
Vieta coefficient bounds on `minpoly ℤ (n * α)`, finiteness of bounded integer polynomials of
degree `≤ d`, invariance `absLogHeight₁_map`, and Kronecker's theorem.
-/

open scoped BigOperators NumberField
open Height Module NumberField Polynomial Real

noncomputable section

namespace M13

/-- **Kronecker's theorem**: a nonzero element `α` of a number field with `absLogHeight₁ α = 0`
is a root of unity. -/
theorem kronecker_zero_height {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : α ≠ 0) (h0 : absLogHeight₁ α = 0) : IsRootOfUnity α := by
  have hfin : {x : K | logHeight₁ x ≤ 0}.Finite := finite_setOfPred_logHeight₁_le K 0
  have hrange : (Set.range fun k : ℕ => α ^ k).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨k, rfl⟩
    change logHeight₁ (α ^ k) ≤ 0
    have hd : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have h1 : absLogHeight₁ (α ^ k) = 0 := by rw [absLogHeight₁_pow, h0, mul_zero]
    have h2 : logHeight₁ (α ^ k) = (finrank ℚ K : ℝ) * absLogHeight₁ (α ^ k) := by
      rw [absLogHeight₁_eq_logHeight₁_div_finrank]; field_simp
    rw [h2, h1, mul_zero]
  have hnotinj : ¬ Function.Injective (fun k : ℕ => α ^ k) :=
    fun hinj => Set.infinite_range_of_injective hinj hrange
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    have hmul : α ^ i * α ^ (j - i) = α ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]; exact hij_eq.symm
    exact mul_left_cancel₀ (pow_ne_zero i hα) hmul
  · refine ⟨i - j, by omega, ?_⟩
    have hmul : α ^ j * α ^ (i - j) = α ^ j * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]; exact hij_eq
    exact mul_left_cancel₀ (pow_ne_zero j hα) hmul

private lemma norm_embedding_le_exp_of_absLogHeight₁_le {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hd : finrank ℚ K ≤ d) {α : K} {B : ℝ} (hB : 0 ≤ B) (hα : absLogHeight₁ α ≤ B)
    (φ : K →+* ℂ) : ‖φ α‖ ≤ Real.exp ((d : ℝ) * B) := by
  have heq := absLogHeight₁_eq_embeddings_add_primeAverage α
  have hprime_nn : 0 ≤ primeAverage (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      (((-v.ord α)⁺ : ℤ) : ℝ)) := by
    unfold primeAverage
    refine div_nonneg (finsum_nonneg fun v => ?_) (Nat.cast_nonneg _)
    exact mul_nonneg (by dsimp only; exact_mod_cast posPart_nonneg (-v.ord α)) v.logNorm_pos.le
  have hd_pos : (0 : ℝ) < (finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hsum_le : ∑ σ : K →+* ℂ, log⁺ ‖σ α‖ ≤ (finrank ℚ K : ℝ) * B := by
    have hdiv : (∑ σ : K →+* ℂ, log⁺ ‖σ α‖) / (finrank ℚ K : ℝ) ≤ B := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hd_pos).mp hdiv
  have hterm_le : log⁺ ‖φ α‖ ≤ ∑ σ : K →+* ℂ, log⁺ ‖σ α‖ :=
    Finset.single_le_sum (fun σ _ => posLog_nonneg) (Finset.mem_univ φ)
  have hd_r : (finrank ℚ K : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hposlog_le : log⁺ ‖φ α‖ ≤ (d : ℝ) * B :=
    hterm_le.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hd_r hB))
  by_cases h0 : ‖φ α‖ = 0
  · rw [h0]; exact (Real.exp_pos _).le
  · have hpos : 0 < ‖φ α‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hlog_le : Real.log ‖φ α‖ ≤ (d : ℝ) * B := (le_max_right 0 _).trans hposlog_le
    calc ‖φ α‖ = Real.exp (Real.log ‖φ α‖) := (Real.exp_log hpos).symm
      _ ≤ Real.exp ((d : ℝ) * B) := Real.exp_le_exp.mpr hlog_le

private lemma norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ r ∈ s, ‖r‖ ≤ R) (j : ℕ) :
    ‖((s.map fun r => Polynomial.X - Polynomial.C r).prod).coeff j‖ ≤ (1 + R) ^ s.card := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Polynomial.coeff_one, hj]
  | cons r t ih =>
    have hr : ‖r‖ ≤ R := hs r (Multiset.mem_cons_self r t)
    have ht : ∀ z ∈ t, ‖z‖ ≤ R := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have iht : ∀ k, ‖((t.map fun z => Polynomial.X - Polynomial.C z).prod).coeff k‖ ≤ (1 + R) ^ t.card :=
      ih ht
    have hcard : (r ::ₘ t).card = t.card + 1 := Multiset.card_cons r t
    rw [Multiset.map_cons, Multiset.prod_cons, hcard, pow_succ']
    generalize (t.map fun z => Polynomial.X - Polynomial.C z).prod = Q at iht ⊢
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have h1 : ‖(Polynomial.X * Q).coeff j‖ ≤ (1 + R) ^ t.card := by
      cases j with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, norm_zero]
        exact pow_nonneg (by linarith) _
      | succ k =>
        rw [Polynomial.coeff_X_mul]
        exact iht k
    have h2 : ‖r * Q.coeff j‖ ≤ R * (1 + R) ^ t.card := by
      rw [norm_mul]
      exact mul_le_mul hr (iht j) (norm_nonneg _) hR
    have htri := norm_sub_le ((Polynomial.X * Q).coeff j) (r * Q.coeff j)
    linarith

private lemma finite_bounded_int_polys (d B : ℕ) :
    {P : Polynomial ℤ | P.natDegree ≤ d ∧ ∀ j, (P.coeff j).natAbs ≤ B}.Finite := by
  let S : Set (Fin (d + 1) → ℤ) := Set.univ.pi fun _ => Set.Icc (-(B : ℤ)) (B : ℤ)
  have hS : S.Finite := Set.Finite.pi fun _ => Set.finite_Icc (-(B : ℤ)) (B : ℤ)
  refine Set.Finite.of_finite_image (f := fun P : Polynomial ℤ => fun i : Fin (d + 1) => P.coeff i.1) ?_ ?_
  · refine hS.subset ?_
    rintro _ ⟨P, ⟨_, hcoeff⟩, rfl⟩ i _
    have hi := hcoeff i.1
    dsimp only
    exact ⟨by omega, by omega⟩
  · intro P hP Q hQ hEq
    ext j
    by_cases hj : j ≤ d
    · exact congrFun hEq ⟨j, Nat.lt_succ_of_le hj⟩
    · have hPj : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 (by omega))
      have hQj : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ.1 (by omega))
      rw [hPj, hQj]

/-- **Theorem 1 (Uniform Bounded-Degree Northcott–Lehmer Height Gap)** — unconditional. -/
theorem unconditional_uniform_bounded_degree_height_gap : UniformBoundedDegreeHeightGapStmt := by
  intro d hd
  let N_d : ℕ := Nat.ceil (Real.exp (d : ℝ))
  let B_d : ℕ := Nat.ceil ((1 + Real.exp (2 * (d : ℝ))) ^ d)
  let 𝒫_d : Set (Polynomial ℤ) :=
    {P : Polynomial ℤ | P.natDegree ≤ d ∧ P ≠ 0 ∧ ∀ j, (P.coeff j).natAbs ≤ B_d}
  have h𝒫_fin : 𝒫_d.Finite :=
    (finite_bounded_int_polys d B_d).subset fun P hP => ⟨hP.1, hP.2.2⟩
  let S_d : Set ℂ :=
    ⋃ n ∈ Set.Icc 1 N_d, ⋃ P ∈ 𝒫_d,
      (fun r : ℂ => r / (n : ℂ)) '' {r : ℂ | (P.map (Int.castRingHom ℂ)).IsRoot r}
  have hS_fin : S_d.Finite := by
    refine (Set.finite_Icc 1 N_d).biUnion fun n _ => ?_
    refine h𝒫_fin.biUnion fun P hP => ?_
    refine Set.Finite.image _ ?_
    have hPℂ_ne : P.map (Int.castRingHom ℂ) ≠ 0 := by
      intro h0
      apply hP.2.1
      ext j
      have hc : (P.map (Int.castRingHom ℂ)).coeff j = 0 := by rw [h0]; simp
      simp only [Polynomial.coeff_map, Int.coe_castRingHom, Int.cast_eq_zero] at hc
      exact hc
    refine (P.map (Int.castRingHom ℂ)).roots.toFinset.finite_toSet.subset fun r hr => ?_
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPℂ_ne).mpr hr))
  classical
  let H_pos : Finset ℝ := (hS_fin.toFinset.image fun z : ℂ => absLogHeight₁ z).filter (0 < ·)
  let η : ℝ := if hne : H_pos.Nonempty then min 1 (H_pos.min' hne) else 1
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with hne
    · exact lt_min zero_lt_one (Finset.mem_filter.mp (H_pos.min'_mem hne)).2
    · exact zero_lt_one
  refine ⟨η, hη_pos, fun K _ _ hdeg α hα0 hnotrou => ?_⟩
  by_cases hgt1 : 1 < absLogHeight₁ α
  · have hη_le1 : η ≤ 1 := by
      dsimp only [η]
      split_ifs with hne
      · exact min_le_left _ _
      · exact le_rfl
    exact hη_le1.trans hgt1.le
  · push Not at hgt1
    have hα_pos : 0 < absLogHeight₁ α := by
      have hnn := absLogHeight₁_nonneg α
      rcases lt_or_eq_of_le hnn with hlt | heq
      · exact hlt
      · exact absurd (kronecker_zero_height hα0 heq.symm) hnotrou
    -- Extract a bounded natural denominator `n` making `a = n * α` integral over `ℤ`
    obtain ⟨n, hn0, hn_le, ha_int⟩ := NumberField.exists_nat_le_mulHeight₁ α
    have hmulH_le : mulHeight₁ α ≤ Real.exp (d : ℝ) := by
      have hd_r : (finrank ℚ K : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg
      have hlog_eq : logHeight₁ α = (finrank ℚ K : ℝ) * absLogHeight₁ α := by
        have hd_pos : (0 : ℝ) < (finrank ℚ K : ℝ) := by
          exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
        rw [absLogHeight₁_eq_logHeight₁_div_finrank]; field_simp
      have hlog_le : logHeight₁ α ≤ (d : ℝ) := by
        rw [hlog_eq]
        calc (finrank ℚ K : ℝ) * absLogHeight₁ α
            ≤ (finrank ℚ K : ℝ) * 1 := mul_le_mul_of_nonneg_left hgt1 (Nat.cast_nonneg _)
          _ = (finrank ℚ K : ℝ) := mul_one _
          _ ≤ (d : ℝ) := hd_r
      have hpos : 0 < mulHeight₁ α := mulHeight₁_pos α
      calc mulHeight₁ α = Real.exp (Real.log (mulHeight₁ α)) := (Real.exp_log hpos).symm
        _ = Real.exp (logHeight₁ α) := rfl
        _ ≤ Real.exp (d : ℝ) := Real.exp_le_exp.mpr hlog_le
    have hn_le_r : (n : ℝ) ≤ (N_d : ℝ) := hn_le.trans (hmulH_le.trans (Nat.le_ceil _))
    have hn_mem : n ∈ Set.Icc 1 N_d := ⟨Nat.pos_of_ne_zero hn0, by exact_mod_cast hn_le_r⟩
    set a : K := (n : K) * α
    -- Every complex conjugate of `a` has norm at most `exp (2 * d)`
    have hnorm_a : ∀ ψ : K →+* ℂ, ‖ψ a‖ ≤ Real.exp (2 * (d : ℝ)) := fun ψ => by
      have hα_bd := norm_embedding_le_exp_of_absLogHeight₁_le hdeg zero_le_one hgt1 ψ
      rw [mul_one] at hα_bd
      have hψa : ψ a = (n : ℂ) * ψ α := by simp [a]
      rw [hψa, norm_mul, Complex.norm_natCast]
      have hn_exp : (n : ℝ) ≤ Real.exp (d : ℝ) := hn_le.trans hmulH_le
      calc (n : ℝ) * ‖ψ α‖
          ≤ Real.exp (d : ℝ) * Real.exp (d : ℝ) :=
            mul_le_mul hn_exp hα_bd (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * (d : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    -- Analyze `P := minpoly ℤ a`
    set P : Polynomial ℤ := minpoly ℤ a
    have hP_monic : P.Monic := minpoly.monic ha_int
    have hP_ne : P ≠ 0 := hP_monic.ne_zero
    have hP_map_rat : P.map (Int.castRingHom ℚ) = minpoly ℚ a :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha_int).symm
    have hP_deg : P.natDegree ≤ d := by
      have hdeg_eq : P.natDegree = (minpoly ℚ a).natDegree := by
        rw [← hP_map_rat]
        exact (Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int P).symm
      have hmin_le : (minpoly ℚ a).natDegree ≤ finrank ℚ K := by
        have halg : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
        have h1 : (minpoly ℚ a).natDegree = finrank ℚ (IntermediateField.adjoin ℚ ({a} : Set K)) :=
          (IntermediateField.adjoin.finrank halg).symm
        rw [h1]
        exact Submodule.finrank_le (IntermediateField.adjoin ℚ ({a} : Set K)).toSubmodule
      exact (hdeg_eq ▸ hmin_le).trans hdeg
    set Pℂ : Polynomial ℂ := P.map (Int.castRingHom ℂ)
    have hPℂ_monic : Pℂ.Monic := hP_monic.map (Int.castRingHom ℂ)
    have hPℂ_eq_rat : Pℂ = (minpoly ℚ a).map (algebraMap ℚ ℂ) := by
      dsimp only [Pℂ]
      rw [← hP_map_rat, Polynomial.map_map]
      rfl
    have hPℂ_roots_bd : ∀ r ∈ Pℂ.roots, ‖r‖ ≤ Real.exp (2 * (d : ℝ)) := by
      intro r hr
      have hr_mem : r ∈ (minpoly ℚ a).rootSet ℂ := by
        rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def,
          ← hPℂ_eq_rat]
        exact hr
      obtain ⟨ψ, rfl⟩ := (NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ a).symm.subset hr_mem
      exact hnorm_a ψ
    have hPℂ_prod : Pℂ = (Pℂ.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
      exact (IsAlgClosed.splits Pℂ).eq_prod_roots_of_monic hPℂ_monic
    have hPℂ_card : Pℂ.roots.card ≤ d := by
      have h1 : Pℂ.roots.card = Pℂ.natDegree :=
        (IsAlgClosed.splits Pℂ).natDegree_eq_card_roots.symm
      have h2 : Pℂ.natDegree = P.natDegree := hP_monic.natDegree_map (Int.castRingHom ℂ)
      omega
    have hP_coeff : ∀ j, (P.coeff j).natAbs ≤ B_d := by
      intro j
      have hnorm_j : ((P.coeff j).natAbs : ℝ) = ‖Pℂ.coeff j‖ := by
        simp [Pℂ, Complex.norm_intCast]
      have hbd : ‖Pℂ.coeff j‖ ≤ (1 + Real.exp (2 * (d : ℝ))) ^ Pℂ.roots.card := by
        conv_lhs => rw [hPℂ_prod]
        exact norm_coeff_prod_X_sub_C_le Pℂ.roots (Real.exp_pos _).le hPℂ_roots_bd j
      have hbase_ge1 : (1 : ℝ) ≤ 1 + Real.exp (2 * (d : ℝ)) := by linarith [Real.exp_pos (2 * (d : ℝ))]
      have hpow_le : (1 + Real.exp (2 * (d : ℝ))) ^ Pℂ.roots.card ≤
          (1 + Real.exp (2 * (d : ℝ))) ^ d :=
        pow_le_pow_right₀ hbase_ge1 hPℂ_card
      have hnat_r : ((P.coeff j).natAbs : ℝ) ≤ (B_d : ℝ) := by
        rw [hnorm_j]
        exact hbd.trans (hpow_le.trans (Nat.le_ceil _))
      exact_mod_cast hnat_r
    have hP_mem : P ∈ 𝒫_d := ⟨hP_deg, hP_ne, hP_coeff⟩
    -- Pick any complex embedding `φ : K →+* ℂ` and place `φ α` in `S_d`
    let v₀ : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
    let φ : K →+* ℂ := v₀.embedding
    have hroot : Pℂ.IsRoot (φ a) := by
      rw [Polynomial.IsRoot.def, show Pℂ.eval (φ a) = Polynomial.aeval (φ a) P by
        simp [Pℂ, Polynomial.aeval_def, Polynomial.eval_map]]
      have ha_root : Polynomial.aeval a P = 0 := minpoly.aeval ℤ a
      have hmap : φ (Polynomial.aeval a P) = Polynomial.aeval (φ a) P := by
        simp only [Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        exact Subsingleton.elim _ _
      rw [← hmap, ha_root, map_zero]
    have hφ_eq : φ a / (n : ℂ) = φ α := by
      have hnℂ : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      have hφa : φ a = (n : ℂ) * φ α := by simp [a]
      rw [hφa, mul_div_cancel_left₀ _ hnℂ]
    have hmem_Sd : φ α ∈ S_d := by
      refine Set.mem_biUnion hn_mem (Set.mem_biUnion hP_mem ?_)
      exact ⟨φ a, hroot, hφ_eq⟩
    have hheight_eq : absLogHeight₁ (φ α) = absLogHeight₁ α := absLogHeight₁_map φ α
    have hmem_Hpos : absLogHeight₁ α ∈ H_pos := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨φ α, hS_fin.mem_toFinset.mpr hmem_Sd, hheight_eq⟩, hα_pos⟩
    have hne : H_pos.Nonempty := ⟨absLogHeight₁ α, hmem_Hpos⟩
    have hη_eq : η = min 1 (H_pos.min' hne) := by simp [η, hne]
    rw [hη_eq]
    exact (min_le_right 1 _).trans (Finset.min'_le H_pos _ hmem_Hpos)

end M13
