import TwinJacobsthal.Theorem52PrimorialThirteenExactO102
import TwinJacobsthal.Theorem52ExactTableComparisonsO102
import TwinJacobsthal.Theorem52FourteenWitnessO102
import TwinJacobsthal.Theorem52PrimorialTwelveO102
import TwinJacobsthal.Theorem52FixedTwin13FastWeightedO102
import TwinJacobsthal.Theorem52FixedTwin11O102
import TwinJacobsthal.Theorem52FixedTwin12O102
import TwinJacobsthal.Theorem52PrimorialThirteenCorrectedO102
import TwinJacobsthal.Theorem52FixedTwin10O102
import TwinJacobsthal.Proposition34
import TwinJacobsthal.Proposition34Wheel510510O102
import TwinJacobsthal.Theorem52And53ExactCoverRowsO102
import TwinJacobsthal.Proposition34Parseval1135O102
import TwinJacobsthal.Proposition34Parseval
import TwinJacobsthal.Proposition34ParsevalRows
import TwinJacobsthal.Proposition34Parseval1060O102
import TwinJacobsthal.Proposition34LargeIntervals
import TwinJacobsthal.Theorem52PrimorialElevenO102
import TwinJacobsthal.Theorem52FixedTwinLowerO102
import TwinJacobsthal.Lemma31QCoefficientPaperO102
import TwinJacobsthal.WaveOneErasedWheelShift
import TwinJacobsthal.Theorem52PrimorialThroughTenO102
import TwinJacobsthal.Proposition34WheelThrough30030O102
import TwinJacobsthal.Theorem52ParitySwapsO102
import TwinJacobsthal.Theorem52And53TenthCoverRowO102
import TwinJacobsthal.Theorem52PrimorialPrefixO102
import TwinJacobsthal.Theorem52OnePrimeO102
import TwinJacobsthal.Theorem52PairedWitnessesO102
import TwinJacobsthal.Theorem52PairedMaximaTenElevenO102
import TwinJacobsthal.Theorem52LastPairPass90O102
import TwinJacobsthal.Theorem53CoverBoundO102
import TwinJacobsthal.Theorem53ExactJ
import TwinJacobsthal.TwoBucketOrigin
import TwinJacobsthal.TwinPrimorialWitnesses
import TwinJacobsthal.Lemma31
import TwinJacobsthal.Pass91SharpOffsets
import TwinJacobsthal.Pass91Discrepancy
import TwinJacobsthal.Pass91DilationWitness
import TwinJacobsthal.GUniformEnvelope
import TwinJacobsthal.Proposition21
import TwinJacobsthal.Corollary22Factorial
import TwinJacobsthal.Proposition23
import TwinJacobsthal.ShiftedSieveManuscript
import TwinJacobsthal.BalancedCoveringManuscript
import TwinJacobsthal.Proposition34AllScale
import TwinJacobsthal.OptionAStatements41To46
import TwinJacobsthal.OptionARichertComplete
import TwinJacobsthal.Pass190RichertUnconditional
import TwinJacobsthal.Pass186RankinManuscriptBounds
import TwinJacobsthal.FirstMomentManuscriptBounds

/-! Incrementally checked exports for the Twin Jacobsthal manuscript. -/

namespace TwinJacobsthal.GoalStatements

open Lean Elab Term Meta

local syntax "claim_of% " term:arg : term

local elab_rules : term
  | `(claim_of% $proof) => do
    let value ← elabTerm proof none
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars (← inferType value)
    unless ← isProp type do
      throwError "expected a proof"
    return type

/-- The explicit Rankin–Selberg bounds of Theorem 2.4(2). -/
theorem theorem_2_4_rankin :
    claim_of% (And.intro (@Pass186.rankin_manuscript_primorial_bounds)
      (And.intro (@Pass186.rankin_cover_ge_five_lower_bound)
       (And.intro (@Pass186.rankin_max_paired_support_lower_bound)
        (@Pass186.rankin_cover_odd_primorial_lower_bound)))) :=
  ⟨@Pass186.rankin_manuscript_primorial_bounds, @Pass186.rankin_cover_ge_five_lower_bound, @Pass186.rankin_max_paired_support_lower_bound,
    @Pass186.rankin_cover_odd_primorial_lower_bound⟩

/-- The ceiling formulas, numerical bounds, and cover transfers of Theorem 2.4(1). -/
theorem theorem_2_4_first_moment :
    claim_of% (And.intro (@twin_primorial_firstMoment_max)
      (And.intro (@paired_primorial_firstMoment_max)
       (And.intro first_moment_primorial_two
        (And.intro (@primorial_logarithmic_paper_lower_complete)
         (And.intro (@first_moment_odd_primorial_cover_lower_bound)
          (@first_moment_five_primorial_cover_lower_bound)))))) :=
  ⟨twin_primorial_firstMoment_max, paired_primorial_firstMoment_max,
    first_moment_primorial_two, @primorial_logarithmic_paper_lower_complete,
    @first_moment_odd_primorial_cover_lower_bound, @first_moment_five_primorial_cover_lower_bound⟩

/-- Theorem 2.4, the first-moment and Rankin–Selberg bounds. -/
theorem theorem_2_4 :
    claim_of% (And.intro theorem_2_4_first_moment theorem_2_4_rankin) :=
  ⟨theorem_2_4_first_moment, theorem_2_4_rankin⟩

/-- The strict and inclusive prime-density envelopes of Lemma 3.2(1). -/
theorem lemma_3_2_density : claim_of% (@Pass212.sieve_density_lemma_3_2) :=
  @Pass212.sieve_density_lemma_3_2

/-- Theorem 4.1, the global Option A sixth-power certificate and its ratio bound. -/
theorem theorem_4_1 :
    claim_of% (And.intro (@OptionA.strict_interval_count_six)
      (@OptionA.ratio_six_upper)) :=
  ⟨@OptionA.strict_interval_count_six, @OptionA.ratio_six_upper⟩

/-- Theorem 4.3, Option A prime-form and index-form bounds and the shifted case. -/
theorem theorem_4_3 :
    claim_of% (And.intro (@OptionA.canonical_wheel_prime_six)
      (And.intro (@OptionA.paired_modulus_prime_six)
       (And.intro (@OptionA.pairedMaximum_prime_six)
        (And.intro (@OptionA.fivePrimeCoverMaximum_prime_six)
         (And.intro (@OptionA.oddCoverMaximum_prime_six)
          (And.intro (@OptionA.pairedMaximum_index_six)
           (And.intro (@OptionA.fivePrimeCoverMaximum_index_six)
            (And.intro (@OptionA.oddCoverMaximum_index_six)
             (@OptionA.shifted_prime_six))))))))) :=
  ⟨@OptionA.canonical_wheel_prime_six, @OptionA.paired_modulus_prime_six, @OptionA.pairedMaximum_prime_six,
    @OptionA.fivePrimeCoverMaximum_prime_six, @OptionA.oddCoverMaximum_prime_six, @OptionA.pairedMaximum_index_six,
    @OptionA.fivePrimeCoverMaximum_index_six, @OptionA.oddCoverMaximum_index_six, @OptionA.shifted_prime_six⟩

/-- Theorem 4.4, the Option A pure-power and retained asymptotic bounds. -/
theorem theorem_4_4 :
    claim_of% (And.intro (@OptionA.pure_six_retains_sharp_asymptotic)
      (And.intro (@OptionA.fivePrimeCoverMaximum_pure_six)
       (@OptionA.oddCoverMaximum_pure_six))) :=
  ⟨@OptionA.pure_six_retains_sharp_asymptotic, @OptionA.fivePrimeCoverMaximum_pure_six, @OptionA.oddCoverMaximum_pure_six⟩

/-- Corollary 4.5, the Option A Salazar modulus bound. -/
theorem corollary_4_5 :
    claim_of% (@OptionA.salazar_modulus_six) :=
  @OptionA.salazar_modulus_six

/-- Corollary 4.6, both parts with the stated almost-prime orders. -/
theorem corollary_4_6 :
    claim_of% (@OptionA.corollary_4_6) :=
  @OptionA.corollary_4_6

/-- Theorem 4.7, the all-index windows and quantitative power-interval bounds. -/
theorem theorem_4_7 :
    claim_of% (And.intro (@OptionA.theorem_4_7_part_1)
      (@Pass190.richert_theorem_4_7_part_2)) :=
  ⟨@OptionA.theorem_4_7_part_1, @Pass190.richert_theorem_4_7_part_2⟩

/-- Proposition 2.1, CRT covering, condensation, and the fixed-shift tables. -/
theorem proposition_2_1 :
    claim_of% (And.intro (@Proposition21.crt_cover_length)
      (And.intro (@Proposition21.odd_support_lengths)
       (And.intro (@Proposition21.support_lengths_from_five)
        (And.intro (@Proposition21.odd_primorial_length)
         (And.intro (@Proposition21.primorial_six_lengths)
          (And.intro (@Proposition21.residue_classes_and_spacing)
           (And.intro (@Proposition21.twin_values_through_nine)
            (@Proposition21.sexy_values_through_nine)))))))) :=
  ⟨@Proposition21.crt_cover_length,
    @Proposition21.odd_support_lengths,
    @Proposition21.support_lengths_from_five,
    @Proposition21.odd_primorial_length,
    @Proposition21.primorial_six_lengths,
    @Proposition21.residue_classes_and_spacing,
    @Proposition21.twin_values_through_nine,
    @Proposition21.sexy_values_through_nine⟩

/-- Corollary 2.2, the five applications and the explicit sixth-power factorial margin. -/
theorem corollary_2_2 :
    claim_of% (And.intro (@Corollary22.paired_shift_bounds)
      (And.intro (@Corollary22.odd_support_twice_bound)
       (And.intro (@Corollary22.restricted_goldbach)
        (And.intro (@Corollary22.restricted_goldbach_sharp_examples)
         (And.intro (@Corollary22.quadratic_progression)
          (And.intro (@Corollary22.quadratic_twice_odd_support)
           (And.intro (@Corollary22.lonely_runner)
            (And.intro (@Corollary22.factorial_escape)
             (@Corollary22.factorial_explicit_margin))))))))) :=
  ⟨@Corollary22.paired_shift_bounds,
    @Corollary22.odd_support_twice_bound,
    @Corollary22.restricted_goldbach,
    @Corollary22.restricted_goldbach_sharp_examples,
    @Corollary22.quadratic_progression,
    @Corollary22.quadratic_twice_odd_support,
    @Corollary22.lonely_runner,
    @Corollary22.factorial_escape,
    @Corollary22.factorial_explicit_margin⟩

/-- Proposition 2.3, balanced and mixed Goldbach bounds with the checked prime bands. -/
theorem proposition_2_3 :
    claim_of% (And.intro (@Proposition23.midpoint_goldbach)
      (And.intro (@Proposition23.primeGoldbachCount_primorial)
       (And.intro (@Proposition23.goldbach_of_primorial_overlap_sub)
        (And.intro (@Proposition23.midpoint_examples)
         (And.intro (@Proposition23.asymmetric_goldbach)
          (And.intro (@Proposition23.mixedPrimorialLength_diagonal)
           (And.intro (@Proposition23.mixedPrimorialLength_one)
            (And.intro (@Proposition23.complete_mixed_bootstrap_table_indices)
             (And.intro (@Proposition23.complete_mixed_bootstrap_table_certified)
              (And.intro (@Proposition23.complete_mixed_bootstrap_table_goldbach)
               (And.intro (@Proposition23.mixed_bootstrap_goldbach_through_1682)
                (And.intro (@Proposition23.mixed_presieved_chain)
                 (And.intro (@Proposition23.prime_band)
                  (@Proposition23.prop23_eta_enclosures)))))))))))))) :=
  ⟨@Proposition23.midpoint_goldbach,
    @Proposition23.primeGoldbachCount_primorial,
    @Proposition23.goldbach_of_primorial_overlap_sub,
    @Proposition23.midpoint_examples,
    @Proposition23.asymmetric_goldbach,
    @Proposition23.mixedPrimorialLength_diagonal,
    @Proposition23.mixedPrimorialLength_one,
    @Proposition23.complete_mixed_bootstrap_table_indices,
    @Proposition23.complete_mixed_bootstrap_table_certified,
    @Proposition23.complete_mixed_bootstrap_table_goldbach,
    @Proposition23.mixed_bootstrap_goldbach_through_1682,
    @Proposition23.mixed_presieved_chain,
    @Proposition23.prime_band,
    @Proposition23.prop23_eta_enclosures⟩

/-- Lemma 3.3, the divisor-sum signs and the shifted-prime lower bounds. -/
theorem lemma_3_3 :
    claim_of% (And.intro (@shifted_prime_buchstab_signs)
      (@shifted_prime_buchstab_bounds)) :=
  ⟨@shifted_prime_buchstab_signs,
    @shifted_prime_buchstab_bounds⟩

/-- Lemma 5.1, the exclusive hits and the no-search criterion. -/
theorem lemma_5_1 :
    claim_of% (And.intro (@minimal_cover_beyond_initial_primes)
      (@five_prime_cover_maximum_of_next_prime)) :=
  ⟨@minimal_cover_beyond_initial_primes,
    @five_prime_cover_maximum_of_next_prime⟩

/-- The five height bounds and sharp shift cutoffs from Proposition 3.4. -/
theorem proposition_3_4_interval_ladder :
    claim_of% (And.intro (@Proposition34.checked_interval_ladder)
      (And.intro (@Pass219.all_origin_shift_largest)
       (And.intro (@Pass219.origin_at_least_three_shift_largest)
        (@Pass219.every_origin_cutoff_shiftThree_iff)))) :=
  ⟨@Proposition34.checked_interval_ladder,
    @Pass219.all_origin_shift_largest,
    @Pass219.origin_at_least_three_shift_largest,
    @Pass219.every_origin_cutoff_shiftThree_iff⟩

/-- Proposition 2.6: the two-bucket origin reduction and constructive lower bounds. -/
theorem proposition_2_6 :
    claim_of% (And.intro (@two_bucket_twin_good_iff) (@two_bucket_surviving_offsets)) ∧
    1710 ≤ twinJacobsthal (indexedPrimorial 22) ∧
    1842 ≤ twinJacobsthal (indexedPrimorial 23) ∧
    1944 ≤ twinJacobsthal (indexedPrimorial 24) ∧
    2058 ≤ twinJacobsthal (indexedPrimorial 25) ∧
    2238 ≤ twinJacobsthal (indexedPrimorial 26) ∧
    2436 ≤ twinJacobsthal (indexedPrimorial 27) ∧
    2538 ≤ twinJacobsthal (indexedPrimorial 28) ∧
    2754 ≤ twinJacobsthal (indexedPrimorial 29) ∧
    2922 ≤ twinJacobsthal (indexedPrimorial 30) :=
  ⟨⟨@two_bucket_twin_good_iff, @two_bucket_surviving_offsets⟩,
    twinPrimorial22_lower, twinPrimorial23_lower, twinPrimorial24_lower,
    twinPrimorial25_lower, twinPrimorial26_lower, twinPrimorial27_lower,
    twinPrimorial28_lower, twinPrimorial29_lower, twinPrimorial30_lower⟩

/-- The exact prime-product identity and the checked enclosure from Lemma 3.1. -/
theorem lemma_3_1_coefficient_and_envelope :
    claim_of% (And.intro (@Lemma31.q6_leading_euler_product)
      (And.intro (@Lemma31.q6_exact_coefficient_envelope)
        (And.intro (@Lemma31.q6_linear_upper) (@Lemma31.q6_cached_coefficient_enclosure)))) :=
  ⟨@Lemma31.q6_leading_euler_product, @Lemma31.q6_exact_coefficient_envelope,
    @Lemma31.q6_linear_upper, @Lemma31.q6_cached_coefficient_enclosure⟩

/-- The Selberg and normalized Buchstab estimates from Lemma 3.1. -/
theorem lemma_3_1_selberg_and_buchstab :
    claim_of% (And.intro (@Lemma31.interval_upper_bound)
      (And.intro (@Lemma31.cutoff_remainder)
        (And.intro (@Lemma31.remainder_weighted_by_lcm)
          (And.intro (@Lemma31.selberg_weight_decay)
            (And.intro (@Lemma31.q6_divisor_convolution)
              (And.intro (@Lemma31.q6_remainder_upper) (@Lemma31.full_norm_chain))))))) ∧
    claim_of% (And.intro (@Lemma31.signed_normalized_transition)
      (And.intro (@Lemma31.normalized_empty_root)
        (And.intro (@Lemma31.normalized_prime_five)
          (And.intro (@Lemma31.prime_five_interval_error)
            (And.intro (@Lemma31.zero_fallback_norm)
              (And.intro (@Lemma31.positive_lower_main_bound) (@Lemma31.coarse_test_cost))))))) :=
  ⟨⟨@Lemma31.interval_upper_bound, @Lemma31.cutoff_remainder, @Lemma31.remainder_weighted_by_lcm,
      @Lemma31.selberg_weight_decay, @Lemma31.q6_divisor_convolution, @Lemma31.q6_remainder_upper,
      @Lemma31.full_norm_chain⟩,
    ⟨@Lemma31.signed_normalized_transition, @Lemma31.normalized_empty_root, @Lemma31.normalized_prime_five,
      @Lemma31.prime_five_interval_error, @Lemma31.zero_fallback_norm, @Lemma31.positive_lower_main_bound,
      @Lemma31.coarse_test_cost⟩⟩

/-- Proposition 3.4's modulus-30030 window, affine envelope, and sharpness witnesses. -/
theorem proposition_3_4_primorial_window :
    claim_of% (And.intro (@Pass91.Wheel.piTwo_window)
      (And.intro (@Pass91.Wheel.affine_envelope)
        (And.intro Pass91.Wheel.affine_attained Pass91.Wheel.offset_witnesses))) :=
  ⟨@Pass91.Wheel.piTwo_window, @Pass91.Wheel.affine_envelope,
    Pass91.Wheel.affine_attained, Pass91.Wheel.offset_witnesses⟩

/-- Lemma 3.2's convolution identity, explicit quarter-power error, and coefficient bounds. -/
theorem lemma_3_2_g2_convolution_and_enclosures :
    claim_of% (And.intro (@G2_convolution_coprime)
      (And.intro (@Pass101.G2_half_square)
        (And.intro (@G2_error_min_explicit)
          (And.intro twinPrimeConstant_paper_enclosure G2_paper_coefficient_intervals)))) :=
  ⟨@G2_convolution_coprime, @Pass101.G2_half_square, @G2_error_min_explicit,
    twinPrimeConstant_paper_enclosure, G2_paper_coefficient_intervals⟩

/-- The exact discrepancy of the undilated modulus-30030 wheel. -/
theorem proposition_3_4_wheel_30030_discrepancy :
    claim_of% Pass91.Wheel.undilated_discrepancy :=
  Pass91.Wheel.undilated_discrepancy

/-- Exact periodic windows and the unit-67 lower witness for modulus 30030. -/
theorem proposition_3_4_wheel_30030_period_and_unit_witness :
    claim_of% (And.intro (@Pass91.Wheel.max_over_integer_starts)
      (And.intro (@Pass91.Wheel.max_period_add) (@Pass91.Wheel.unit_discrepancy_lower))) :=
  ⟨@Pass91.Wheel.max_over_integer_starts, @Pass91.Wheel.max_period_add,
    @Pass91.Wheel.unit_discrepancy_lower⟩


/-- The covering bound and the eleven printed nonvanishing thresholds of Theorem 5.3(1). -/
theorem theorem_5_3_nonvanishing :
    claim_of% (And.intro o102GoldbachThreshold_values
      (And.intro (@theorem_5_3_printed_thresholds) (@theorem_5_3_cover_threshold))) :=
  ⟨o102GoldbachThreshold_values, @theorem_5_3_printed_thresholds, @theorem_5_3_cover_threshold⟩

/-- The exact restricted Goldbach maxima and least extremal moduli of Theorem 5.3(2). -/
theorem theorem_5_3_exact_j : claim_of% TwinJacobsthal.theorem_5_3_part_2 :=
  TwinJacobsthal.theorem_5_3_part_2

/-- Checked exact covering and paired maxima from Theorem 5.2. -/
theorem theorem_5_2_exact_rows_available :
    claim_of% (And.intro theorem_5_2_cover_maxima_first_nine
      (And.intro theorem_5_2_odd_cover_maxima_first_ten
       (And.intro theorem_5_2_paired_maximum_one
        (And.intro theorem_5_2_paired_maximum_two_through_seven
         (And.intro theorem_5_2_paired_maxima_eight_nine theorem_5_2_paired_maxima_ten_eleven))))) :=
  ⟨theorem_5_2_cover_maxima_first_nine, theorem_5_2_odd_cover_maxima_first_ten,
    theorem_5_2_paired_maximum_one, theorem_5_2_paired_maximum_two_through_seven,
    theorem_5_2_paired_maxima_eight_nine, theorem_5_2_paired_maxima_ten_eleven⟩

/-- Verified paired-gap witnesses and the two checked covering ceilings of Theorem 5.2. -/
theorem theorem_5_2_witnesses_and_ceilings :
    claim_of% (And.intro theorem_5_2_paired_witness_lower_rows theorem_5_2_archived_cover_ceilings) :=
  ⟨theorem_5_2_paired_witness_lower_rows, theorem_5_2_archived_cover_ceilings⟩

/-- The first nine printed thresholds are values of the covering formula. -/
theorem theorem_5_3_first_nine_cover_thresholds : claim_of% theorem_5_3_cover_threshold_first_nine :=
  theorem_5_3_cover_threshold_first_nine

/-- The exact tenth covering row and the resulting paired and odd-only rows. -/
theorem theorem_5_2_tenth_cover_and_next_rows :
    claim_of% TwinJacobsthal.theorem_5_2_tenth_cover_and_next_rows :=
  TwinJacobsthal.theorem_5_2_tenth_cover_and_next_rows

/-- The paired primorial lengths in the first seven rows of Theorem 5.2. -/
theorem theorem_5_2_paired_primorial_first_seven :
    claim_of% (@TwinJacobsthal.theorem_5_2_paired_primorial_first_seven) :=
  TwinJacobsthal.theorem_5_2_paired_primorial_first_seven

/-- The first ten printed thresholds are values of the covering formula. -/
theorem theorem_5_3_first_ten_cover_thresholds :
    claim_of% (@theorem_5_3_cover_threshold_first_ten) :=
  theorem_5_3_cover_threshold_first_ten

/-- The four parity swaps of Theorem 5.2(1), attained on odd half-primorials. -/
theorem theorem_5_2_parity_swaps : claim_of% (@TwinJacobsthal.theorem_5_2_parity_swaps) :=
  TwinJacobsthal.theorem_5_2_parity_swaps

/-- The first ten paired primorial lengths from Theorem 5.2. -/
theorem theorem_5_2_paired_primorial_first_ten :
    claim_of% (@TwinJacobsthal.theorem_5_2_paired_primorial_first_ten) :=
  TwinJacobsthal.theorem_5_2_paired_primorial_first_ten

/-- The five exact unit-dilated wheel discrepancies through period 30030. -/
theorem proposition_3_4_wheel_discrepancies_through_30030 :
    claim_of% (And.intro (@TwinJacobsthal.proposition_3_4_small_wheel_rho)
      TwinJacobsthal.proposition_3_4_wheel30030_unit_rho) :=
  ⟨@TwinJacobsthal.proposition_3_4_small_wheel_rho, TwinJacobsthal.proposition_3_4_wheel30030_unit_rho⟩

/-- The enclosure for the leading Q6 coefficient printed in Lemma 3.1(2). -/
theorem lemma_3_1_q_coefficient_paper_interval :
    claim_of% QCoefficientO102.qContourLeadingCoefficient_paper_enclosure :=
  QCoefficientO102.qContourLeadingCoefficient_paper_enclosure

/-- The actual erased-contour intervals follow from the canonical 510510 phase certificates. -/
theorem proposition_3_4_erased_contour_shift_of_phases :
    claim_of% (@WaveOne.waveOne_erased_contour_intervals_of_phases) :=
  WaveOne.waveOne_erased_contour_intervals_of_phases

/-- The exact paired primorial length in row eleven of Theorem 5.2. -/
theorem theorem_5_2_paired_primorial_eleven :
    claim_of% TwinJacobsthal.pairedPrimorialLength_eleven :=
  TwinJacobsthal.pairedPrimorialLength_eleven

/-- Fixed-spacing twin lower certificates for rows ten through thirteen. -/
theorem theorem_5_2_fixed_twin_four_lower_bounds :
    claim_of% (And.intro FixedTwinRowsO102.twin10_lower
      (And.intro FixedTwinRowsO102.twin11_lower
        (And.intro FixedTwinRowsO102.twin12_lower FixedTwinRowsO102.twin13_lower))) :=
  ⟨FixedTwinRowsO102.twin10_lower, FixedTwinRowsO102.twin11_lower,
    FixedTwinRowsO102.twin12_lower, FixedTwinRowsO102.twin13_lower⟩

/-- An all-origin product-denominator shift from Proposition 3.4. -/
theorem proposition_3_4_parseval_1060 : claim_of% (@TwinJacobsthal.proposition_3_4_parseval_1060) :=
  @TwinJacobsthal.proposition_3_4_parseval_1060

/-- The all-origin large-interval shift and its cutoff correction. -/
theorem proposition_3_4_parseval_all_origins :
    claim_of% (@Proposition34.parseval_all_origins) :=
  @Proposition34.parseval_all_origins

/-- The uniform lower bound for the shift from 500000000000 onward. -/
theorem proposition_3_4_parseval_shift_74725 :
    claim_of% (@Proposition34.parseval_shift_74725) :=
  @Proposition34.parseval_shift_74725

/-- The high-scale lower bound for the same shift from 10^48 onward. -/
theorem proposition_3_4_parseval_shift_9704 :
    claim_of% (@Proposition34.parseval_shift_9704) :=
  @Proposition34.parseval_shift_9704

/-- An all-origin product-denominator shift from Proposition 3.4. -/
theorem proposition_3_4_parseval_1135 : claim_of% (@TwinJacobsthal.proposition_3_4_parseval_1135) :=
  @TwinJacobsthal.proposition_3_4_parseval_1135

/-- The four intermediate product-denominator shifts of Proposition 3.4. -/
theorem proposition_3_4_parseval_intermediate :
    claim_of% (@Proposition34.parseval_intermediate) :=
  @Proposition34.parseval_intermediate

/-- The four higher product-denominator shifts of Proposition 3.4. -/
theorem proposition_3_4_parseval_product_high :
    claim_of% (@Proposition34.parseval_product_high) :=
  @Proposition34.parseval_product_high

/-- The four higher squared-denominator shifts of Proposition 3.4. -/
theorem proposition_3_4_parseval_square_high :
    claim_of% (@Proposition34.parseval_square_high) :=
  @Proposition34.parseval_square_high

/-- The two squared-denominator rows above the regular cutoff. -/
theorem proposition_3_4_parseval_square_clean :
    claim_of% (And.intro (@Pass92.clean_square_full_range) (@Pass92.clean_square_high_range)) :=
  ⟨@Pass92.clean_square_full_range, @Pass92.clean_square_high_range⟩

/-- The covering witness giving the paired primorial lower bound in row thirteen. -/
theorem theorem_5_2_paired_primorial_thirteen_lower :
    claim_of% TwinJacobsthal.pairedPrimorialLength_thirteen_lower_894 :=
  TwinJacobsthal.pairedPrimorialLength_thirteen_lower_894

/-- The exact covering rows of Theorem 5.2, including the final odd-only row. -/
theorem theorem_5_2_exact_cover_rows :
    claim_of% (And.intro (@theorem_5_2_cover_maxima_through_eleven)
      (And.intro (@theorem_5_2_paired_values_two_through_thirteen) theorem_5_2_odd_twelve)) :=
  ⟨@theorem_5_2_cover_maxima_through_eleven, @theorem_5_2_paired_values_two_through_thirteen,
    theorem_5_2_odd_twelve⟩

/-- The eleven printed thresholds are values of the exact covering formula. -/
theorem theorem_5_3_cover_thresholds_all : claim_of% (@theorem_5_3_cover_thresholds_exact) :=
  theorem_5_3_cover_thresholds_exact

/-- The interval ladder, all-origin bound and exact six-wheel discrepancy law. -/
theorem proposition_3_4_full_export :
    claim_of% (And.intro (@Proposition34.sharp_interval_ladder)
      (And.intro (@Proposition34.parseval_all_origins)
        (And.intro (@Proposition34.uniform_log_square) WaveOne.prop34_wheel_discrepancies))) :=
  ⟨@Proposition34.sharp_interval_ladder, @Proposition34.parseval_all_origins,
    @Proposition34.uniform_log_square, WaveOne.prop34_wheel_discrepancies⟩

/-- The exact unit-dilated discrepancy at period 510510. -/
theorem proposition_3_4_wheel510510_exact : claim_of% TwinJacobsthal.proposition_3_4_wheel510510_exact :=
  TwinJacobsthal.proposition_3_4_wheel510510_exact

/-- The six ordered intervals for the actual erased-contour shifts. -/
theorem proposition_3_4_erased_contour_shift_intervals :
    claim_of% TwinJacobsthal.proposition_3_4_erased_contour_shift_intervals :=
  TwinJacobsthal.proposition_3_4_erased_contour_shift_intervals

/-- The exact fixed-shift twin value in row 10 of Theorem 5.2. -/
theorem theorem_5_2_fixed_twin_10_exact : claim_of% FixedTwinRowsO102.twin10_exact :=
  FixedTwinRowsO102.twin10_exact

/-- The 148-position covering refutes the printed n = 13 value of 846. -/
theorem theorem_5_2_paired_primorial_thirteen_ne_846 :
    claim_of% TwinJacobsthal.pairedPrimorialLength_thirteen_ne_846 :=
  TwinJacobsthal.pairedPrimorialLength_thirteen_ne_846

/-- The exact fixed-shift twin value in row 11 of Theorem 5.2. -/
theorem theorem_5_2_fixed_twin_11_exact : claim_of% FixedTwinRowsO102.twin11_exact :=
  FixedTwinRowsO102.twin11_exact

/-- The exact fixed-shift twin value in row 12 of Theorem 5.2. -/
theorem theorem_5_2_fixed_twin_12_exact : claim_of% FixedTwinRowsO102.twin12_exact :=
  FixedTwinRowsO102.twin12_exact

theorem lemma_3_1 : claim_of% (And.intro @lemma_3_1_selberg_and_buchstab
      (And.intro @lemma_3_1_coefficient_and_envelope
      @lemma_3_1_q_coefficient_paper_interval)) :=
  ⟨@lemma_3_1_selberg_and_buchstab,
    @lemma_3_1_coefficient_and_envelope,
    @lemma_3_1_q_coefficient_paper_interval⟩

theorem lemma_3_2 : claim_of% (And.intro @lemma_3_2_density
      @lemma_3_2_g2_convolution_and_enclosures) :=
  ⟨@lemma_3_2_density,
    @lemma_3_2_g2_convolution_and_enclosures⟩

theorem proposition_3_4 : claim_of% (And.intro @proposition_3_4_full_export
      (And.intro @proposition_3_4_primorial_window
      (And.intro @proposition_3_4_parseval_1060
      (And.intro @proposition_3_4_parseval_1135
      (And.intro @proposition_3_4_parseval_intermediate
      (And.intro @proposition_3_4_parseval_product_high
      (And.intro @proposition_3_4_parseval_square_high
      (And.intro @proposition_3_4_parseval_square_clean
      @proposition_3_4_erased_contour_shift_intervals)))))))) :=
  ⟨@proposition_3_4_full_export,
    @proposition_3_4_primorial_window,
    @proposition_3_4_parseval_1060,
    @proposition_3_4_parseval_1135,
    @proposition_3_4_parseval_intermediate,
    @proposition_3_4_parseval_product_high,
    @proposition_3_4_parseval_square_high,
    @proposition_3_4_parseval_square_clean,
    @proposition_3_4_erased_contour_shift_intervals⟩

theorem theorem_5_3 : claim_of% (And.intro @theorem_5_3_nonvanishing
      (And.intro @theorem_5_3_cover_thresholds_all
      @theorem_5_3_exact_j)) :=
  ⟨@theorem_5_3_nonvanishing,
    @theorem_5_3_cover_thresholds_all,
    @theorem_5_3_exact_j⟩

/-- The exact paired primorial length in row twelve of Theorem 5.2. -/
theorem theorem_5_2_paired_primorial_twelve :
    claim_of% TwinJacobsthal.pairedPrimorialLength_twelve :=
  TwinJacobsthal.pairedPrimorialLength_twelve

/-- The exact fixed-shift twin value in row thirteen of Theorem 5.2. -/
theorem theorem_5_2_fixed_twin_13_exact : claim_of% FixedTwinRowsO102.twin13_fast_weighted_exact :=
  FixedTwinRowsO102.twin13_fast_weighted_exact

/-- The exact paired primorial length in the corrected row thirteen. -/
theorem theorem_5_2_paired_primorial_thirteen_exact :
    claim_of% Packed86.pairedPrimorialLength_thirteen :=
  Packed86.pairedPrimorialLength_thirteen

/-- The two condensed maxima corresponding to the corrected paired value. -/
theorem theorem_5_2_paired_primorial_thirteen_condensed :
    omegaTwo (primeBlock 2 11) = 148 ∧ omegaTwo (primeBlock 1 12) = 446 := by
  have h := theorem_5_2_paired_primorial_thirteen_exact
  have h6 := (Proposition21.primorial_six_lengths (n := 13) (by decide)).1
  have h2 := Proposition21.odd_primorial_length 12
  change pairedPrimorialLength 13 = 6 * (omegaTwo (primeBlock 2 11) + 1) at h6
  change pairedPrimorialLength 13 = 2 * omegaTwo (primeBlock 1 12) + 2 at h2
  exact ⟨by omega, by omega⟩

/-- The exact printed table ranges with the corrected paired primorial row thirteen. -/
theorem theorem_5_2 : ExactTablesO102 :=
  exactTablesO102_of_final_rows theorem_5_2_fixed_twin_13_exact
    theorem_5_2_paired_primorial_twelve theorem_5_2_paired_primorial_thirteen_exact

theorem theorem_5_2_odd_cover_agreement : claim_of% theorem_5_2.odd_cover_agreement :=
  theorem_5_2.odd_cover_agreement

theorem theorem_5_2_odd_cover_improvement : claim_of% theorem_5_2.odd_cover_improvement :=
  theorem_5_2.odd_cover_improvement

theorem theorem_5_2_five_cover_improvement : claim_of% theorem_5_2.five_cover_improvement :=
  theorem_5_2.five_cover_improvement

theorem theorem_5_2_fourteen_cover_lower_bounds :
    claim_of% (And.intro TwinJacobsthal.theorem_5_2_fourteen_five_cover
      TwinJacobsthal.theorem_5_2_fourteen_odd_cover) :=
  ⟨TwinJacobsthal.theorem_5_2_fourteen_five_cover, TwinJacobsthal.theorem_5_2_fourteen_odd_cover⟩

end TwinJacobsthal.GoalStatements
