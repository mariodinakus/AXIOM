import Axiom.PrimePowers
import Axiom.CountingSteps
import Axiom.DiscreteSteps
import Axiom.QuantumCuts
import Axiom.SunLegendre
import Axiom.SunFactor
import Axiom.AppliedSteps
import Axiom.SharedRanking
import Axiom.SunRange
import Axiom.SunTransfer
import Axiom.SunPositive
import Axiom.SerialChoice
import Axiom.QuantumCases
import Axiom.SunSquares
import Axiom.FiniteSieve
import Axiom.ModelBounds
import Axiom.IntegerCertificates
import Axiom.FairDivision
import Axiom.Runners
import Axiom.ResearchCases
import Axiom.NumberTheory
import Axiom.Graphs
import Axiom.Quantum
import Axiom.Dynamics
import Axiom.Economics
import Axiom.Biology
import Axiom.Medicine
-- Printed dependencies must be inspected; standard Lean axioms are permitted.
#print axioms Axiom.square_mod_four
#print axioms Axiom.no_two_odd_squares
#print axioms Axiom.straus_even
#print axioms Axiom.straus_multiple_three
#print axioms Axiom.one_runner
#print axioms Axiom.complete_four_cycle
#print axioms Axiom.tetrahedral_geometry
#print axioms Axiom.bell_reduced_entries
#print axioms Axiom.radial_stability_dimension
#print axioms Axiom.flip_involutive
#print axioms Axiom.no_universal_monotonicity
#print axioms Axiom.observable_increases_somewhere
#print axioms Axiom.Economics.debt_nonincrease
#print axioms Axiom.Economics.linear_market_unique
#print axioms Axiom.Economics.aggregate_balance
#print axioms Axiom.Biology.transfer_conserves
#print axioms Axiom.Biology.transfer_nonnegative
#print axioms Axiom.Biology.selection_advantage
#print axioms Axiom.Medicine.sir_conservation
#print axioms Axiom.Medicine.observation_scaling
#print axioms Axiom.Medicine.retained_mass_bound
#print axioms Axiom.straus_three_mod_four
#print axioms Axiom.straus_scale
#print axioms Axiom.cuboid_first_pair_obstruction
#print axioms Axiom.one_runner_positive
#print axioms Axiom.powerCycle_supergraph
#print axioms Axiom.equal_schmidt_weights
#print axioms Axiom.dot3_symmetric
#print axioms Axiom.involution_monotone_constant
#print axioms Axiom.two_dimensions_not_excluded
#print axioms Axiom.Economics.efx_injective
#print axioms Axiom.Economics.efx_small_goods
#print axioms Axiom.Economics.debt_nonincrease_iff
#print axioms Axiom.Biology.selection_strict
#print axioms Axiom.Medicine.sir_nonnegative
#print axioms Axiom.Medicine.reporting_nonidentifiable
#print axioms Axiom.straus_two_mod_three
#print axioms Axiom.straus_five_mod_eight
#print axioms Axiom.straus_outside_one_mod_24
#print axioms Axiom.straus_remaining_class
#print axioms Axiom.square_mod_three
#print axioms Axiom.cuboid_pair_mod_three
#print axioms Axiom.powerCycle_embedding
#print axioms Axiom.binary_purity_lower
#print axioms Axiom.binary_purity_equality
#print axioms Axiom.dimension_three_conditional
#print axioms Axiom.closed_chain_constant
#print axioms Axiom.Economics.debt_robust
#print axioms Axiom.Economics.efx_four_at_most_four
#print axioms Axiom.Biology.selection_interval
#print axioms Axiom.Medicine.reporting_identifiable_fixed
#print axioms Axiom.Medicine.sir_infected_nonincrease
#print axioms Axiom.straus_73_mod_120
#print axioms Axiom.straus_97_mod_120
#print axioms Axiom.straus_25_mod_120
#print axioms Axiom.straus_outside_two_mod_120
#print axioms Axiom.straus_remaining_mod_120
#print axioms Axiom.cuboid_two_multiples_three
#print axioms Axiom.periodic_monotone_constant
#print axioms Axiom.tetrahedral_center
#print axioms Axiom.purity_three_lower
#print axioms Axiom.Economics.debt_path_nonincrease
#print axioms Axiom.Economics.debt_buffer
#print axioms Axiom.Biology.selection_complement
#print axioms Axiom.Medicine.two_channel_identifiable
#print axioms Axiom.straus_three_mod_seven
#print axioms Axiom.straus_five_mod_seven
#print axioms Axiom.straus_six_mod_seven
#print axioms Axiom.straus_multiple_seven
#print axioms Axiom.straus_outside_mordell
#print axioms Axiom.straus_mordell_equivalence
#print axioms Axiom.straus_factor_certificate
#print axioms Axiom.ResearchCases.cover_from_period
#print axioms Axiom.ResearchCases.pascal_row19_three
#print axioms Axiom.recurrence_forbids_strict_growth
#print axioms Axiom.rank_one_trace_one
#print axioms Axiom.Economics.debt_interval_robust
#print axioms Axiom.Biology.selection_odds
#print axioms Axiom.Medicine.two_channel_recovery
#print axioms Axiom.ResearchCases.pascal_four_equal_sums
#print axioms Axiom.ResearchCases.pascal_four_equal_sums_converse
#print axioms Axiom.straus_prime_mordell_equivalence
#print axioms Axiom.Economics.efx_small_bundle_certificate
#print axioms Axiom.ResearchCases.goldbach_six
#print axioms Axiom.ResearchCases.goldbach_gap_certificate
#print axioms Axiom.ResearchCases.cover_3465_arithmetic_certificate
#print axioms Axiom.Economics.identical_efx_transfer_descent
#print axioms Axiom.Economics.zero_transfer_potential
#print axioms Axiom.ResearchCases.wheel_six_small_intervals
#print axioms Axiom.ResearchCases.wheel_six_periodic
#print axioms Axiom.Biology.transfer_difference
#print axioms Axiom.Medicine.calibrated_observation_error
#print axioms Axiom.involution_uniform_growth_impossible
#print axioms Axiom.Economics.efx_iff_bundle_gap
#print axioms Axiom.Economics.ranked_efx_step
#print axioms Axiom.third_integer_distance
#print axioms Axiom.harmonic_two_runners
#print axioms Axiom.Medicine.two_channel_noise_bound
#print axioms Axiom.Biology.selection_endpoints
#print axioms Axiom.two_step_growth_bound
#print axioms Axiom.middle_third_clear
#print axioms Axiom.ordered_two_runners
#print axioms Axiom.two_runners
#print axioms Axiom.harmonic_runners
#print axioms Axiom.Economics.cycle_permutation
#print axioms Axiom.Economics.unenvied_assignment
#print axioms Axiom.Economics.efx_append_minimum
#print axioms Axiom.Economics.efx_common_minimum
#print axioms Axiom.Economics.efx_identical
#print axioms Axiom.residual_pair_iff
#print axioms Axiom.egyptian_from_pair
#print axioms Axiom.square_mod_five
#print axioms Axiom.cuboid_five
#print axioms Axiom.powerCycle_common_neighbours
#print axioms Axiom.ResearchCases.pascal_consecutive_condition
#print axioms Axiom.ResearchCases.pascal_no_four_consecutive
#print axioms Axiom.finite_reversible_constant
#print axioms Axiom.radial_force_linearization
#print axioms Axiom.radial_restoring_iff
#print axioms Axiom.debt_envelope
#print axioms Axiom.competition_box
#print axioms Axiom.competition_persistence
#print axioms Axiom.predictive_worst_corner
#print axioms Axiom.two_channel_both_noisy
#print axioms Axiom.ResearchCases.cover_density
#print axioms Axiom.ResearchCases.prime_window_six
#print axioms Axiom.ResearchCases.prime_window_11_to_14
#print axioms Axiom.ResearchCases.eight_four_even
#print axioms Axiom.ResearchCases.sun_half
#print axioms Axiom.ResearchCases.sun_descent
#print axioms Axiom.ResearchCases.sun_base_exclusion
#print axioms Axiom.ResearchCases.sun_exceptional_zero
#print axioms Axiom.ResearchCases.sun_reduced_iff
#print axioms Axiom.tetra_effects_sic
#print axioms Axiom.qubit_sic_exists
#print axioms Axiom.diagonal_flat
#print axioms Axiom.ame_three_all_dimensions
#print axioms Axiom.Economics.serial_choice
#print axioms Axiom.Economics.efx_one_extra
#print axioms Axiom.Economics.efx_up_to_one_extra
#print axioms Axiom.ResearchCases.sun_abs_bound
#print axioms Axiom.ResearchCases.sun_yz_sign
#print axioms Axiom.ResearchCases.sun_to_nat
#print axioms Axiom.ResearchCases.sun_sign_25
#print axioms Axiom.ResearchCases.sun_even_dot
#print axioms Axiom.ResearchCases.sun_even_reflect
#print axioms Axiom.ResearchCases.sun_sign_even
#print axioms Axiom.ResearchCases.sun_scale_16
#print axioms Axiom.ResearchCases.sun_reduced_16
#print axioms Axiom.ResearchCases.sun_mod_three
#print axioms Axiom.ResearchCases.sun_transfer_B
#print axioms Axiom.ResearchCases.sun_transfer_C
#print axioms Axiom.ResearchCases.sun_transfer
#print axioms Axiom.ResearchCases.sun_window_rep
#print axioms Axiom.ResearchCases.sun_gate_avoids
#print axioms Axiom.ResearchCases.sun_choose_step
#print axioms Axiom.ResearchCases.sun_integer_interval
#print axioms Axiom.ResearchCases.sun_large_choice
#print axioms Axiom.Economics.efx_one_outlier
#print axioms Axiom.Economics.efx_two_agents
#print axioms Axiom.lag_pair_bound
#print axioms Axiom.neutral_path
#print axioms Axiom.two_mode_determinant
#print axioms Axiom.two_mode_identifiable
#print axioms Axiom.two_mode_three_samples_fail
#print axioms Axiom.ResearchCases.sun_check_thirteen
#print axioms Axiom.ResearchCases.sun_residue_table
#print axioms Axiom.ResearchCases.sun_rows_lift
#print axioms Axiom.ResearchCases.sun_factor
#print axioms Axiom.ResearchCases.sun_aligned
#print axioms Axiom.ResearchCases.sun_three_to_class
#print axioms Axiom.ResearchCases.sun_large
#print axioms Axiom.ResearchCases.sun_classification_conditional
#print axioms Axiom.ResearchCases.sun_legendre
#print axioms Axiom.ResearchCases.sun_all_large
#print axioms Axiom.ResearchCases.sun_zero_iff_small
#print axioms Axiom.qutrit_six_counts
#print axioms Axiom.qutrit_flat_cut
#print axioms Axiom.ame_four_qutrit_exists
#print axioms Axiom.tetra_tomography
#print axioms Axiom.dimension_from_modes
#print axioms Axiom.mixing_gain
#print axioms Axiom.mixing_gain_nonnegative
#print axioms Axiom.egyptian_pair_iff
#print axioms Axiom.straus_integer_mordell
#print axioms Axiom.cuboid_odd_leg
#print axioms Axiom.cuboid_odd_edge
#print axioms Axiom.residue_runners
#print axioms Axiom.powerCycle_or_seven
#print axioms Axiom.ResearchCases.cover_overlap
#print axioms Axiom.ResearchCases.pascal_left_mono
#print axioms Axiom.ResearchCases.pascal_gap
#print axioms Axiom.ResearchCases.pascal_nonconsecutive_bounds
#print axioms Axiom.ResearchCases.cube_difference_not_prime
#print axioms Axiom.ResearchCases.cube_multiple_zero
#print axioms Axiom.ResearchCases.odd_cube_counterexamples
#print axioms Axiom.ResearchCases.a084046_disproof
