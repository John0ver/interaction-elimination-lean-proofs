import PaperMath

/-!
Mathematical results and appendix arguments in manuscript order.
Each check prints the type of an existing declaration, including implicit
parameters. It introduces no additional assumptions or proof obligations.
For the result descriptions and links see RESULTS.md.
-/

set_option pp.proofs false

-- Theorem 3.1
#check @PaperMath.Bridge.AllFees.theorem_31
#check @PaperMath.Bridge.AllFees.all_three

-- Theorem 4.1
#check @PaperMath.Bridge.AllFees.theorem_41
#check @PaperMath.Bridge.AllFees.linear_comparison

-- Proposition 4.2
#check @PaperMath.proposition_4_2
#check @PaperMath.proposition_4_2_boundaries

-- Proposition 4.3
#check @PaperMath.proposition_4_3
#check @PaperMath.proposition_4_3_maximum
#check @PaperMath.CellProof.appendix_A21
#check @PaperMath.CellProof.appendix_A22

-- Corollary 4.4
#check @PaperMath.Bridge.AllFees.corollary_44
#check @PaperMath.Bridge.AllFees.equation_45

-- Proposition 4.5
#check @PaperMath.Bridge.ResidualLesson.proposition_45
#check @PaperMath.Bridge.ResidualLesson.hypotheses_46

-- Lemma A.1
#check @PaperMath.appendix_A1
#check @PaperMath.Filtration.matrices

-- Lemma A.2
#check @PaperMath.appendix_A2
#check @PaperMath.CellProof.appendix_A6

-- Lemma A.3
#check @PaperMath.appendix_A3
#check @PaperMath.CellProof.appendix_A9

-- Lemma A.4
#check @PaperMath.appendix_A4
#check @PaperMath.CellProof.appendix_A12

-- A.offset
#check @PaperMath.appendix_A_offset
-- Also used here: PaperMath.Filtration.matrices

-- A.example.masked
#check @PaperMath.appendix_A_example_masked

-- A.example.parity
#check @PaperMath.appendix_A_example_parity

-- A.certificate.properties
#check @PaperMath.appendix_A_certificate_properties
#check @PaperMath.tau_singleton

-- A.rank-deficiency.sum
#check @PaperMath.appendix_A_rank_deficiency_sum
#check @PaperMath.RankSums.appendix_A15

-- A.explicit.constants
#check @PaperMath.appendix_A19
#check @PaperMath.appendix_A17

-- A.regime.sufficient
#check @PaperMath.appendix_A20
#check @PaperMath.appendix_A_regime_sufficient

-- A.single_block_scale
#check @PaperMath.appendix_A_single_block_scale_nat

-- A.bounded_block_scale
#check @PaperMath.RankSums.bounded_width_scale

-- Lemma B.1
#check @PaperMath.Observation.Experiment.Ledger.appendix_B1
#check @PaperMath.Bridge.Residual.appendix_B9

-- Lemma B.2
#check @PaperMath.Bridge.ScriptLaw.appendix_B2
#check @PaperMath.Transcript.Protocol.Rules.appendix_B2

-- Proposition B.3
#check @PaperMath.Observation.Experiment.Ledger.appendix_B3
#check @PaperMath.Bridge.Selection.appendix_B29

-- Proposition B.4
#check @PaperMath.Observation.Experiment.Ledger.appendix_B4

-- Lemma B.5
#check @PaperMath.Bridge.Dual.appendix_B5
#check @PaperMath.Observation.Experiment.appendix_B5

-- Proposition B.6
#check @PaperMath.Bridge.ViewTest.Opening.EndView.actual_lower
#check @PaperMath.BoundedBlock.appendix_B6_upper
#check @PaperMath.Observation.appendix_B59
#check @PaperMath.Bridge.ViewTest.PairLaw.appendix_B49
#check @PaperMath.Bridge.ViewTest.PairLaw.appendix_B50
#check @PaperMath.Bridge.ViewTest.PairLaw.local_bound
#check @PaperMath.Bridge.ViewTest.Opening.EndView.appendix_B51_extended

-- Proposition B.7
#check @PaperMath.Bridge.Nullity.comparison
#check @PaperMath.Observation.Experiment.Ledger.appendix_B7

-- B.future_witness_example
#check @PaperMath.CrossStageWitness.padded_witnesses
#check @PaperMath.CrossStageWitness.appendix_B_future_witness

-- B.positive_fee
#check @PaperMath.Bridge.Before.appendix_B3

-- B.signature_count
#check @PaperMath.Bridge.Arrangements.exact_short

-- Lemma C.1
#check @PaperMath.CandidateVerifier.appendix_C1
#check @PaperMath.CandidateVerifier.appendix_C1_linear_menu

-- Corollary C.2
#check @PaperMath.C2.appendix_C2
#check @PaperMath.C2.appendix_C2_singleton
#check @PaperMath.C2.appendix_C12

-- Lemma D.1
#check @PaperMath.appendix_D1
#check @PaperMath.appendix_D1_singleton

-- Proposition D.2
#check @PaperMath.D2.appendix_D2
#check @PaperMath.Bridge.Limited.bounded_main

-- D.worked_offset_lesson
#check @PaperMath.Bridge.Delayed.appendix_D23
#check @PaperMath.Bridge.Delayed.wrong_cost

-- Proposition E.1
#check @PaperMath.Observation.Experiment.Ledger.appendix_E1
#check @PaperMath.Bridge.EqualLabels.appendix_E6

-- Proposition F.1
#check @PaperMath.Bridge.appendix_F1
#check @PaperMath.Fees.Workflow.proposal_chain

-- Corollary F.2
#check @PaperMath.Bridge.coded
#check @PaperMath.BCH.appendix_F2
#check @PaperMath.Observation.Experiment.Ledger.appendix_F46

-- Corollary F.3
#check @PaperMath.Cubic.appendix_F3
#check @PaperMath.Cubic.Data.appendix_F54

-- F.47.calibration
#check @PaperMath.Bridge.Calibrated.linear_infimum
#check @PaperMath.Calibration.appendix_F47

-- F.1-F.5.deployment
#check @PaperMath.Calibration.Reveal.appendix_N9
#check @PaperMath.Calibration.Reveal.appendix_F5

-- F.literal_baselines
#check @PaperMath.Bridge.Baseline.appendix_F_baselines

-- F.6.dense
#check @PaperMath.Calibration.Reveal.Dense.appendix_F6
#check @PaperMath.Calibration.Reveal.Dense.future_needed

-- F.relative_checks_geometry
#check @PaperMath.Relative.geometry

-- F.relative_checks_parameters
#check @PaperMath.Relative.confidence_limit

-- F.relative_checks_lesson
#check @PaperMath.Relative.explicit_fee

-- F.relative_checks_fee_comparison
#check @PaperMath.Bridge.Baseline.relative_ratios

-- Lemma G.1
#check @PaperMath.appendix_G1
#check @PaperMath.Packing.appendix_G3_G5

-- G.power_checks
#check @PaperMath.appendix_G_power_checks

-- G.root_dependent_balls
#check @PaperMath.appendix_G_root_dependent_balls

-- Proposition H.1
#check @PaperMath.Bridge.Report.appendix_H1
#check @PaperMath.Acquisition.appendix_H2

-- Proposition H.2
#check @PaperMath.Bridge.Private.equality
#check @PaperMath.Bridge.Single.conditional_lower

-- Proposition H.3
#check @PaperMath.Acquisition.proposition_H3
#check @PaperMath.Bridge.Confidence.below_sqrt

-- Corollary H.4
#check @PaperMath.Acquisition.appendix_H4
#check @PaperMath.Bridge.Confidence.necessary_family

-- H.dyadic
#check @PaperMath.Acquisition.Dyadic.outside

-- H.price
#check @PaperMath.Bridge.Price.unbounded
#check @PaperMath.Bridge.Price.vanishing

-- H.singleton_confidence_consequence
#check @PaperMath.Bridge.Private.divergence

-- Proposition I.1
#check @PaperMath.Observation.Experiment.Ledger.appendix_I1
#check @PaperMath.Observation.Experiment.OneBlock.exact_I2

-- Lemma I.2
#check @PaperMath.AddressFunction.appendix_I2

-- I.fixed_record_linear_forms
#check @PaperMath.fixed_record_linear_information
#check @PaperMath.exists_same_record_distinct_linear_value

-- I.majority_simulation
#check @PaperMath.MajoritySimulation.appendix_I_majority_simulation
#check @PaperMath.MajoritySimulation.Tree.path_error

-- I.code_comparison
#check @PaperMath.Bridge.CodeCase.equal_rank_comparison

-- I.parity_observation_bound
#check @PaperMath.Observation.ParityTask.appendix_I_parity
#check @PaperMath.MajoritySimulation.matched_amplification

-- Lemma J.1
#check @PaperMath.Bridge.Full.lemma_J1
#check @PaperMath.Correction.appendix_J7_actual

-- Lemma J.2
#check @PaperMath.Bridge.Full.whole_branch
#check @PaperMath.Correction.appendix_J2

-- Lemma J.3
#check @PaperMath.PowerLocator.appendix_J3
#check @PaperMath.PowerLocator.unique_coefficients

-- Proposition J.4
#check @PaperMath.Observation.Experiment.Ledger.appendix_J4
#check @PaperMath.Observation.Experiment.Ledger.appendix_J44_joint

-- Corollary J.5
#check @PaperMath.Bridge.appendix_J5
#check @PaperMath.Bridge.Full.appendix_J45_threshold

-- J.isolation_strengthening
#check @PaperMath.Complete.appendix_J31_strict
#check @PaperMath.JIsolation.appendix_J32

-- J.partial
#check @PaperMath.Bridge.Full.partial_family

-- J.nonlinear
#check @PaperMath.Fees.Workflow.Presentation.appendix_J37
#check @PaperMath.Complete.appendix_J35

-- J.linear
#check @PaperMath.Fees.Workflow.LinearPresentation.appendix_J42
#check @PaperMath.Observation.Experiment.Ledger.appendix_J41_means

-- J.raw
#check @PaperMath.Bridge.Full.appendix_J24_actual
#check @PaperMath.Bridge.Full.high_comparison

-- J.power
#check @PaperMath.Bridge.Full.power_linear_comparison
#check @PaperMath.Bridge.Full.appendix_J29_actual

-- Lemma K.1
#check @PaperMath.appendix_K1
#check @PaperMath.ResidualChecks.matrix_K8

-- Lemma L.1
#check @PaperMath.Graph.appendix_L1
#check @PaperMath.Graph.equation_L3_boundary

-- Lemma L.2
#check @PaperMath.Graph.appendix_L2
#check @PaperMath.Graph.equation_L7

-- Proposition L.3
#check @PaperMath.Graph.appendix_L3
#check @PaperMath.Bridge.equation_L16

-- Corollary L.4
#check @PaperMath.Graph.appendix_L4
#check @PaperMath.Bridge.equation_L23

-- Lemma L.5
#check @PaperMath.Graph.appendix_L5
#check @PaperMath.Graph.rational_witness_L5

-- Lemma L.6
#check @PaperMath.Bridge.equation_L34
#check @PaperMath.Graph.appendix_L6

-- Lemma L.7
#check @PaperMath.Bridge.equation_L37
#check @PaperMath.Graph.appendix_L7

-- Theorem L.8
#check @PaperMath.Bridge.selected_L46
#check @PaperMath.Graph.appendix_L8

-- L.17 two baseline comparisons
#check @PaperMath.Bridge.equation_L17
#check @PaperMath.Bridge.zero_record_L17

-- L.geometric_confidence_threshold
#check @PaperMath.Bridge.threshold_family

-- Lemma M.1
#check @PaperMath.Bridge.Retention.Source.appendix_M1
#check @PaperMath.RetainedAccounting.appendix_M1_entropy_accounting

-- Remark M.2
#check @PaperMath.Bridge.Advice.appendix_M2

-- Remark M.3
#check @PaperMath.Bridge.Advice.appendix_M3

-- M.noiseless_fractional_verification
#check @PaperMath.NoiselessVerification.appendix_M_noiseless_fractional_verification
#check @PaperMath.NoiselessTape.sound_verifier_lower

-- M.retention_actual_cost_identity
#check @PaperMath.Bridge.Retention.Application.appendix_M4
#check @PaperMath.Bridge.Retention.Application.branches
#check @PaperMath.Bridge.Retention.Boundary.witness
#check @PaperMath.Bridge.Retention.Boundary.strict_height_iff

-- Proposition N.1
#check @PaperMath.Sensors.appendix_N1
#check @PaperMath.LocalParity.appendix_N1

-- Proposition N.2
#check @PaperMath.Bridge.CostTable.appendix_N2

-- Proposition N.3
#check @PaperMath.Bridge.cost_N3
#check @PaperMath.Relational.uniform_limits

-- N.incomparable_records_example
#check @PaperMath.Bridge.Padded.incomparable_N4

-- N.evidence_basis
#check @PaperMath.Bridge.Coordinates.optimum
#check @PaperMath.Sensors.Coupling.evidence_N10

-- N.representation_access_ratios
#check @PaperMath.Bridge.growing_N1
#check @PaperMath.Bridge.initial_N1

-- N.finite_design_minimization
#check @PaperMath.Bridge.finite_N2

-- N.stage_space_equivalence
#check @PaperMath.Bridge.Recode.diagonal_N4
#check @PaperMath.Bridge.Recode.information_N4

-- N.complete_block_corollaries
#check @PaperMath.Bridge.complete_table_members

-- N.summed_rank_envelope
#check @PaperMath.Bridge.rank_N3

-- N.general_code_evaluation
#check @PaperMath.Bridge.code_N3

-- O.binary_distinction
#check @PaperMath.Design.OneBit.exponential
#check @PaperMath.Design.OneBit.workflow_comparison
