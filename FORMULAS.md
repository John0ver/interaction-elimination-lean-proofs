# Numbered equations

This index links 23 main-text and 333 appendix equation numbers to the relevant arguments and Lean declarations. Definitions and assumptions link to results that use them. A declaration can cover several lines of a derivation.

[Overview](README.md) · [Results by section](RESULTS.md) · [Machine-readable index](PAPER_COVERAGE.json)


## Section 2

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (2.1) | 5 | definition | [Theorem 3.1](RESULTS.md#theorem-3-1) | [`expected_ofReal`](PaperMath/Common/BridgeAdmissible.lean#L90)<br>[`value_ofReal`](PaperMath/Common/BridgeAdmissible.lean#L95)<br>[`all_three`](PaperMath/Common/BridgeFeasible.lean#L30) |
| (2.2) | 6 | conclusion | [Theorem 3.1](RESULTS.md#theorem-3-1) | [`equation_22`](PaperMath/Common/BridgeFeasible.lean#L54) |
| (2.3) | 6 | definition | [Lemma A.1](RESULTS.md#lemma-a-1) | [`matrices`](PaperMath/Appendix/AMatrices.lean#L48) |
| (2.4) | 6 | definition | [A.certificate.properties](RESULTS.md#a-certificate-properties) | [`appendix_A_certificate_properties`](PaperMath/Appendix/ACertificateProperties.lean#L65)<br>[`tau_singleton`](PaperMath/Common/CertificateMinimum.lean#L88)<br>[`tau_le_certificate`](PaperMath/Common/CertificateMinimum.lean#L77) |
| (2.5) | 6 | definition | [Lemma A.2](RESULTS.md#lemma-a-2) | [`exists_optimalCell`](PaperMath/Common/GeometricObjectives.lean#L30) |
| (2.6) | 6 | definition | [Lemma A.3](RESULTS.md#lemma-a-3) | [`exists_optimalSubspace`](PaperMath/Common/GeometricObjectives.lean#L62) |
| (2.7) | 6 | definition | [Theorem 3.1](RESULTS.md#theorem-3-1) | [`appendix_A_rank_deficiency_sum`](PaperMath/Appendix/ARankSums.lean#L197)<br>[`theorem_31`](PaperMath/Common/BridgeAllMain.lean#L37) |
| (2.8) | 6 | assumption | [Theorem 3.1](RESULTS.md#theorem-3-1) | [`matched_iff`](PaperMath/Common/BridgeAllMain.lean#L32)<br>[`access_of_regime`](PaperMath/Common/FixedParameters.lean#L71)<br>[`theorem_31`](PaperMath/Common/BridgeAllMain.lean#L37) |

## Section 3

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (3.1) | 7 | conclusion | [Theorem 3.1](RESULTS.md#theorem-3-1) | [`theorem_31`](PaperMath/Common/BridgeAllMain.lean#L37)<br>[`all_three`](PaperMath/Common/BridgeFeasible.lean#L30) |
| (3.2) | 7 | conclusion | [Theorem 3.1](RESULTS.md#theorem-3-1) | [`theorem_31`](PaperMath/Common/BridgeAllMain.lean#L37)<br>[`all_three`](PaperMath/Common/BridgeFeasible.lean#L30) |
| (3.3) | 7 | derivation | [Lemma A.1](RESULTS.md#lemma-a-1) | [`appendix_A1`](PaperMath/Appendix/A1.lean#L21) |
| (3.4) | 8 | example | [D.worked_offset_lesson](RESULTS.md#d-worked-offset-lesson) | [`decode_table`](PaperMath/Appendix/DOffsetExample.lean#L99) |
| (3.5) | 8 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B23`](PaperMath/Common/SignedMeans.lean#L71) |
| (3.6) | 8 | derivation | [M.retention_actual_cost_identity](RESULTS.md#m-retention-actual-cost-identity) | [`appendix_M4`](PaperMath/Common/BridgeRetainApplication.lean#L25) |
| (3.7) | 8 | derivation | [Lemma M.1](RESULTS.md#lemma-m-1) | [`appendix_M1`](PaperMath/Common/BridgeRetainConclusion.lean#L34) |
| (3.8) | 9 | derivation | [Proposition D.2](RESULTS.md#proposition-d-2) | [`geometric_branch`](PaperMath/Common/D2Fee.lean#L12)<br>[`bounded`](PaperMath/Common/BridgeLimitedCells.lean#L28) |

## Section 4

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (4.1) | 10 | conclusion | [Theorem 4.1](RESULTS.md#theorem-4-1) | [`theorem_41`](PaperMath/Common/BridgeAllComplete.lean#L18)<br>[`linear_comparison`](PaperMath/Common/BridgeAllComplete.lean#L43) |
| (4.2) | 10 | conclusion | [Theorem L.8](RESULTS.md#theorem-l-8) | [`appendix_L8`](PaperMath/Appendix/L8.lean#L60)<br>[`selected_L46`](PaperMath/Common/BridgeGraphScale.lean#L16) |
| (4.3) | 11 | conclusion | [Proposition 4.2](RESULTS.md#proposition-4-2) | [`proposition_4_2`](PaperMath/Common/CoordinateCells.lean#L383)<br>[`proposition_4_2_boundaries`](PaperMath/Appendix/CoordinatePropositions.lean#L18) |
| (4.4) | 11 | conclusion | [Proposition 4.3](RESULTS.md#proposition-4-3) | [`proposition_4_3`](PaperMath/Appendix/CoordinatePropositions.lean#L35)<br>[`proposition_4_3_maximum`](PaperMath/Appendix/CoordinatePropositions.lean#L51) |
| (4.5) | 11 | conclusion | [Corollary 4.4](RESULTS.md#corollary-4-4) | [`equation_45`](PaperMath/Common/BridgeAllSeparation.lean#L33)<br>[`corollary_44`](PaperMath/Common/BridgeAllSeparation.lean#L51) |
| (4.6) | 12 | assumption | [Proposition 4.5](RESULTS.md#proposition-4-5) | [`hypotheses_46`](PaperMath/Common/BridgeKBranches.lean#L64) |
| (4.7) | 12 | conclusion | [Proposition 4.5](RESULTS.md#proposition-4-5) | [`proposition_45`](PaperMath/Common/BridgeKConclusion.lean#L17) |

## Appendix A

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (A.1) | 18 | derivation | [Lemma A.1](RESULTS.md#lemma-a-1) | [`matrices`](PaperMath/Appendix/AMatrices.lean#L48) |
| (A.2) | 18 | derivation | [Lemma A.1](RESULTS.md#lemma-a-1) | [`appendix_A1`](PaperMath/Appendix/A1.lean#L21) |
| (A.3) | 18 | definition | [A.offset](RESULTS.md#a-offset) | [`matrices`](PaperMath/Appendix/AMatrices.lean#L48)<br>[`appendix_A_offset`](PaperMath/Appendix/AOffset.lean#L98) |
| (A.4) | 19 | derivation | [A.certificate.properties](RESULTS.md#a-certificate-properties) | [`tau_saturated`](PaperMath/Appendix/ACertificateProperties.lean#L47)<br>[`appendix_A_certificate_properties`](PaperMath/Appendix/ACertificateProperties.lean#L65) |
| (A.5) | 19 | conclusion | [Lemma A.2](RESULTS.md#lemma-a-2) | [`appendix_A2`](PaperMath/Appendix/A2.lean#L18) |
| (A.6) | 19 | derivation | [Lemma A.2](RESULTS.md#lemma-a-2) | [`appendix_A6`](PaperMath/Appendix/AEntropySteps.lean#L67) |
| (A.7) | 19 | conclusion | [Lemma A.3](RESULTS.md#lemma-a-3) | [`appendix_A3_lower_and_comparison`](PaperMath/Common/GeometricLowerBound.lean#L80)<br>[`appendix_A3`](PaperMath/Appendix/A3.lean#L16) |
| (A.8) | 19 | conclusion | [Lemma A.3](RESULTS.md#lemma-a-3) | [`appendix_A3`](PaperMath/Appendix/A3.lean#L16)<br>[`geometricF_complete_upper`](PaperMath/Appendix/GPowerConstruction.lean#L26)<br>[`geometricG_complete_upper`](PaperMath/Appendix/GPowerConstruction.lean#L14)<br>[`geometricF_of_card_one`](PaperMath/Common/CubeGeometry.lean#L47) |
| (A.9) | 20 | derivation | [Lemma A.3](RESULTS.md#lemma-a-3) | [`appendix_A9`](PaperMath/Appendix/ACellSteps.lean#L29) |
| (A.10) | 20 | conclusion | [Lemma A.4](RESULTS.md#lemma-a-4) | [`appendix_A4_lifting`](PaperMath/Common/CoordinateLifting.lean#L230) |
| (A.11) | 20 | conclusion | [Lemma A.4](RESULTS.md#lemma-a-4) | [`appendix_A4`](PaperMath/Appendix/A4.lean#L15)<br>[`appendix_A4_lifting`](PaperMath/Common/CoordinateLifting.lean#L230) |
| (A.12) | 20 | derivation | [Lemma A.4](RESULTS.md#lemma-a-4) | [`appendix_A12`](PaperMath/Appendix/ACellSteps.lean#L39) |
| (A.13) | 21 | definition | [A.rank-deficiency.sum](RESULTS.md#a-rank-deficiency-sum) | [`appendix_A_rank_deficiency_sum`](PaperMath/Appendix/ARankSums.lean#L197)<br>[`appendix_A14`](PaperMath/Appendix/ARankDetails.lean#L25)<br>[`appendix_A15`](PaperMath/Appendix/ARankDetails.lean#L52) |
| (A.14) | 21 | derivation | [A.rank-deficiency.sum](RESULTS.md#a-rank-deficiency-sum) | [`appendix_A14`](PaperMath/Appendix/ARankDetails.lean#L25) |
| (A.15) | 21 | derivation | [A.rank-deficiency.sum](RESULTS.md#a-rank-deficiency-sum) | [`appendix_A15`](PaperMath/Appendix/ARankDetails.lean#L52) |
| (A.16) | 21 | derivation | [A.rank-deficiency.sum](RESULTS.md#a-rank-deficiency-sum) | [`appendix_A_rank_deficiency_sum`](PaperMath/Appendix/ARankSums.lean#L197) |
| (A.17) | 21 | derivation | [A.explicit.constants](RESULTS.md#a-explicit-constants) | [`appendix_A17`](PaperMath/Appendix/AExplicitConstants.lean#L42) |
| (A.18) | 21 | derivation | [A.explicit.constants](RESULTS.md#a-explicit-constants) | [`appendix_A18`](PaperMath/Appendix/AExplicitConstants.lean#L127) |
| (A.19) | 21 | conclusion | [A.explicit.constants](RESULTS.md#a-explicit-constants) | [`appendix_A19`](PaperMath/Appendix/AExplicitConstants.lean#L193) |
| (A.20) | 21 | derivation | [A.regime.sufficient](RESULTS.md#a-regime-sufficient) | [`appendix_A20`](PaperMath/Appendix/AConfidence.lean#L63) |
| (A.21) | 22 | construction | [Proposition 4.3](RESULTS.md#proposition-4-3) | [`appendix_A21`](PaperMath/Appendix/ASystematic.lean#L48) |
| (A.22) | 22 | derivation | [Proposition 4.3](RESULTS.md#proposition-4-3) | [`appendix_A22`](PaperMath/Appendix/ASliceCosts.lean#L55) |

## Appendix B

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (B.1) | 23 | definition | [B.positive_fee](RESULTS.md#b-positive-fee) | [`event_iff`](PaperMath/Common/BridgeBeforeEvent.lean#L51)<br>[`project_E₀`](PaperMath/Common/BridgeBeforeEvent.lean#L63)<br>[`first_free`](PaperMath/Common/SignatureEvents.lean#L97) |
| (B.2) | 23 | derivation | [B.positive_fee](RESULTS.md#b-positive-fee) | [`appendix_B2`](PaperMath/Common/BridgeBeforeComparison.lean#L23) |
| (B.3) | 23 | derivation | [B.positive_fee](RESULTS.md#b-positive-fee) | [`appendix_B3`](PaperMath/Common/BridgeBeforeFee.lean#L36) |
| (B.4) | 23 | derivation | [B.signature_count](RESULTS.md#b-signature-count) | [`appendix_B4`](PaperMath/Common/SignatureLog.lean#L44) |
| (B.5) | 23 | derivation | [B.signature_count](RESULTS.md#b-signature-count) | [`appendix_B5`](PaperMath/Common/SignatureCounting.lean#L91) |
| (B.6) | 24 | conclusion | [Lemma B.1](RESULTS.md#lemma-b-1) | [`appendix_B1`](PaperMath/Appendix/B1.lean#L79) |
| (B.7) | 24 | derivation | [Lemma B.1](RESULTS.md#lemma-b-1) | [`appendix_B7`](PaperMath/Appendix/B1Geometry.lean#L42)<br>[`appendix_B7_sum`](PaperMath/Appendix/B1Geometry.lean#L68) |
| (B.8) | 24 | derivation | [Lemma B.1](RESULTS.md#lemma-b-1) | [`appendix_B8`](PaperMath/Common/BridgeKernelChange.lean#L46) |
| (B.9) | 24 | derivation | [Lemma B.1](RESULTS.md#lemma-b-1) | [`appendix_B9`](PaperMath/Common/BridgeKernelChain.lean#L38) |
| (B.10) | 25 | derivation | [Lemma B.2](RESULTS.md#lemma-b-2) | [`q_le_alpha`](PaperMath/Common/TranscriptComparison.lean#L135)<br>[`appendix_B2`](PaperMath/Common/BridgeScriptActual.lean#L21) |
| (B.11) | 25 | derivation | [Lemma B.2](RESULTS.md#lemma-b-2) | [`signed_comparison`](PaperMath/Common/BridgeScriptProjected.lean#L56)<br>[`appendix_B2`](PaperMath/Common/BridgeScriptActual.lean#L21)<br>[`appendix_B2_matrix`](PaperMath/Appendix/B2LinearRecord.lean#L59) |
| (B.12) | 26 | definition | [Lemma B.2](RESULTS.md#lemma-b-2) | [`compatible_meas`](PaperMath/Common/BridgeScriptLaw.lean#L52)<br>[`measurableSet_compatible`](PaperMath/Common/TranscriptMeasurability.lean#L192)<br>[`q_le_alpha`](PaperMath/Common/TranscriptComparison.lean#L135) |
| (B.13) | 26 | derivation | [Lemma B.2](RESULTS.md#lemma-b-2) | [`appendix_B13`](PaperMath/Common/BridgeScriptLaw.lean#L71) |
| (B.14) | 26 | derivation | [Lemma B.2](RESULTS.md#lemma-b-2) | [`appendix_B14`](PaperMath/Common/BridgeScriptDomination.lean#L28) |
| (B.15) | 27 | derivation | [Lemma B.2](RESULTS.md#lemma-b-2) | [`appendix_B15`](PaperMath/Common/BridgeScriptFailure.lean#L22) |
| (B.16) | 27 | derivation | [Lemma B.2](RESULTS.md#lemma-b-2) | [`appendix_B16`](PaperMath/Common/BridgeScriptProjected.lean#L37) |
| (B.17) | 27 | assumption | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B3`](PaperMath/Appendix/B3.lean#L64) |
| (B.18) | 27 | conclusion | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B3`](PaperMath/Appendix/B3.lean#L64)<br>[`low_fee_contradiction`](PaperMath/Appendix/B3.lean#L37) |
| (B.19) | 27 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B19`](PaperMath/Appendix/BPositiveFee.lean#L93) |
| (B.20) | 27 | definition | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B20`](PaperMath/Common/BridgeSelection.lean#L48) |
| (B.21) | 27 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B21`](PaperMath/Common/ShortRetention.lean#L77) |
| (B.22) | 28 | definition | [Proposition B.3](RESULTS.md#proposition-b-3) | [`thresholdCell_root`](PaperMath/Common/RecordCells.lean#L75)<br>[`recordCell_saturated`](PaperMath/Common/RecordCells.lean#L20) |
| (B.23) | 28 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B23`](PaperMath/Common/SignedMeans.lean#L71) |
| (B.24) | 28 | definition | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B24`](PaperMath/Common/SignedMeans.lean#L90) |
| (B.25) | 28 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`PaperMath.Interactive.appendix_B25`](PaperMath/Common/InteractiveParameters.lean#L39)<br>[`Bridge.ShortBound.appendix_B25`](PaperMath/Common/BridgeShortBound.lean#L40) |
| (B.26) | 28 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`PaperMath.Interactive.appendix_B26`](PaperMath/Common/InteractiveParameters.lean#L59)<br>[`Bridge.ShortBound.appendix_B26`](PaperMath/Common/BridgeShortBound.lean#L46) |
| (B.27) | 28 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B27`](PaperMath/Common/InteractiveParameters.lean#L67) |
| (B.28) | 28 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B28`](PaperMath/Common/InteractiveParameters.lean#L77) |
| (B.29) | 28 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`Experiment.Ledger.appendix_B29`](PaperMath/Common/RetainedTower.lean#L97)<br>[`Bridge.Selection.appendix_B29`](PaperMath/Common/BridgeKept.lean#L62) |
| (B.30) | 28 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B30`](PaperMath/Common/InteractiveAccounting.lean#L70) |
| (B.31) | 28 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B31`](PaperMath/Common/InteractiveAccounting.lean#L77) |
| (B.32) | 29 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B32`](PaperMath/Common/InteractiveAccounting.lean#L88) |
| (B.33) | 29 | derivation | [Proposition B.3](RESULTS.md#proposition-b-3) | [`appendix_B33`](PaperMath/Common/InteractiveNumerics.lean#L42) |
| (B.34) | 29 | conclusion | [Proposition B.4](RESULTS.md#proposition-b-4) | [`appendix_B4`](PaperMath/Appendix/B4.lean#L14) |
| (B.35) | 29 | definition | [Lemma B.5](RESULTS.md#lemma-b-5) | [`Bridge.Dual.appendix_B5`](PaperMath/Common/BridgeDualConclusion.lean#L64)<br>[`Observation.Experiment.appendix_B5`](PaperMath/Appendix/B5.lean#L80) |
| (B.36) | 30 | derivation | [Lemma B.5](RESULTS.md#lemma-b-5) | [`appendix_B36`](PaperMath/Common/BridgeDualConclusion.lean#L51) |
| (B.37) | 30 | derivation | [Lemma B.5](RESULTS.md#lemma-b-5) | [`Observation.Experiment.appendix_B37`](PaperMath/Appendix/B5.lean#L65)<br>[`Bridge.Dual.appendix_B37`](PaperMath/Common/BridgeDualChain.lean#L28) |
| (B.38) | 31 | assumption | [Proposition B.6](RESULTS.md#proposition-b-6) | [`actual_lower`](PaperMath/Common/BridgeViewAllLower.lean#L85)<br>[`short_bound`](PaperMath/Common/BridgeShort.lean#L20) |
| (B.39) | 31 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B39`](PaperMath/Common/PaidEntropy.lean#L69) |
| (B.40) | 32 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B40`](PaperMath/Common/ViewRefinement.lean#L101) |
| (B.41) | 32 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B41`](PaperMath/Common/ViewRefinement.lean#L105) |
| (B.42) | 32 | definition | [Proposition B.6](RESULTS.md#proposition-b-6) | [`weighted_entropy`](PaperMath/Common/BridgeViewEntropyBits.lean#L35)<br>[`starting_entropy`](PaperMath/Common/BridgeViewEntropyBits.lean#L55)<br>[`entropy_lower`](PaperMath/Common/BridgeViewBudget.lean#L53) |
| (B.43) | 32 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B43`](PaperMath/Common/ViewChain.lean#L25) |
| (B.44) | 32 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B44`](PaperMath/Common/ViewSplit.lean#L57) |
| (B.45) | 32 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B45`](PaperMath/Common/ViewSplit.lean#L63) |
| (B.46) | 32 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B46`](PaperMath/Common/ViewChain.lean#L37) |
| (B.47) | 32 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B47`](PaperMath/Common/MinorityEntropy.lean#L94) |
| (B.48) | 32 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`heavy`](PaperMath/Common/BridgeViewPairMass.lean#L70)<br>[`remainder`](PaperMath/Common/BridgeViewPairShare.lean#L36)<br>[`appendix_B48`](PaperMath/Common/StartTest.lean#L69) |
| (B.49) | 33 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`ViewTest.PairLaw.appendix_B49`](PaperMath/Common/BridgeViewPairChain.lean#L47)<br>[`count_exact`](PaperMath/Common/BridgeViewPairExact.lean#L82)<br>[`actual_free`](PaperMath/Common/BridgeViewPairActual.lean#L71)<br>[`marginal_discount`](PaperMath/Common/BridgeViewPairChain.lean#L67)<br>[`Observation.Experiment.appendix_B49`](PaperMath/Common/StartTest.lean#L43) |
| (B.50) | 33 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`ViewTest.PairLaw.appendix_B50`](PaperMath/Common/BridgeViewPairChain.lean#L75)<br>[`infinite_at_zero`](PaperMath/Common/BridgeViewPairExact.lean#L101)<br>[`Observation.View.appendix_B50`](PaperMath/Common/StartTest.lean#L78) |
| (B.51) | 33 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B51_extended`](PaperMath/Common/BridgeViewExtended.lean#L54)<br>[`zero_view`](PaperMath/Common/BridgeViewExtended.lean#L68)<br>[`local_bound`](PaperMath/Common/BridgeViewPairLower.lean#L25)<br>[`integral_charge`](PaperMath/Common/BridgeViewPairIntegral.lean#L26)<br>[`error_share`](PaperMath/Common/BridgeViewPairShare.lean#L60)<br>[`Observation.View.appendix_B51`](PaperMath/Common/StartTest.lean#L85)<br>[`Opening.EndView.appendix_B51`](PaperMath/Common/BridgeViewAllLower.lean#L32) |
| (B.52) | 34 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B52_paid`](PaperMath/Appendix/B6Views.lean#L16)<br>[`appendix_B52_failure`](PaperMath/Appendix/B6Views.lean#L50)<br>[`appendix_B52_calls`](PaperMath/Appendix/B6Views.lean#L77)<br>[`appendix_B52`](PaperMath/Common/BridgeViewAllTotals.lean#L43) |
| (B.53) | 34 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B53`](PaperMath/Common/StartNumerics.lean#L13) |
| (B.54) | 34 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B54`](PaperMath/Common/StartIntegral.lean#L64) |
| (B.55) | 34 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B55`](PaperMath/Common/StartNumerics.lean#L29) |
| (B.56) | 34 | conclusion | [Proposition B.6](RESULTS.md#proposition-b-6) | [`Observation.View.appendix_B56`](PaperMath/Common/StartNumerics.lean#L61)<br>[`Opening.EndView.appendix_B56`](PaperMath/Common/BridgeViewAllLower.lean#L54) |
| (B.57) | 34 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`coordinate_error_bound`](PaperMath/Common/BoundedBlockNumerics.lean#L45) |
| (B.58) | 34 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`samples_bounds`](PaperMath/Common/BoundedBlockNumerics.lean#L73)<br>[`short_bound`](PaperMath/Common/BridgeShort.lean#L20) |
| (B.59) | 35 | derivation | [Proposition B.6](RESULTS.md#proposition-b-6) | [`appendix_B59`](PaperMath/Appendix/B6Lower.lean#L53) |
| (B.60) | 35 | assumption | [Proposition B.7](RESULTS.md#proposition-b-7) | [`nullity_sufficient`](PaperMath/Appendix/B7.lean#L17)<br>[`nullity_regime`](PaperMath/Appendix/B7.lean#L25) |
| (B.61) | 35 | conclusion | [Proposition B.7](RESULTS.md#proposition-b-7) | [`appendix_B7`](PaperMath/Appendix/B7.lean#L42)<br>[`lower`](PaperMath/Common/BridgeNullity.lean#L17) |

## Appendix C

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (C.1) | 35 | assumption | [Lemma C.1](RESULTS.md#lemma-c-1) | [`appendix_C1`](PaperMath/Appendix/C1.lean#L43)<br>[`exists_dyadic_certificate_distribution`](PaperMath/Common/CertificateSampling.lean#L119) |
| (C.2) | 36 | derivation | [Lemma C.1](RESULTS.md#lemma-c-1) | [`appendix_C2_rounding`](PaperMath/Common/CandidateDraw.lean#L48) |
| (C.3) | 36 | definition | [Lemma C.1](RESULTS.md#lemma-c-1) | [`test_cap`](PaperMath/Common/CandidateThresholds.lean#L22)<br>[`upper_iff`](PaperMath/Common/CandidateRatio.lean#L23)<br>[`lower_iff`](PaperMath/Common/CandidateRatio.lean#L28) |
| (C.4) | 36 | derivation | [Lemma C.1](RESULTS.md#lemma-c-1) | [`drift_bounds`](PaperMath/Common/BSCNumerics.lean#L48)<br>[`matching_step_mean`](PaperMath/Common/FiniteBSCStopping.lean#L235)<br>[`opposite_step_mean`](PaperMath/Common/FiniteBSCStopping.lean#L239) |
| (C.5) | 36 | derivation | [Lemma C.1](RESULTS.md#lemma-c-1) | [`lower_tail_at_bitTestCap`](PaperMath/Common/BSCTail.lean#L63)<br>[`finite_opposite_tail`](PaperMath/Common/BSCFiniteTail.lean#L16) |
| (C.6) | 36 | derivation | [Lemma C.1](RESULTS.md#lemma-c-1) | [`bitTest_overshoot`](PaperMath/Common/FiniteBSCStopping.lean#L243) |
| (C.7) | 37 | derivation | [Lemma C.1](RESULTS.md#lemma-c-1) | [`matching_bitTest_duration_le`](PaperMath/Common/FiniteBSCStopping.lean#L252)<br>[`matching_bitTest_expected_calls_le`](PaperMath/Common/FiniteBSCStopping.lean#L368) |
| (C.8) | 37 | derivation | [Lemma C.1](RESULTS.md#lemma-c-1) | [`opposite_bitTest_duration_le`](PaperMath/Common/FiniteBSCStopping.lean#L269)<br>[`opposite_bitTest_expected_calls_le`](PaperMath/Common/FiniteBSCStopping.lean#L377) |
| (C.9) | 37 | derivation | [Lemma C.1](RESULTS.md#lemma-c-1) | [`exists_dyadic_certificate_distribution`](PaperMath/Common/CertificateSampling.lean#L119)<br>[`trial_oppositeMass`](PaperMath/Common/CandidateVerifier.lean#L98) |
| (C.10) | 37 | derivation | [Lemma C.1](RESULTS.md#lemma-c-1) | [`false_acceptance_power_le`](PaperMath/Common/CandidateTrials.lean#L165)<br>[`verifier_false_acceptance_le`](PaperMath/Common/CandidateVerifier.lean#L209)<br>[`appendix_C1`](PaperMath/Appendix/C1.lean#L43) |
| (C.11) | 37 | derivation | [Lemma C.1](RESULTS.md#lemma-c-1) | [`expected_opposite_reached_le`](PaperMath/Common/CandidateTrials.lean#L118)<br>[`verifier_expected_calls_le`](PaperMath/Common/CandidateVerifier.lean#L161)<br>[`appendix_C1_linear_menu`](PaperMath/Appendix/C1.lean#L91) |
| (C.12) | 37 | conclusion | [Corollary C.2](RESULTS.md#corollary-c-2) | [`appendix_C12`](PaperMath/Common/C2Draws.lean#L51) |
| (C.13) | 38 | definition | [Corollary C.2](RESULTS.md#corollary-c-2) | [`verificationHeight_error`](PaperMath/Common/C2Thresholds.lean#L33)<br>[`thresholds`](PaperMath/Common/C2Powers.lean#L32) |
| (C.14) | 38 | derivation | [Corollary C.2](RESULTS.md#corollary-c-2) | [`verificationHeight_le_seven_L`](PaperMath/Common/C2Thresholds.lean#L70)<br>[`fallback_log_le_four_L`](PaperMath/Common/C2Thresholds.lean#L117) |
| (C.15) | 38 | definition | [Corollary C.2](RESULTS.md#corollary-c-2) | [`majoritySamples_odd`](PaperMath/Common/C2Numerics.lean#L16)<br>[`majoritySamples_error`](PaperMath/Common/C2Numerics.lean#L62)<br>[`thresholds`](PaperMath/Common/C2Powers.lean#L32) |

## Appendix D

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (D.1) | 39 | construction | [Lemma D.1](RESULTS.md#lemma-d-1) | [`independent_miss`](PaperMath/Common/TranslateProbability.lean#L42)<br>[`union`](PaperMath/Common/TranslateProbability.lean#L47)<br>[`appendix_D1`](PaperMath/Appendix/D1.lean#L108) |
| (D.2) | 39 | example | [D.worked_offset_lesson](RESULTS.md#d-worked-offset-lesson) | [`record_formula`](PaperMath/Appendix/DOffsetExample.lean#L59)<br>[`matrix_eq`](PaperMath/Common/BridgeOffsetMatrix.lean#L37)<br>[`actual_record`](PaperMath/Common/BridgeOffsetMatrix.lean#L44) |
| (D.3) | 39 | example | [D.worked_offset_lesson](RESULTS.md#d-worked-offset-lesson) | [`decode_table`](PaperMath/Appendix/DOffsetExample.lean#L99)<br>[`decode_cardinalities`](PaperMath/Appendix/DOffsetExample.lean#L114)<br>[`appendix_D23`](PaperMath/Common/BridgeOffsetCell.lean#L28) |
| (D.4) | 40 | derivation | [Proposition D.2](RESULTS.md#proposition-d-2) | [`geometric_initial_lesson`](PaperMath/Common/GeometricInitialLesson.lean#L35)<br>[`geometric_initial_procedure`](PaperMath/Appendix/D2.lean#L141) |
| (D.5) | 40 | derivation | [Proposition D.2](RESULTS.md#proposition-d-2) | [`proposal_fee_bound`](PaperMath/Appendix/D2.lean#L97)<br>[`geometric_branch`](PaperMath/Common/D2Fee.lean#L12) |

## Appendix E

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (E.1) | 41 | definition | [Proposition E.1](RESULTS.md#proposition-e-1) | [`appendix_E1`](PaperMath/Common/BridgeLabelGeometry.lean#L34) |
| (E.2) | 41 | derivation | [Proposition E.1](RESULTS.md#proposition-e-1) | [`appendix_E2`](PaperMath/Common/BridgeLabelChain.lean#L40) |
| (E.3) | 41 | derivation | [Proposition E.1](RESULTS.md#proposition-e-1) | [`appendix_E3`](PaperMath/Common/BridgeLabelGeometry.lean#L52) |
| (E.4) | 42 | derivation | [Proposition E.1](RESULTS.md#proposition-e-1) | [`appendix_E4`](PaperMath/Common/BridgeLabelLength.lean#L61) |
| (E.5) | 42 | derivation | [Proposition E.1](RESULTS.md#proposition-e-1) | [`appendix_E5`](PaperMath/Common/BridgeLabelAverage.lean#L44)<br>[`appendix_E1_communication_lower`](PaperMath/Appendix/E1Communication.lean#L108) |
| (E.6) | 42 | conclusion | [Proposition E.1](RESULTS.md#proposition-e-1) | [`Bridge.EqualLabels.appendix_E6`](PaperMath/Common/BridgeLabelSum.lean#L31)<br>[`Experiment.Ledger.appendix_E6`](PaperMath/Appendix/E1.lean#L43) |

## Appendix F

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (F.1) | 43 | definition | [F.1-F.5.deployment](RESULTS.md#f-1-f-5-deployment) | [`ceil_bounds`](PaperMath/Common/CalibrationScale.lean#L27)<br>[`s_iff`](PaperMath/Appendix/FCalibrationParameters.lean#L22)<br>[`s_minimal`](PaperMath/Appendix/FCalibrationParameters.lean#L33)<br>[`Q_span`](PaperMath/Common/CalibrationReveal.lean#L28) |
| (F.2) | 44 | derivation | [F.1-F.5.deployment](RESULTS.md#f-1-f-5-deployment) | [`appendix_F2`](PaperMath/Common/CalibrationReveal.lean#L68) |
| (F.3) | 44 | definition | [F.1-F.5.deployment](RESULTS.md#f-1-f-5-deployment) | [`appendix_F3`](PaperMath/Appendix/FCalibrationParameters.lean#L39) |
| (F.4) | 44 | derivation | [F.1-F.5.deployment](RESULTS.md#f-1-f-5-deployment) | [`appendix_F4`](PaperMath/Common/CalibrationScale.lean#L50) |
| (F.5) | 44 | derivation | [F.1-F.5.deployment](RESULTS.md#f-1-f-5-deployment) | [`appendix_F5`](PaperMath/Common/CalibrationScale.lean#L70) |
| (F.6) | 45 | example | [F.6.dense](RESULTS.md#f-6-dense) | [`appendix_F6`](PaperMath/Appendix/FDense.lean#L16)<br>[`future_needed`](PaperMath/Appendix/FDense.lean#L62) |
| (F.7) | 45 | derivation | [F.relative_checks_geometry](RESULTS.md#f-relative-checks-geometry) | [`even`](PaperMath/Common/RelativeRecord.lean#L56)<br>[`first`](PaperMath/Common/RelativeStage.lean#L77) |
| (F.8) | 45 | derivation | [F.relative_checks_geometry](RESULTS.md#f-relative-checks-geometry) | [`phi_lower`](PaperMath/Common/RelativeGeometry.lean#L41)<br>[`psi_upper`](PaperMath/Common/RelativeGeometry.lean#L51)<br>[`geometry`](PaperMath/Common/RelativeGeometry.lean#L84) |
| (F.9) | 45 | definition | [F.relative_checks_parameters](RESULTS.md#f-relative-checks-parameters) | [`parameter_scale`](PaperMath/Common/RelativePrices.lean#L32)<br>[`scale_condition`](PaperMath/Common/RelativePrices.lean#L43) |
| (F.10) | 45 | definition | [F.relative_checks_parameters](RESULTS.md#f-relative-checks-parameters) | [`parameter_values`](PaperMath/Common/RelativePrices.lean#L15)<br>[`matched_job`](PaperMath/Common/RelativePrices.lean#L63) |
| (F.11) | 45 | derivation | [F.relative_checks_parameters](RESULTS.md#f-relative-checks-parameters) | [`parameter_values`](PaperMath/Common/RelativePrices.lean#L15)<br>[`matched_job`](PaperMath/Common/RelativePrices.lean#L63) |
| (F.12) | 45 | derivation | [F.relative_checks_parameters](RESULTS.md#f-relative-checks-parameters) | [`scale_condition`](PaperMath/Common/RelativePrices.lean#L43)<br>[`confidence_requirements`](PaperMath/Common/RelativePrices.lean#L51)<br>[`regime`](PaperMath/Common/RelativePrices.lean#L65) |
| (F.13) | 46 | derivation | [F.relative_checks_lesson](RESULTS.md#f-relative-checks-lesson) | [`size`](PaperMath/Common/BCHRank.lean#L81)<br>[`checks_cost`](PaperMath/Common/BCHSpace.lean#L41)<br>[`cost`](PaperMath/Common/BCHRank.lean#L92) |
| (F.14) | 46 | construction | [F.relative_checks_lesson](RESULTS.md#f-relative-checks-lesson) | [`first_even`](PaperMath/Common/RelativeFirst.lean#L20)<br>[`first_syndrome`](PaperMath/Common/RelativeFirst.lean#L37)<br>[`first_label`](PaperMath/Common/RelativeLabels.lean#L15) |
| (F.15) | 46 | construction | [F.relative_checks_lesson](RESULTS.md#f-relative-checks-lesson) | [`first_nonneg`](PaperMath/Common/RelativeFirst.lean#L47)<br>[`first_mass`](PaperMath/Common/RelativeFirst.lean#L52)<br>[`first_certificate`](PaperMath/Common/RelativeFirst.lean#L55)<br>[`affine_weights`](PaperMath/Common/RelativeWeights.lean#L33) |
| (F.16) | 46 | construction | [F.relative_checks_lesson](RESULTS.md#f-relative-checks-lesson) | [`later_label`](PaperMath/Common/RelativeLabels.lean#L23)<br>[`unmask`](PaperMath/Common/RelativeLabels.lean#L32)<br>[`current_syndrome`](PaperMath/Common/RelativeLabels.lean#L39) |
| (F.17) | 46 | derivation | [F.relative_checks_lesson](RESULTS.md#f-relative-checks-lesson) | [`total_eq`](PaperMath/Common/RelativeWeights.lean#L51)<br>[`mass_bound`](PaperMath/Common/RelativeWeights.lean#L63)<br>[`aggregate`](PaperMath/Common/RelativeWeights.lean#L67) |
| (F.18) | 46 | derivation | [F.relative_checks_lesson](RESULTS.md#f-relative-checks-lesson) | [`actual_fee`](PaperMath/Common/RelativeExecution.lean#L35)<br>[`expected_calls`](PaperMath/Common/RelativeChain.lean#L141)<br>[`explicit_count`](PaperMath/Common/RelativeExplicit.lean#L79) |
| (F.19) | 47 | derivation | [F.relative_checks_lesson](RESULTS.md#f-relative-checks-lesson) | [`cost_terms`](PaperMath/Common/RelativeExecution.lean#L57) |
| (F.20) | 47 | conclusion | [F.relative_checks_fee_comparison](RESULTS.md#f-relative-checks-fee-comparison) | [`direct`](PaperMath/Common/RelativeComparison.lean#L34)<br>[`infima`](PaperMath/Common/RelativeComparison.lean#L50)<br>[`relative`](PaperMath/Common/BridgeRelative.lean#L37) |
| (F.21) | 47 | derivation | [F.relative_checks_fee_comparison](RESULTS.md#f-relative-checks-fee-comparison) | [`interactive`](PaperMath/Common/RelativeComparison.lean#L16)<br>[`infima`](PaperMath/Common/RelativeComparison.lean#L50) |
| (F.22) | 47 | derivation | [F.relative_checks_fee_comparison](RESULTS.md#f-relative-checks-fee-comparison) | [`complete_le`](PaperMath/Common/RelativeGeometry.lean#L61)<br>[`packing`](PaperMath/Common/RelativeGeometry.lean#L69) |
| (F.23) | 47 | conclusion | [F.relative_checks_fee_comparison](RESULTS.md#f-relative-checks-fee-comparison) | [`linear`](PaperMath/Common/RelativeComparison.lean#L25)<br>[`infima`](PaperMath/Common/RelativeComparison.lean#L50)<br>[`relative`](PaperMath/Common/BridgeRelative.lean#L37) |
| (F.24) | 48 | derivation | [Corollary 4.4](RESULTS.md#corollary-4-4) | [`single_geometry`](PaperMath/Common/BCHMaskedGeometry.lean#L19)<br>[`cost`](PaperMath/Common/BCHRank.lean#L92) |
| (F.25) | 49 | definition | [Proposition F.1](RESULTS.md#proposition-f-1) | [`appendix_F27`](PaperMath/Common/FixedLower.lean#L52)<br>[`appendix_F1`](PaperMath/Common/BridgeFixed.lean#L26) |
| (F.26) | 49 | assumption | [Proposition F.1](RESULTS.md#proposition-f-1) | [`regime_F26`](PaperMath/Common/FixedParameters.lean#L78)<br>[`appendix_F1`](PaperMath/Common/BridgeFixed.lean#L26) |
| (F.27) | 50 | conclusion | [Proposition F.1](RESULTS.md#proposition-f-1) | [`appendix_F27`](PaperMath/Common/FixedLower.lean#L52) |
| (F.28) | 50 | derivation | [Proposition F.1](RESULTS.md#proposition-f-1) | [`appendix_F28`](PaperMath/Common/BCHLift.lean#L59) |
| (F.29) | 50 | derivation | [Proposition F.1](RESULTS.md#proposition-f-1) | [`appendix_F29`](PaperMath/Common/LinearCharges.lean#L69) |
| (F.30) | 51 | derivation | [Proposition F.1](RESULTS.md#proposition-f-1) | [`appendix_F30`](PaperMath/Common/FixedAbsorb.lean#L19) |
| (F.31) | 51 | derivation | [Proposition F.1](RESULTS.md#proposition-f-1) | [`appendix_F31`](PaperMath/Common/FixedLower.lean#L15) |
| (F.32) | 51 | construction | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F32`](PaperMath/Common/BCHRank.lean#L95) |
| (F.33) | 51 | construction | [Corollary F.2](RESULTS.md#corollary-f-2) | [`independent`](PaperMath/Common/MaskedRecords.lean#L74)<br>[`knowledge`](PaperMath/Common/MaskedRecords.lean#L90)<br>[`remove_offset`](PaperMath/Common/MaskedLesson.lean#L50) |
| (F.34) | 51 | definition | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F42`](PaperMath/Common/BCHPrices.lean#L61)<br>[`code_confidence`](PaperMath/Appendix/FCodeConfidence.lean#L17) |
| (F.35) | 51 | definition | [Corollary F.2](RESULTS.md#corollary-f-2) | [`inputs`](PaperMath/Common/BCHPrices.lean#L21)<br>[`code_prices`](PaperMath/Appendix/FCodeConfidence.lean#L53) |
| (F.36) | 52 | conclusion | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F36`](PaperMath/Common/BCHExecution.lean#L63) |
| (F.37) | 52 | conclusion | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F37`](PaperMath/Common/BCHSeparation.lean#L72) |
| (F.38) | 52 | derivation | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F38`](PaperMath/Common/BCHRank.lean#L83) |
| (F.39) | 52 | derivation | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F39`](PaperMath/Common/BCHRank.lean#L13)<br>[`appendix_F39_real`](PaperMath/Appendix/FRankDerivative.lean#L41) |
| (F.40) | 52 | derivation | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F40`](PaperMath/Common/BCHRank.lean#L40) |
| (F.41) | 52 | derivation | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F41`](PaperMath/Common/BCHMaskedGeometry.lean#L30) |
| (F.42) | 52 | derivation | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F42`](PaperMath/Common/BCHPrices.lean#L61) |
| (F.43) | 52 | derivation | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F43`](PaperMath/Common/BCHPrices.lean#L123) |
| (F.44) | 53 | derivation | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F44`](PaperMath/Common/BCHExecution.lean#L14) |
| (F.45) | 53 | derivation | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F45`](PaperMath/Common/BCHPrices.lean#L138) |
| (F.46) | 53 | derivation | [Corollary F.2](RESULTS.md#corollary-f-2) | [`appendix_F46`](PaperMath/Common/MissingFees.lean#L52) |
| (F.47) | 54 | derivation | [F.47.calibration](RESULTS.md#f-47-calibration) | [`appendix_F47`](PaperMath/Common/CalibrationThreshold.lean#L55) |
| (F.48) | 54 | definition | [Corollary F.3](RESULTS.md#corollary-f-3) | [`inputs`](PaperMath/Common/CubicScale.lean#L21)<br>[`price_eq`](PaperMath/Common/CubicScale.lean#L70)<br>[`powers`](PaperMath/Common/CubicLimits.lean#L13) |
| (F.49) | 54 | conclusion | [Corollary F.3](RESULTS.md#corollary-f-3) | [`appendix_F3`](PaperMath/Appendix/F3.lean#L93)<br>[`asymptotic`](PaperMath/Appendix/F3.lean#L86)<br>[`confidence_limit`](PaperMath/Common/CubicLimits.lean#L52) |
| (F.50) | 55 | derivation | [Corollary F.3](RESULTS.md#corollary-f-3) | [`split`](PaperMath/Common/CubicGeometry.lean#L54)<br>[`proposition_4_2`](PaperMath/Common/CoordinateCells.lean#L383) |
| (F.51) | 55 | derivation | [Corollary F.3](RESULTS.md#corollary-f-3) | [`appendix_F51`](PaperMath/Common/CoordinateLinear.lean#L44) |
| (F.52) | 55 | derivation | [Corollary F.3](RESULTS.md#corollary-f-3) | [`appendix_F52`](PaperMath/Common/CubicScale.lean#L104) |
| (F.53) | 55 | derivation | [Corollary F.3](RESULTS.md#corollary-f-3) | [`appendix_F53`](PaperMath/Common/CubicScale.lean#L112) |
| (F.54) | 55 | derivation | [Corollary F.3](RESULTS.md#corollary-f-3) | [`appendix_F54`](PaperMath/Appendix/F3.lean#L43) |

## Appendix G

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (G.1) | 56 | conclusion | [Lemma G.1](RESULTS.md#lemma-g-1) | [`appendix_G1`](PaperMath/Appendix/G1.lean#L34) |
| (G.2) | 56 | derivation | [Lemma G.1](RESULTS.md#lemma-g-1) | [`weightedBall_card_le_pow_codimension`](PaperMath/Common/LinearPacking.lean#L102) |
| (G.3) | 56 | definition | [Lemma G.1](RESULTS.md#lemma-g-1) | [`radius`](PaperMath/Appendix/GPackingDetails.lean#L15) |
| (G.4) | 56 | derivation | [Lemma G.1](RESULTS.md#lemma-g-1) | [`binomial`](PaperMath/Appendix/GPackingDetails.lean#L39)<br>[`appendix_G3_G5`](PaperMath/Appendix/GPackingDetails.lean#L59) |
| (G.5) | 56 | derivation | [Lemma G.1](RESULTS.md#lemma-g-1) | [`appendix_G3_G5`](PaperMath/Appendix/GPackingDetails.lean#L59) |
| (G.6) | 57 | construction | [G.power_checks](RESULTS.md#g-power-checks) | [`binaryPowerChecks_min_weight`](PaperMath/Common/PowerChecks.lean#L108)<br>[`appendix_G_power_checks`](PaperMath/Appendix/GPowerConstruction.lean#L35) |
| (G.7) | 57 | derivation | [G.power_checks](RESULTS.md#g-power-checks) | [`tau_powerCheckCode_le`](PaperMath/Common/PowerChecks.lean#L152)<br>[`geometricG_top_le_powerChecks`](PaperMath/Common/PowerCheckGeometry.lean#L118)<br>[`appendix_G_power_checks`](PaperMath/Appendix/GPowerConstruction.lean#L35) |

## Appendix H

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (H.1) | 57 | conclusion | [Proposition H.1](RESULTS.md#proposition-h-1) | [`appendix_H1`](PaperMath/Common/BridgeReportCost.lean#L44) |
| (H.2) | 57 | conclusion | [Proposition H.1](RESULTS.md#proposition-h-1) | [`appendix_H2`](PaperMath/Appendix/H1.lean#L39) |
| (H.3) | 57 | derivation | [Proposition H.1](RESULTS.md#proposition-h-1) | [`appendix_H3`](PaperMath/Common/AcquisitionEntropy.lean#L21) |
| (H.4) | 58 | definition | [Proposition H.1](RESULTS.md#proposition-h-1) | [`appendix_H4`](PaperMath/Common/AcquisitionReplay.lean#L30) |
| (H.5) | 58 | derivation | [Proposition H.1](RESULTS.md#proposition-h-1) | [`appendix_H5`](PaperMath/Common/BridgeReportLower.lean#L39) |
| (H.6) | 58 | construction | [Proposition H.1](RESULTS.md#proposition-h-1) | [`tag_length`](PaperMath/Common/PaidEntropy.lean#L20)<br>[`tag_prefix`](PaperMath/Common/PaidEntropy.lean#L25)<br>[`kraft`](PaperMath/Common/AcquisitionCode.lean#L17) |
| (H.7) | 58 | derivation | [Proposition H.1](RESULTS.md#proposition-h-1) | [`appendix_H7`](PaperMath/Common/BridgeReportUpper.lean#L35) |
| (H.8) | 58 | derivation | [Proposition H.1](RESULTS.md#proposition-h-1) | [`appendix_H8`](PaperMath/Common/BridgeReportUpper.lean#L47) |
| (H.9) | 58 | derivation | [Proposition H.1](RESULTS.md#proposition-h-1) | [`appendix_H9`](PaperMath/Common/AcquisitionEntropy.lean#L81) |
| (H.10) | 59 | conclusion | [H.price](RESULTS.md#h-price) | [`Fees.Workflow.appendix_H10`](PaperMath/Common/ZeroGeometry.lean#L60)<br>[`Bridge.Private.appendix_H10`](PaperMath/Common/PrivateNull.lean#L38) |
| (H.11) | 59 | conclusion | [Proposition H.2](RESULTS.md#proposition-h-2) | [`equality`](PaperMath/Common/PrivateSingleton.lean#L18)<br>[`appendix_H2`](PaperMath/Appendix/H2.lean#L26)<br>[`conditional_lower`](PaperMath/Common/BridgeSingleLower.lean#L65)<br>[`singleton_upper`](PaperMath/Common/SingletonMajority.lean#L63) |
| (H.12) | 59 | conclusion | [Proposition H.2](RESULTS.md#proposition-h-2) | [`appendix_H12`](PaperMath/Common/SingletonFee.lean#L37) |
| (H.13) | 60 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`appendix_H13`](PaperMath/Appendix/H2.lean#L61) |
| (H.14) | 60 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`PaperMath.Reached.appendix_H14`](PaperMath/Common/ReachedViews.lean#L15)<br>[`Bridge.Single.appendix_H14`](PaperMath/Common/BridgeSingleLimits.lean#L43) |
| (H.15) | 61 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`Observation.Experiment.appendix_H15`](PaperMath/Common/SingletonCharge.lean#L21)<br>[`Bridge.Single.appendix_H15`](PaperMath/Common/BridgeSingleBound.lean#L34) |
| (H.16) | 61 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`PaperMath.Reached.appendix_H16`](PaperMath/Common/ReachedViews.lean#L22)<br>[`Bridge.Single.appendix_H16`](PaperMath/Common/BridgeSingleBound.lean#L48) |
| (H.17) | 61 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`PaperMath.Reached.appendix_H17`](PaperMath/Common/ReachedViews.lean#L43)<br>[`Bridge.Single.appendix_H17`](PaperMath/Common/BridgeSingleBound.lean#L58) |
| (H.18) | 61 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`appendix_H18`](PaperMath/Common/BridgeSingleTotal.lean#L39) |
| (H.19) | 61 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`Observation.Experiment.appendix_H19`](PaperMath/Common/SingletonCharge.lean#L36)<br>[`Bridge.Single.appendix_H19`](PaperMath/Common/BridgeSingleTotal.lean#L54) |
| (H.20) | 61 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`PaperMath.Reached.appendix_H20`](PaperMath/Common/ReachedViews.lean#L60)<br>[`Bridge.Single.appendix_H20`](PaperMath/Common/BridgeSingleLower.lean#L54) |
| (H.21) | 61 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`appendix_H21`](PaperMath/Common/SingletonMajority.lean#L21) |
| (H.22) | 62 | derivation | [Proposition H.2](RESULTS.md#proposition-h-2) | [`appendix_H22`](PaperMath/Appendix/H22.lean#L21)<br>[`log_ratio_128`](PaperMath/Appendix/H22.lean#L12)<br>[`appendix_H21`](PaperMath/Common/SingletonMajority.lean#L21) |
| (H.23) | 62 | conclusion | [Proposition H.3](RESULTS.md#proposition-h-3) | [`appendix_H23`](PaperMath/Common/AdviceFee.lean#L17) |
| (H.24) | 63 | derivation | [Proposition H.3](RESULTS.md#proposition-h-3) | [`appendix_H24`](PaperMath/Common/LeafExponent.lean#L59) |
| (H.25) | 63 | derivation | [Proposition H.3](RESULTS.md#proposition-h-3) | [`appendix_H25`](PaperMath/Common/AdviceNumerics.lean#L17) |
| (H.26) | 63 | derivation | [Proposition H.3](RESULTS.md#proposition-h-3) | [`appendix_H26`](PaperMath/Common/AdviceNumerics.lean#L51) |

## Appendix I

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (I.1) | 64 | conclusion | [Proposition I.1](RESULTS.md#proposition-i-1) | [`appendix_I1`](PaperMath/Appendix/I1.lean#L112) |
| (I.2) | 64 | derivation | [Proposition I.1](RESULTS.md#proposition-i-1) | [`exact_I2`](PaperMath/Appendix/ISubmission.lean#L69) |
| (I.3) | 64 | derivation | [Proposition I.1](RESULTS.md#proposition-i-1) | [`appendix_I3`](PaperMath/Appendix/I1.lean#L80) |
| (I.4) | 65 | construction | [I.code_comparison](RESULTS.md#i-code-comparison) | [`appendix_I4`](PaperMath/Common/BCHMinimum.lean#L66) |
| (I.5) | 65 | derivation | [I.code_comparison](RESULTS.md#i-code-comparison) | [`appendix_I5`](PaperMath/Appendix/ICode.lean#L81)<br>[`fee_estimate`](PaperMath/Appendix/ICode.lean#L51) |
| (I.6) | 65 | derivation | [I.code_comparison](RESULTS.md#i-code-comparison) | [`appendix_I6`](PaperMath/Appendix/ICode.lean#L18) |
| (I.7) | 65 | derivation | [Lemma I.2](RESULTS.md#lemma-i-2) | [`kernel_translation_identity`](PaperMath/Appendix/I2.lean#L37)<br>[`sufficient_record_full_rank`](PaperMath/Appendix/I2.lean#L74) |

## Appendix J

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (J.1) | 66 | derivation | [J.nonlinear](RESULTS.md#j-nonlinear) | [`appendix_J1_geometry`](PaperMath/Common/BridgeJIngredients.lean#L16) |
| (J.2) | 67 | derivation | [J.nonlinear](RESULTS.md#j-nonlinear) | [`appendix_J2_means`](PaperMath/Common/BridgeJIngredients.lean#L31) |
| (J.3) | 67 | derivation | [J.nonlinear](RESULTS.md#j-nonlinear) | [`appendix_J3_geometric`](PaperMath/Common/BridgeJIngredients.lean#L42)<br>[`appendix_J3`](PaperMath/Common/CompleteNonlinear.lean#L51) |
| (J.4) | 67 | conclusion | [Lemma J.1](RESULTS.md#lemma-j-1) | [`lemma_J1`](PaperMath/Common/BridgeJCorrection.lean#L41)<br>[`appendix_J1`](PaperMath/Appendix/J1.lean#L44) |
| (J.5) | 67 | definition | [Lemma J.1](RESULTS.md#lemma-j-1) | [`appendix_J5`](PaperMath/Common/CorrectionNumbers.lean#L19) |
| (J.6) | 68 | definition | [Lemma J.1](RESULTS.md#lemma-j-1) | [`appendix_J6`](PaperMath/Common/CorrectionNumbers.lean#L46) |
| (J.7) | 68 | derivation | [Lemma J.1](RESULTS.md#lemma-j-1) | [`appendix_J7_actual`](PaperMath/Common/CorrectionReach.lean#L25)<br>[`appendix_J7_calls`](PaperMath/Common/CorrectionReach.lean#L56) |
| (J.8) | 68 | conclusion | [Lemma J.1](RESULTS.md#lemma-j-1) | [`appendix_J8`](PaperMath/Common/CorrectionCap.lean#L43) |
| (J.9) | 68 | derivation | [Lemma J.2](RESULTS.md#lemma-j-2) | [`appendix_J9`](PaperMath/Common/LowRadius.lean#L37) |
| (J.10) | 69 | definition | [Lemma J.2](RESULTS.md#lemma-j-2) | [`wide`](PaperMath/Common/LowRadius.lean#L64)<br>[`appendix_J11`](PaperMath/Common/LowRadius.lean#L77) |
| (J.11) | 69 | derivation | [Lemma J.2](RESULTS.md#lemma-j-2) | [`appendix_J11`](PaperMath/Common/LowRadius.lean#L77) |
| (J.12) | 69 | derivation | [Lemma J.2](RESULTS.md#lemma-j-2) | [`appendix_J12`](PaperMath/Common/CheckVolume.lean#L33) |
| (J.13) | 69 | derivation | [Lemma J.2](RESULTS.md#lemma-j-2) | [`appendix_J13`](PaperMath/Common/LowCheckBits.lean#L31) |
| (J.14) | 69 | derivation | [Lemma J.2](RESULTS.md#lemma-j-2) | [`appendix_J14`](PaperMath/Common/LowCheckBits.lean#L70) |
| (J.15) | 69 | derivation | [Lemma J.2](RESULTS.md#lemma-j-2) | [`appendix_J15`](PaperMath/Common/LowPrice.lean#L23) |
| (J.16) | 69 | derivation | [Lemma J.2](RESULTS.md#lemma-j-2) | [`appendix_J16`](PaperMath/Common/LowPrice.lean#L67) |
| (J.17) | 70 | definition | [Lemma J.3](RESULTS.md#lemma-j-3) | [`syndromes_represent`](PaperMath/Common/PowerSyndrome.lean#L81)<br>[`appendix_J18`](PaperMath/Common/PowerSystem.lean#L47) |
| (J.18) | 70 | derivation | [Lemma J.3](RESULTS.md#lemma-j-3) | [`appendix_J18`](PaperMath/Common/PowerSystem.lean#L47) |
| (J.19) | 70 | definition | [Lemma J.3](RESULTS.md#lemma-j-3) | [`appendix_J19`](PaperMath/Common/PowerEquation.lean#L31) |
| (J.20) | 70 | construction | [Lemma J.3](RESULTS.md#lemma-j-3) | [`nodal_scan`](PaperMath/Common/PowerLocator.lean#L119)<br>[`firstSolution_iff`](PaperMath/Common/PowerLocator.lean#L191)<br>[`recover_iff`](PaperMath/Appendix/J3.lean#L85) |
| (J.21) | 70 | construction | [Lemma J.3](RESULTS.md#lemma-j-3) | [`appendix_J21`](PaperMath/Common/PowerEquation.lean#L61) |
| (J.22) | 70 | derivation | [Lemma J.3](RESULTS.md#lemma-j-3) | [`expand`](PaperMath/Common/PowerLocator.lean#L28)<br>[`vanishes`](PaperMath/Common/PowerLocator.lean#L58)<br>[`keyEquation_eq`](PaperMath/Common/PowerEquation.lean#L17) |
| (J.23) | 71 | derivation | [Lemma J.3](RESULTS.md#lemma-j-3) | [`appendix_J23_entries`](PaperMath/Common/PowerCoefficients.lean#L16)<br>[`appendix_J23_columns`](PaperMath/Common/PowerCoefficients.lean#L27)<br>[`appendix_J23_factorization`](PaperMath/Common/PowerCoefficients.lean#L39)<br>[`appendix_J23_invertible`](PaperMath/Common/PowerCoefficients.lean#L55) |
| (J.24) | 71 | conclusion | [J.raw](RESULTS.md#j-raw) | [`appendix_J24`](PaperMath/Common/CompleteRaw.lean#L104)<br>[`appendix_J24_actual`](PaperMath/Common/BridgeJRaw.lean#L60) |
| (J.25) | 71 | derivation | [J.raw](RESULTS.md#j-raw) | [`appendix_J25`](PaperMath/Common/CompleteDispatch.lean#L31) |
| (J.26) | 72 | construction | [J.power](RESULTS.md#j-power) | [`appendix_J26`](PaperMath/Common/CompleteRadius.lean#L45) |
| (J.27) | 72 | derivation | [J.power](RESULTS.md#j-power) | [`appendix_J27`](PaperMath/Common/CompleteChecks.lean#L23) |
| (J.28) | 72 | derivation | [J.power](RESULTS.md#j-power) | [`appendix_J28`](PaperMath/Common/CompleteChecks.lean#L60) |
| (J.29) | 72 | conclusion | [J.power](RESULTS.md#j-power) | [`appendix_J29`](PaperMath/Common/CompletePowerFee.lean#L57)<br>[`appendix_J29_actual`](PaperMath/Common/BridgeJPower.lean#L52) |
| (J.30) | 72 | derivation | [J.isolation_strengthening](RESULTS.md#j-isolation-strengthening) | [`appendix_J30`](PaperMath/Appendix/JIsolation.lean#L19) |
| (J.31) | 72 | derivation | [J.isolation_strengthening](RESULTS.md#j-isolation-strengthening) | [`appendix_J31`](PaperMath/Appendix/JIsolation.lean#L52)<br>[`appendix_J31_strict`](PaperMath/Common/CompleteDerivatives.lean#L37) |
| (J.32) | 72 | derivation | [J.isolation_strengthening](RESULTS.md#j-isolation-strengthening) | [`appendix_J32`](PaperMath/Appendix/JIsolation.lean#L94) |
| (J.33) | 73 | derivation | [J.nonlinear](RESULTS.md#j-nonlinear) | [`appendix_J33`](PaperMath/Common/CompleteAcquisition.lean#L14) |
| (J.34) | 73 | derivation | [J.nonlinear](RESULTS.md#j-nonlinear) | [`appendix_J34`](PaperMath/Common/CompleteAcquisition.lean#L27)<br>[`appendix_J34_chain`](PaperMath/Common/BridgeJScale.lean#L34) |
| (J.35) | 73 | derivation | [J.nonlinear](RESULTS.md#j-nonlinear) | [`appendix_J35`](PaperMath/Common/CompleteAcquisition.lean#L48)<br>[`appendix_J35_sqrt`](PaperMath/Common/CompleteDerivatives.lean#L72)<br>[`appendix_J35_pivot`](PaperMath/Common/CompletePivot.lean#L34) |
| (J.36) | 73 | derivation | [J.nonlinear](RESULTS.md#j-nonlinear) | [`appendix_J36`](PaperMath/Common/CompleteAcquisition.lean#L94)<br>[`appendix_J36_normalized`](PaperMath/Common/CompletePivot.lean#L67) |
| (J.37) | 73 | conclusion | [J.nonlinear](RESULTS.md#j-nonlinear) | [`appendix_J37`](PaperMath/Common/CompleteNonlinear.lean#L65)<br>[`appendix_J37_below`](PaperMath/Common/BridgeJScale.lean#L63) |
| (J.38) | 73 | derivation | [J.linear](RESULTS.md#j-linear) | [`appendix_J38`](PaperMath/Common/CompleteKernel.lean#L34) |
| (J.39) | 73 | derivation | [J.linear](RESULTS.md#j-linear) | [`appendix_J39`](PaperMath/Common/CompleteKernel.lean#L64)<br>[`appendix_J39_chain`](PaperMath/Common/CompleteKernelMeans.lean#L15) |
| (J.40) | 74 | derivation | [J.linear](RESULTS.md#j-linear) | [`appendix_J40`](PaperMath/Common/CompleteLinear.lean#L33)<br>[`appendix_J40_mass`](PaperMath/Common/CompleteMass.lean#L56) |
| (J.41) | 74 | derivation | [J.linear](RESULTS.md#j-linear) | [`appendix_J41`](PaperMath/Common/CompleteLinear.lean#L70)<br>[`appendix_J41_means`](PaperMath/Common/CompleteKernelMeans.lean#L52) |
| (J.42) | 74 | conclusion | [J.linear](RESULTS.md#j-linear) | [`appendix_J42`](PaperMath/Common/CompleteLinear.lean#L97) |
| (J.43) | 74 | derivation | [J.raw](RESULTS.md#j-raw) | [`appendix_J43`](PaperMath/Common/CompleteDispatch.lean#L42) |
| (J.44) | 75 | derivation | [Proposition J.4](RESULTS.md#proposition-j-4) | [`appendix_J44`](PaperMath/Common/RankSimulation.lean#L69)<br>[`appendix_J44_joint`](PaperMath/Common/RankMean.lean#L42) |
| (J.45) | 76 | conclusion | [Corollary J.5](RESULTS.md#corollary-j-5) | [`Fees.Workflow.appendix_J45`](PaperMath/Appendix/J5.lean#L48)<br>[`PaperMath.Bridge.appendix_J45`](PaperMath/Common/BridgeNoLesson.lean#L55)<br>[`appendix_J45_threshold`](PaperMath/Common/BridgeJConstant.lean#L65) |
| (J.46) | 76 | derivation | [Corollary J.5](RESULTS.md#corollary-j-5) | [`appendix_J46`](PaperMath/Common/SublinearRank.lean#L23) |

## Appendix K

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (K.1) | 76 | conclusion | [Lemma K.1](RESULTS.md#lemma-k-1) | [`appendix_K1`](PaperMath/Appendix/K1.lean#L125)<br>[`residual_geometric_lower`](PaperMath/Common/ResidualGeometry.lean#L40)<br>[`geometricG_residual_upper`](PaperMath/Appendix/K1.lean#L75) |
| (K.2) | 76 | conclusion | [Lemma K.1](RESULTS.md#lemma-k-1) | [`exists_residual_independent_rational_matrix`](PaperMath/Appendix/K1.lean#L84)<br>[`appendix_K1`](PaperMath/Appendix/K1.lean#L125) |
| (K.3) | 77 | derivation | [Lemma K.1](RESULTS.md#lemma-k-1) | [`lower_K3`](PaperMath/Common/ResidualCorners.lean#L62) |
| (K.4) | 77 | derivation | [Lemma K.1](RESULTS.md#lemma-k-1) | [`cutoff_integer_choice`](PaperMath/Common/ResidualParameters.lean#L45)<br>[`cutoff_bounds`](PaperMath/Common/ResidualParameters.lean#L33) |
| (K.5) | 77 | definition | [Lemma K.1](RESULTS.md#lemma-k-1) | [`zero_not_shortResidualWords`](PaperMath/Common/ResidualChecks.lean#L144)<br>[`shortResidualWords_card_add_one_le_choose`](PaperMath/Common/ResidualChecks.lean#L149)<br>[`shortResidualWords_card_lt_pow`](PaperMath/Common/ResidualChecks.lean#L189) |
| (K.6) | 77 | derivation | [Lemma K.1](RESULTS.md#lemma-k-1) | [`matrix_K6`](PaperMath/Common/ResidualMatrix.lean#L22) |
| (K.7) | 77 | construction | [Lemma K.1](RESULTS.md#lemma-k-1) | [`boostedCertificate_feasible`](PaperMath/Common/ResidualGeometry.lean#L54)<br>[`boostedCertificate_mass_le`](PaperMath/Common/ResidualGeometry.lean#L77)<br>[`exists_residual_boosted_certificate`](PaperMath/Appendix/K1.lean#L22) |
| (K.8) | 77 | derivation | [Lemma K.1](RESULTS.md#lemma-k-1) | [`matrix_K8`](PaperMath/Common/ResidualMatrix.lean#L46) |
| (K.9) | 78 | conclusion | [Lemma K.1](RESULTS.md#lemma-k-1) | [`exact_optimum`](PaperMath/Common/ExactCertificate.lean#L14)<br>[`tau_rational`](PaperMath/Common/ExactCertificate.lean#L36) |
| (K.10) | 78 | definition | [Proposition 4.5](RESULTS.md#proposition-4-5) | [`appendix_K11`](PaperMath/Common/BridgeKWeights.lean#L56)<br>[`hypotheses_46`](PaperMath/Common/BridgeKBranches.lean#L64)<br>[`proposition_45`](PaperMath/Common/BridgeKConclusion.lean#L17) |
| (K.11) | 78 | derivation | [Proposition 4.5](RESULTS.md#proposition-4-5) | [`appendix_K11`](PaperMath/Common/BridgeKWeights.lean#L56) |
| (K.12) | 79 | derivation | [Proposition 4.5](RESULTS.md#proposition-4-5) | [`appendix_K12`](PaperMath/Common/BridgeKPrices.lean#L22) |
| (K.13) | 79 | derivation | [Proposition 4.5](RESULTS.md#proposition-4-5) | [`appendix_K13`](PaperMath/Common/BridgeKPrices.lean#L40) |
| (K.14) | 79 | conclusion | [Proposition 4.5](RESULTS.md#proposition-4-5) | [`appendix_K14`](PaperMath/Common/BridgeKPrices.lean#L58) |
| (K.15) | 80 | derivation | [Proposition 4.5](RESULTS.md#proposition-4-5) | [`appendix_K15`](PaperMath/Common/BridgeKBranches.lean#L17) |

## Appendix L

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (L.1) | 80 | conclusion | [Lemma L.1](RESULTS.md#lemma-l-1) | [`appendix_L1`](PaperMath/Appendix/L1.lean#L14)<br>[`mass_lower`](PaperMath/Common/GraphPacking.lean#L90)<br>[`rank_bounds`](PaperMath/Common/GraphRank.lean#L89)<br>[`upper`](PaperMath/Common/GraphBoundary.lean#L31) |
| (L.2) | 80 | derivation | [Lemma L.1](RESULTS.md#lemma-l-1) | [`appendix_L2_rows`](PaperMath/Common/GraphBoundaryRows.lean#L38) |
| (L.3) | 81 | construction | [Lemma L.1](RESULTS.md#lemma-l-1) | [`equation_L3_boundary`](PaperMath/Common/GraphBoundaryRows.lean#L19) |
| (L.4) | 81 | conclusion | [Lemma L.2](RESULTS.md#lemma-l-2) | [`appendix_L2`](PaperMath/Appendix/L2.lean#L59) |
| (L.5) | 81 | derivation | [Lemma L.2](RESULTS.md#lemma-l-2) | [`matching_probability`](PaperMath/Appendix/L2.lean#L19)<br>[`specified_probability`](PaperMath/Common/GraphCyclicProbability.lean#L32) |
| (L.6) | 82 | derivation | [Lemma L.2](RESULTS.md#lemma-l-2) | [`cycle_mean`](PaperMath/Common/GraphMean.lean#L20)<br>[`expectation`](PaperMath/Common/GraphMean.lean#L52) |
| (L.7) | 82 | derivation | [Lemma L.2](RESULTS.md#lemma-l-2) | [`equation_L7`](PaperMath/Common/GraphSurvival.lean#L21) |
| (L.8) | 82 | derivation | [Lemma L.2](RESULTS.md#lemma-l-2) | [`equation_L8`](PaperMath/Common/GraphSurvival.lean#L46) |
| (L.9) | 82 | definition | [Proposition L.3](RESULTS.md#proposition-l-3) | [`graph_inputs`](PaperMath/Common/GraphPrices.lean#L21)<br>[`L_eq`](PaperMath/Common/GraphPrices.lean#L34)<br>[`price_eq`](PaperMath/Common/GraphPrices.lean#L38) |
| (L.10) | 82 | conclusion | [Proposition L.3](RESULTS.md#proposition-l-3) | [`cost_L10`](PaperMath/Common/BridgeGraph.lean#L15)<br>[`appendix_L3`](PaperMath/Appendix/L3.lean#L16)<br>[`L_scale`](PaperMath/Common/GraphPrices.lean#L61) |
| (L.11) | 82 | derivation | [Proposition L.3](RESULTS.md#proposition-l-3) | [`girth_lower`](PaperMath/Common/GraphScale.lean#L29)<br>[`girth_upper`](PaperMath/Common/GraphScale.lean#L55)<br>[`mass_lower`](PaperMath/Common/GraphScale.lean#L83)<br>[`mass_upper`](PaperMath/Common/GraphScale.lean#L96) |
| (L.12) | 83 | derivation | [Proposition L.3](RESULTS.md#proposition-l-3) | [`cube`](PaperMath/Common/GraphScale.lean#L81) |
| (L.13) | 83 | derivation | [Proposition L.3](RESULTS.md#proposition-l-3) | [`geometry`](PaperMath/Common/GraphGeometry.lean#L41) |
| (L.14) | 83 | derivation | [Proposition L.3](RESULTS.md#proposition-l-3) | [`equation_L14`](PaperMath/Common/GraphSingleChain.lean#L46) |
| (L.15) | 83 | derivation | [Proposition L.3](RESULTS.md#proposition-l-3) | [`equation_L15`](PaperMath/Common/BridgeGraphCharge.lean#L45) |
| (L.16) | 83 | derivation | [Proposition L.3](RESULTS.md#proposition-l-3) | [`equation_L16`](PaperMath/Common/BridgeGraphInfimum.lean#L15) |
| (L.17) | 83 | derivation | [L.17 two baseline comparisons](RESULTS.md#l-17-two-baseline-comparisons) | [`equation_L17`](PaperMath/Common/BridgeGraphBasis.lean#L13) |
| (L.18) | 84 | definition | [Corollary L.4](RESULTS.md#corollary-l-4) | [`equation_L18`](PaperMath/Common/GraphMasks.lean#L29) |
| (L.19) | 84 | conclusion | [Corollary L.4](RESULTS.md#corollary-l-4) | [`cost_L19`](PaperMath/Common/BridgeGraph.lean#L38)<br>[`appendix_L4`](PaperMath/Appendix/L4.lean#L16) |
| (L.20) | 84 | derivation | [Corollary L.4](RESULTS.md#corollary-l-4) | [`total_residual`](PaperMath/Common/GraphBlockGeometry.lean#L63)<br>[`geometry`](PaperMath/Common/GraphBlockGeometry.lean#L77)<br>[`mass_bounds`](PaperMath/Common/GraphBlockGeometry.lean#L95) |
| (L.21) | 84 | derivation | [Corollary L.4](RESULTS.md#corollary-l-4) | [`equation_L21`](PaperMath/Common/GraphMaskBounds.lean#L15) |
| (L.22) | 84 | derivation | [Corollary L.4](RESULTS.md#corollary-l-4) | [`equation_L22`](PaperMath/Common/GraphMaskBounds.lean#L22) |
| (L.23) | 84 | derivation | [Corollary L.4](RESULTS.md#corollary-l-4) | [`equation_L23`](PaperMath/Common/BridgeGraphMasked.lean#L38) |
| (L.24) | 85 | definition | [Lemma L.5](RESULTS.md#lemma-l-5) | [`geometry`](PaperMath/Common/GraphGeometry.lean#L41)<br>[`scales`](PaperMath/Common/GraphMatched.lean#L18)<br>[`appendix_L5`](PaperMath/Appendix/L5.lean#L44) |
| (L.25) | 85 | derivation | [Lemma L.5](RESULTS.md#lemma-l-5) | [`girth_lower`](PaperMath/Common/GraphScale.lean#L29)<br>[`girth_upper`](PaperMath/Common/GraphScale.lean#L55)<br>[`mass_lower`](PaperMath/Common/GraphScale.lean#L83)<br>[`mass_upper`](PaperMath/Common/GraphScale.lean#L96)<br>[`cube`](PaperMath/Common/GraphScale.lean#L81) |
| (L.26) | 85 | definition | [Lemma L.5](RESULTS.md#lemma-l-5) | [`samples_pos`](PaperMath/Common/GraphTuning.lean#L23)<br>[`samples_odd`](PaperMath/Common/GraphTuning.lean#L24)<br>[`samples_error`](PaperMath/Common/GraphTuning.lean#L35)<br>[`radius_rounding`](PaperMath/Common/GraphBallSize.lean#L38) |
| (L.27) | 85 | derivation | [Lemma L.5](RESULTS.md#lemma-l-5) | [`rate_le`](PaperMath/Common/GraphVote.lean#L69)<br>[`samples_error`](PaperMath/Common/GraphTuning.lean#L35)<br>[`error_le`](PaperMath/Common/GraphIndependence.lean#L65) |
| (L.28) | 86 | derivation | [Lemma L.5](RESULTS.md#lemma-l-5) | [`error_expectation`](PaperMath/Common/GraphIndependence.lean#L53)<br>[`markov`](PaperMath/Common/GraphIndependence.lean#L69)<br>[`radius_rounding`](PaperMath/Common/GraphBallSize.lean#L38) |
| (L.29) | 86 | derivation | [Lemma L.5](RESULTS.md#lemma-l-5) | [`half_cycle`](PaperMath/Common/GraphSeries.lean#L13)<br>[`shifted_series`](PaperMath/Common/GraphSeries.lean#L31)<br>[`equations_L29_L30`](PaperMath/Common/GraphSeries.lean#L42) |
| (L.30) | 86 | derivation | [Lemma L.5](RESULTS.md#lemma-l-5) | [`equations_L29_L30`](PaperMath/Common/GraphSeries.lean#L42) |
| (L.31) | 86 | derivation | [Lemma L.5](RESULTS.md#lemma-l-5) | [`equation_L31`](PaperMath/Common/GraphDrawMean.lean#L45) |
| (L.32) | 86 | derivation | [Lemma L.5](RESULTS.md#lemma-l-5) | [`volume_bound`](PaperMath/Common/GraphVolume.lean#L39) |
| (L.33) | 86 | derivation | [Lemma L.5](RESULTS.md#lemma-l-5) | [`log_volume`](PaperMath/Common/GraphEntropy.lean#L18)<br>[`entropy_estimate`](PaperMath/Common/GraphEntropy.lean#L24)<br>[`volume_log_bound`](PaperMath/Common/GraphEntropy.lean#L56) |
| (L.34) | 87 | conclusion | [Lemma L.6](RESULTS.md#lemma-l-6) | [`equation_L34`](PaperMath/Common/BridgeGraphExactFee.lean#L15) |
| (L.35) | 87 | definition | [Lemma L.6](RESULTS.md#lemma-l-6) | [`equation_L35`](PaperMath/Common/GraphRetryNumbers.lean#L14) |
| (L.36) | 87 | derivation | [Lemma L.6](RESULTS.md#lemma-l-6) | [`equation_L36`](PaperMath/Common/GraphReachLaw.lean#L15) |
| (L.37) | 88 | conclusion | [Lemma L.7](RESULTS.md#lemma-l-7) | [`equation_L37`](PaperMath/Common/BridgeGraphLower.lean#L20) |
| (L.38) | 88 | derivation | [Lemma L.7](RESULTS.md#lemma-l-7) | [`actual_kernel`](PaperMath/Common/GraphConverse.lean#L18)<br>[`equations_L38_L40`](PaperMath/Common/BridgeGraphCounts.lean#L15) |
| (L.39) | 88 | derivation | [Lemma L.7](RESULTS.md#lemma-l-7) | [`kernel_jensen`](PaperMath/Common/GraphConverse.lean#L24)<br>[`equations_L38_L40`](PaperMath/Common/BridgeGraphCounts.lean#L15) |
| (L.40) | 88 | derivation | [Lemma L.7](RESULTS.md#lemma-l-7) | [`kernel_feasible`](PaperMath/Common/GraphConverse.lean#L35)<br>[`kernel_price`](PaperMath/Common/GraphConverse.lean#L55)<br>[`equations_L38_L40`](PaperMath/Common/BridgeGraphCounts.lean#L15) |
| (L.41) | 88 | derivation | [Lemma L.7](RESULTS.md#lemma-l-7) | [`averaged_counts`](PaperMath/Common/GraphAcquisition.lean#L17)<br>[`equations_L41_L45`](PaperMath/Common/BridgeGraphCounts.lean#L40) |
| (L.42) | 88 | derivation | [Lemma L.7](RESULTS.md#lemma-l-7) | [`rescale_counts`](PaperMath/Common/GraphAcquisition.lean#L27)<br>[`equations_L41_L45`](PaperMath/Common/BridgeGraphCounts.lean#L40) |
| (L.43) | 89 | derivation | [Lemma L.7](RESULTS.md#lemma-l-7) | [`price_ratio`](PaperMath/Common/GraphAcquisition.lean#L38)<br>[`equations_L41_L45`](PaperMath/Common/BridgeGraphCounts.lean#L40) |
| (L.44) | 89 | derivation | [Lemma L.7](RESULTS.md#lemma-l-7) | [`ratio_obstruction`](PaperMath/Common/GraphAcquisition.lean#L62) |
| (L.45) | 89 | derivation | [Lemma L.7](RESULTS.md#lemma-l-7) | [`acquisition_price`](PaperMath/Common/GraphAcquisition.lean#L81)<br>[`equations_L41_L45`](PaperMath/Common/BridgeGraphCounts.lean#L40) |
| (L.46) | 89 | conclusion | [Theorem L.8](RESULTS.md#theorem-l-8) | [`cost_L46`](PaperMath/Common/BridgeGraphCorrection.lean#L51)<br>[`selected_L46`](PaperMath/Common/BridgeGraphScale.lean#L16) |
| (L.47) | 89 | derivation | [Theorem L.8](RESULTS.md#theorem-l-8) | [`selected_L47`](PaperMath/Common/BridgeGraphSelect.lean#L32)<br>[`rank_price`](PaperMath/Common/GraphMatched.lean#L26) |
| (L.48) | 89 | derivation | [Theorem L.8](RESULTS.md#theorem-l-8) | [`observation_price`](PaperMath/Common/GraphMatched.lean#L43)<br>[`graph_price`](PaperMath/Common/GraphMatched.lean#L58) |

## Appendix M

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (M.1) | 90 | assumption | [Lemma M.1](RESULTS.md#lemma-m-1) | [`blockCertificateMean_le_calls`](PaperMath/Appendix/M1.lean#L106)<br>[`appendix_M1`](PaperMath/Common/BridgeRetainConclusion.lean#L34) |
| (M.2) | 90 | conclusion | [Lemma M.1](RESULTS.md#lemma-m-1) | [`Retention.Source.appendix_M1`](PaperMath/Common/BridgeRetainConclusion.lean#L34)<br>[`PaperMath.RetainedAccounting.appendix_M1`](PaperMath/Appendix/M1.lean#L158) |
| (M.3) | 90 | derivation | [Lemma M.1](RESULTS.md#lemma-m-1) | [`appendix_M1_entropy_accounting`](PaperMath/Appendix/M1.lean#L61)<br>[`entropy_identity`](PaperMath/Common/BridgeRetainInformation.lean#L43) |
| (M.4) [†](README.md#threshold-before-m4) | 91 | derivation | [M.retention_actual_cost_identity](RESULTS.md#m-retention-actual-cost-identity) | [`appendix_M4`](PaperMath/Common/BridgeRetainApplication.lean#L25) |

## Appendix N

| Equation | PDF page | Role | Paper item | Related Lean declarations |
|---|---:|---|---|---|
| (N.1) | 92 | conclusion | [N.representation_access_ratios](RESULTS.md#n-representation-access-ratios) | [`ratios_N1`](PaperMath/Common/BridgeDesignRatios.lean#L13)<br>[`initial_N1`](PaperMath/Common/BridgeDesignRatios.lean#L24) |
| (N.2) | 93 | conclusion | [N.finite_design_minimization](RESULTS.md#n-finite-design-minimization) | [`finite_N2`](PaperMath/Common/BridgeDesignChoice.lean#L16) |
| (N.3) | 94 | derivation | [N.stage_space_equivalence](RESULTS.md#n-stage-space-equivalence) | [`stage_equivalence`](PaperMath/Common/DesignDiagonal.lean#L84)<br>[`diag_eq`](PaperMath/Common/DesignDiagonal.lean#L78) |
| (N.4) | 94 | conclusion | [N.stage_space_equivalence](RESULTS.md#n-stage-space-equivalence) | [`information_N4`](PaperMath/Common/BridgeDesignStage.lean#L16)<br>[`diagonal_N4`](PaperMath/Common/BridgeDesignStage.lean#L36) |
| (N.5) | 94 | conclusion | [Proposition L.3](RESULTS.md#proposition-l-3) | [`cost_L10`](PaperMath/Common/BridgeGraph.lean#L15)<br>[`appendix_L3`](PaperMath/Appendix/L3.lean#L16) |
| (N.6) | 95 | construction | [Corollary L.4](RESULTS.md#corollary-l-4) | [`knowledge`](PaperMath/Common/GraphBlock.lean#L104)<br>[`labels`](PaperMath/Common/GraphBlockLesson.lean#L77)<br>[`remove_offset`](PaperMath/Common/GraphBlock.lean#L58) |
| (N.7) | 95 | conclusion | [Corollary L.4](RESULTS.md#corollary-l-4) | [`cost_L19`](PaperMath/Common/BridgeGraph.lean#L38)<br>[`appendix_L4`](PaperMath/Appendix/L4.lean#L16) |
| (N.8) | 95 | conclusion | [Theorem L.8](RESULTS.md#theorem-l-8) | [`cost_L46`](PaperMath/Common/BridgeGraphCorrection.lean#L51)<br>[`selected_L46`](PaperMath/Common/BridgeGraphScale.lean#L16) |
| (N.9) | 95 | conclusion | [F.1-F.5.deployment](RESULTS.md#f-1-f-5-deployment) | [`appendix_N9`](PaperMath/Appendix/FDeployment.lean#L69) |
| (N.10) | 96 | conclusion | [Proposition N.1](RESULTS.md#proposition-n-1) | [`evidence_N10`](PaperMath/Common/SensorBasis.lean#L48) |
| (N.11) | 97 | derivation | [Lemma K.1](RESULTS.md#lemma-k-1) | [`appendix_K1`](PaperMath/Appendix/K1.lean#L125) |
| (N.12) | 98 | definition | [Proposition N.3](RESULTS.md#proposition-n-3) | [`equation_N12`](PaperMath/Common/ForestMask.lean#L62) |
| (N.13) | 98 | derivation | [Proposition N.3](RESULTS.md#proposition-n-3) | [`appendix_N13`](PaperMath/Common/ComponentRecords.lean#L42) |
| (N.14) | 98 | definition | [Proposition N.3](RESULTS.md#proposition-n-3) | [`parameters`](PaperMath/Common/BridgeForestFees.lean#L61) |
| (N.15) | 98 | conclusion | [Proposition N.3](RESULTS.md#proposition-n-3) | [`cost_N3`](PaperMath/Common/BridgeExamples.lean#L54)<br>[`uniform_limits`](PaperMath/Common/ForestUniform.lean#L32)<br>[`separation`](PaperMath/Common/BridgeForestFees.lean#L22)<br>[`full_prefix`](PaperMath/Common/BridgeForestPrefix.lean#L19) |
| (N.16) | 99 | derivation | [Proposition N.3](RESULTS.md#proposition-n-3) | [`appendix_N16`](PaperMath/Common/ComponentMass.lean#L52) |
| (N.17) | 99 | derivation | [Proposition N.3](RESULTS.md#proposition-n-3) | [`appendix_N17`](PaperMath/Common/RelationalScale.lean#L27) |
