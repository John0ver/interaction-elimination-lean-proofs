# Results and Lean declarations

The 50 numbered results include 6 in the main text and 44 in the appendices. The appendix tables also list 2 mathematical remarks and 49 unnumbered arguments. Select a declaration to open its source at the theorem statement.

The links use the manuscript's physical page numbers for orientation. Lean numbers stages from zero. Hypothesis summaries appear in [PAPER_RESULTS.json](PAPER_RESULTS.json). The Lean types give the precise scope.

[Overview](README.md) · [Equation index](FORMULAS.md) · [Import and type checks](PaperResults.lean) · [Threshold before (M.4)](README.md#threshold-before-m4)

Jump to [Main text](#group-0) · [A](#group-1) · [B](#group-2) · [C](#group-3) · [D](#group-4) · [E](#group-5) · [F](#group-6) · [G](#group-7) · [H](#group-8) · [I](#group-9) · [J](#group-10) · [K](#group-11) · [L](#group-12) · [M](#group-13) · [N](#group-14) · [O](#group-15)

<a id="group-0"></a>

## Main text

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="theorem-3-1"></a>Theorem 3.1 | Eliminating ongoing interaction | 7 | [`theorem_31`](PaperMath/Common/BridgeAllMain.lean#L37)<br>[`all_three`](PaperMath/Common/BridgeFeasible.lean#L30) |
| <a id="theorem-4-1"></a>Theorem 4.1 | Complete single-block expertise at every confidence | 10, 66–74 | [`theorem_41`](PaperMath/Common/BridgeAllComplete.lean#L18)<br>[`linear_comparison`](PaperMath/Common/BridgeAllComplete.lean#L43) |
| <a id="proposition-4-2"></a>Proposition 4.2 | Coordinate knowledge | 11, 47 | [`proposition_4_2`](PaperMath/Common/CoordinateCells.lean#L383)<br>[`proposition_4_2_boundaries`](PaperMath/Appendix/CoordinatePropositions.lean#L18) |
| <a id="proposition-4-3"></a>Proposition 4.3 | Sharp envelope at a fixed rank | 11, 22 | [`proposition_4_3`](PaperMath/Appendix/CoordinatePropositions.lean#L35)<br>[`proposition_4_3_maximum`](PaperMath/Appendix/CoordinatePropositions.lean#L51)<br>[`appendix_A21`](PaperMath/Appendix/ASystematic.lean#L48)<br>[`appendix_A22`](PaperMath/Appendix/ASliceCosts.lean#L55) |
| <a id="corollary-4-4"></a>Corollary 4.4 | Separation at equal rank | 11, 48 | [`corollary_44`](PaperMath/Common/BridgeAllSeparation.lean#L51)<br>[`equation_45`](PaperMath/Common/BridgeAllSeparation.lean#L33) |
| <a id="proposition-4-5"></a>Proposition 4.5 | Fixed linear teaching at arbitrary block width | 12, 78–80 | [`proposition_45`](PaperMath/Common/BridgeKConclusion.lean#L17)<br>[`hypotheses_46`](PaperMath/Common/BridgeKBranches.lean#L64) |

<a id="group-1"></a>

## A · Knowledge spaces and certificates

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="lemma-a-1"></a>Lemma A.1 | Prefix bases and kernel projections | 18 | [`appendix_A1`](PaperMath/Appendix/A1.lean#L21)<br>[`matrices`](PaperMath/Appendix/AMatrices.lean#L48) |
| <a id="lemma-a-2"></a>Lemma A.2 | Entropy and certificates on saturated cells | 19 | [`appendix_A2`](PaperMath/Appendix/A2.lean#L18)<br>[`appendix_A6`](PaperMath/Appendix/AEntropySteps.lean#L67) |
| <a id="lemma-a-3"></a>Lemma A.3 | General bounds for the geometric quantities | 19–20 | [`appendix_A3`](PaperMath/Appendix/A3.lean#L16)<br>[`appendix_A9`](PaperMath/Appendix/ACellSteps.lean#L29) |
| <a id="lemma-a-4"></a>Lemma A.4 | Lifting a teaching subspace | 20 | [`appendix_A4`](PaperMath/Appendix/A4.lean#L15)<br>[`appendix_A12`](PaperMath/Appendix/ACellSteps.lean#L39) |
| <a id="a-offset"></a>Argument | Recovering the lifted offset on a correct prefix | 18 | [`appendix_A_offset`](PaperMath/Appendix/AOffset.lean#L98)<br>[`matrices`](PaperMath/Appendix/AMatrices.lean#L48) |
| <a id="a-example-masked"></a>Argument | A masked three-bit record | 18 | [`appendix_A_example_masked`](PaperMath/Appendix/AExamples.lean#L149) |
| <a id="a-example-parity"></a>Argument | Saturated parity cells | 19 | [`appendix_A_example_parity`](PaperMath/Appendix/AParityExample.lean#L115) |
| <a id="a-certificate-properties"></a>Argument | Attainment, capping, translation and monotonicity of certificates | 19 | [`appendix_A_certificate_properties`](PaperMath/Appendix/ACertificateProperties.lean#L65)<br>[`tau_singleton`](PaperMath/Common/CertificateMinimum.lean#L88) |
| <a id="a-rank-deficiency-sum"></a>Argument | Summing rank deficiencies | 21 | [`appendix_A_rank_deficiency_sum`](PaperMath/Appendix/ARankSums.lean#L197)<br>[`appendix_A15`](PaperMath/Appendix/ARankDetails.lean#L52) |
| <a id="a-explicit-constants"></a>Argument | Explicit geometric and confidence constants | 21 | [`appendix_A19`](PaperMath/Appendix/AExplicitConstants.lean#L193)<br>[`appendix_A17`](PaperMath/Appendix/AExplicitConstants.lean#L42) |
| <a id="a-regime-sufficient"></a>Argument | Two sufficient scales for the geometric branch | 21–22 | [`appendix_A20`](PaperMath/Appendix/AConfidence.lean#L63)<br>[`appendix_A_regime_sufficient`](PaperMath/Appendix/AConfidence.lean#L131) |
| <a id="a-single-block-scale"></a>Argument | A sublinear sufficient scale for a complete block | 22 | [`appendix_A_single_block_scale_nat`](PaperMath/Appendix/AScaleGrowth.lean#L54) |
| <a id="a-bounded-block-scale"></a>Argument | A linear scale for bounded block widths | 22 | [`bounded_width_scale`](PaperMath/Appendix/ARankDetails.lean#L84) |

<a id="group-2"></a>

## B · Interactive lower bounds

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="lemma-b-1"></a>Lemma B.1 | Residual-kernel converse | 24–25 | [`appendix_B1`](PaperMath/Appendix/B1.lean#L79)<br>[`appendix_B9`](PaperMath/Common/BridgeKernelChain.lean#L38) |
| <a id="lemma-b-2"></a>Lemma B.2 | Scripted-prefix probability comparison | 25–27 | [`Bridge.ScriptLaw.appendix_B2`](PaperMath/Common/BridgeScriptActual.lean#L21)<br>[`Protocol.Rules.appendix_B2`](PaperMath/Appendix/B2General.lean#L133) |
| <a id="proposition-b-3"></a>Proposition B.3 [†](README.md#threshold-before-m4) | Interactive converse at arbitrary block width | 27–29 | [`appendix_B3`](PaperMath/Appendix/B3.lean#L64)<br>[`appendix_B29`](PaperMath/Common/BridgeKept.lean#L62) |
| <a id="proposition-b-4"></a>Proposition B.4 | Combining the two confidence branches | 29 | [`appendix_B4`](PaperMath/Appendix/B4.lean#L14) |
| <a id="lemma-b-5"></a>Lemma B.5 | Compatibility with a deterministic expert | 29–30 | [`Bridge.Dual.appendix_B5`](PaperMath/Common/BridgeDualConclusion.lean#L64)<br>[`Observation.Experiment.appendix_B5`](PaperMath/Appendix/B5.lean#L80) |
| <a id="proposition-b-6"></a>Proposition B.6 | Bounded blocks and the first failure | 31–35 | [`actual_lower`](PaperMath/Common/BridgeViewAllLower.lean#L85)<br>[`appendix_B6_upper`](PaperMath/Appendix/B6.lean#L32)<br>[`appendix_B59`](PaperMath/Appendix/B6Lower.lean#L53)<br>[`appendix_B49`](PaperMath/Common/BridgeViewPairChain.lean#L47)<br>[`appendix_B50`](PaperMath/Common/BridgeViewPairChain.lean#L75)<br>[`local_bound`](PaperMath/Common/BridgeViewPairLower.lean#L25)<br>[`appendix_B51_extended`](PaperMath/Common/BridgeViewExtended.lean#L54) |
| <a id="proposition-b-7"></a>Proposition B.7 | Nullity-dependent converse | 35 | [`comparison`](PaperMath/Common/BridgeNullity.lean#L44)<br>[`appendix_B7`](PaperMath/Appendix/B7.lean#L42) |
| <a id="b-future-witness-example"></a>Argument | Alternative histories requiring different futures | 29–30 | [`padded_witnesses`](PaperMath/Appendix/CrossStageWitness.lean#L129)<br>[`appendix_B_future_witness`](PaperMath/Appendix/CrossStageWitness.lean#L78) |
| <a id="b-positive-fee"></a>Argument | Strict positivity of the fee | 23, 27 | [`appendix_B3`](PaperMath/Common/BridgeBeforeFee.lean#L36) |
| <a id="b-signature-count"></a>Argument | Counting short paid-bit and completion signatures | 23–24 | [`exact_short`](PaperMath/Common/BridgeArrangements.lean#L68) |

<a id="group-3"></a>

## C · Candidate verification

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="lemma-c-1"></a>Lemma C.1 | Risk and length of a candidate test | 35–37 | [`appendix_C1`](PaperMath/Appendix/C1.lean#L43)<br>[`appendix_C1_linear_menu`](PaperMath/Appendix/C1.lean#L91) |
| <a id="corollary-c-2"></a>Corollary C.2 | Retries and fallback | 37–38 | [`appendix_C2`](PaperMath/Appendix/C2.lean#L22)<br>[`appendix_C2_singleton`](PaperMath/Appendix/C2.lean#L94)<br>[`appendix_C12`](PaperMath/Common/C2Draws.lean#L51) |

<a id="group-4"></a>

## D · Initial teaching

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="lemma-d-1"></a>Lemma D.1 | Covering by translates | 38–39 | [`appendix_D1`](PaperMath/Appendix/D1.lean#L108)<br>[`appendix_D1_singleton`](PaperMath/Appendix/D1.lean#L155) |
| <a id="proposition-d-2"></a>Proposition D.2 | Initial teaching from the record | 40 | [`appendix_D2`](PaperMath/Appendix/D2.lean#L248)<br>[`bounded_main`](PaperMath/Common/BridgeProduct.lean#L39) |
| <a id="d-worked-offset-lesson"></a>Argument | A lesson with an unknown offset and a wrong candidate | 39–40 | [`appendix_D23`](PaperMath/Common/BridgeOffsetCell.lean#L28)<br>[`wrong_cost`](PaperMath/Common/BridgeOffsetCell.lean#L60) |

<a id="group-5"></a>

## E · Fixed linear teaching

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="proposition-e-1"></a>Proposition E.1 | Fixed linear teaching | 41–42 | [`appendix_E1`](PaperMath/Appendix/E1.lean#L76)<br>[`appendix_E6`](PaperMath/Common/BridgeLabelSum.lean#L31) |

<a id="group-6"></a>

## F · Examples and comparisons

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="proposition-f-1"></a>Proposition F.1 | Approximation by lifted checks | 49–51 | [`appendix_F1`](PaperMath/Common/BridgeFixed.lean#L26)<br>[`proposal_chain`](PaperMath/Appendix/FNullityPrices.lean#L39) |
| <a id="corollary-f-2"></a>Corollary F.2 | Masked checks at equal rank | 51–54 | [`coded`](PaperMath/Common/BridgeBCH.lean#L16)<br>[`appendix_F2`](PaperMath/Appendix/F2.lean#L71)<br>[`appendix_F46`](PaperMath/Common/MissingFees.lean#L52) |
| <a id="corollary-f-3"></a>Corollary F.3 | When residual experiments determine the fee | 54–55 | [`appendix_F3`](PaperMath/Appendix/F3.lean#L93)<br>[`appendix_F54`](PaperMath/Appendix/F3.lean#L43) |
| <a id="f-47-calibration"></a>Argument | Calibration and past masks | 54 | [`linear_infimum`](PaperMath/Common/BridgeCalibrationOptimum.lean#L20)<br>[`appendix_F47`](PaperMath/Common/CalibrationThreshold.lean#L55) |
| <a id="f-1-f-5-deployment"></a>Argument | Parameters and fees of the masked coordinate family | 43–44, 95 | [`appendix_N9`](PaperMath/Appendix/FDeployment.lean#L69)<br>[`appendix_F5`](PaperMath/Common/CalibrationScale.lean#L70) |
| <a id="f-literal-baselines"></a>Argument | Zero-message and literal transmission baselines | 44–45, 95 | [`appendix_F_baselines`](PaperMath/Common/BridgeCalibrationRatio.lean#L49) |
| <a id="f-6-dense"></a>Argument | Future dependence under dense masks | 45 | [`appendix_F6`](PaperMath/Appendix/FDense.lean#L16)<br>[`future_needed`](PaperMath/Appendix/FDense.lean#L62) |
| <a id="f-relative-checks-geometry"></a>Argument | Rank and geometry of relative checks | 45, 47 | [`geometry`](PaperMath/Common/RelativeGeometry.lean#L84) |
| <a id="f-relative-checks-parameters"></a>Argument | Rational parameters for relative checks | 45 | [`confidence_limit`](PaperMath/Common/RelativePrices.lean#L80) |
| <a id="f-relative-checks-lesson"></a>Argument | Linear lessons and whole-chain risk for relative checks | 46–47 | [`explicit_fee`](PaperMath/Common/RelativeExplicit.lean#L92) |
| <a id="f-relative-checks-fee-comparison"></a>Argument | Relative checks versus literal transmission | 47 | [`relative_ratios`](PaperMath/Common/BridgeRelativeRatio.lean#L19) |

<a id="group-7"></a>

## G · Weighted balls and checks

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="lemma-g-1"></a>Lemma G.1 | Weighted Hamming balls | 56 | [`appendix_G1`](PaperMath/Appendix/G1.lean#L34)<br>[`appendix_G3_G5`](PaperMath/Appendix/GPackingDetails.lean#L59) |
| <a id="g-power-checks"></a>Argument | Power checks and minimum distance | 57 | [`appendix_G_power_checks`](PaperMath/Appendix/GPowerConstruction.lean#L35) |
| <a id="g-root-dependent-balls"></a>Argument | Weighted balls depending on the root | 56 | [`appendix_G_root_dependent_balls`](PaperMath/Appendix/GRootWeights.lean#L106) |

<a id="group-8"></a>

## H · Information and acquisition

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="proposition-h-1"></a>Proposition H.1 | Uniform-prior information bound | 57–58 | [`appendix_H1`](PaperMath/Common/BridgeReportCost.lean#L44)<br>[`appendix_H2`](PaperMath/Appendix/H1.lean#L39) |
| <a id="proposition-h-2"></a>Proposition H.2 | Singleton stages without expertise | 59–62 | [`equality`](PaperMath/Common/PrivateSingleton.lean#L18)<br>[`conditional_lower`](PaperMath/Common/BridgeSingleLower.lean#L65) |
| <a id="proposition-h-3"></a>Proposition H.3 | Single-block acquisition trade-off | 62–63 | [`proposition_H3`](PaperMath/Appendix/H3.lean#L46)<br>[`below_sqrt`](PaperMath/Common/BridgeConfidenceFamily.lean#L55) |
| <a id="corollary-h-4"></a>Corollary H.4 | Threshold for dropping the acquisition term | 63–64 | [`appendix_H4`](PaperMath/Appendix/H4.lean#L42)<br>[`necessary_family`](PaperMath/Common/BridgeConfidenceFamily.lean#L31) |
| <a id="h-dyadic"></a>Argument | An explicit rational family at logarithmic confidence | 58–59 | [`outside`](PaperMath/Appendix/H1.lean#L92) |
| <a id="h-price"></a>Argument | The price window | 59, 62 | [`unbounded`](PaperMath/Common/BridgePriceLimits.lean#L71)<br>[`vanishing`](PaperMath/Common/BridgePriceLimits.lean#L57) |
| <a id="h-singleton-confidence-consequence"></a>Argument | A necessary scale for singleton workflows | 62, 100 | [`divergence`](PaperMath/Common/PrivateLimit.lean#L17) |

<a id="group-9"></a>

## I · Coordinate information and parity

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="proposition-i-1"></a>Proposition I.1 | Missing-coordinate lower bound | 64 | [`appendix_I1`](PaperMath/Appendix/I1.lean#L112)<br>[`exact_I2`](PaperMath/Appendix/ISubmission.lean#L69) |
| <a id="lemma-i-2"></a>Lemma I.2 | Address function and fixed linear information | 65 | [`appendix_I2`](PaperMath/Appendix/I2.lean#L90) |
| <a id="i-fixed-record-linear-forms"></a>Argument | Linear forms determined by a fixed record | 65 | [`fixed_record_linear_information`](PaperMath/Common/FixedRecord.lean#L26)<br>[`exists_same_record_distinct_linear_value`](PaperMath/Common/FixedRecord.lean#L36) |
| <a id="i-majority-simulation"></a>Argument | Simulating an adaptive parity tree by majority | 66 | [`appendix_I_majority_simulation`](PaperMath/Appendix/IMajoritySimulation.lean#L115)<br>[`path_error`](PaperMath/Appendix/IMajorityTree.lean#L98) |
| <a id="i-code-comparison"></a>Argument | Comparing a coordinate record with a linear code | 65 | [`equal_rank_comparison`](PaperMath/Common/BridgeICodeComparison.lean#L20) |
| <a id="i-parity-observation-bound"></a>Argument | Parity reports and matched amplification | 66 | [`appendix_I_parity`](PaperMath/Appendix/IParity.lean#L51)<br>[`matched_amplification`](PaperMath/Appendix/IParity.lean#L79) |

<a id="group-10"></a>

## J · Complete single-block expertise

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="lemma-j-1"></a>Lemma J.1 | Correction followed by verification | 67–68 | [`lemma_J1`](PaperMath/Common/BridgeJCorrection.lean#L41)<br>[`appendix_J7_actual`](PaperMath/Common/CorrectionReach.lean#L25) |
| <a id="lemma-j-2"></a>Lemma J.2 | Finite checks at low confidence | 68–69 | [`whole_branch`](PaperMath/Common/BridgeJLow.lean#L59)<br>[`appendix_J2`](PaperMath/Appendix/J2.lean#L53) |
| <a id="lemma-j-3"></a>Lemma J.3 | Exact bounded-distance decoding | 70–71 | [`appendix_J3`](PaperMath/Appendix/J3.lean#L119)<br>[`unique_coefficients`](PaperMath/Common/PowerSystem.lean#L26) |
| <a id="proposition-j-4"></a>Proposition J.4 | Acquisition with a rank-limited expert | 75–76 | [`appendix_J4`](PaperMath/Appendix/J4.lean#L54)<br>[`appendix_J44_joint`](PaperMath/Common/RankMean.lean#L42) |
| <a id="corollary-j-5"></a>Corollary J.5 | Constant-confidence cost at sublinear rank | 76 | [`appendix_J5`](PaperMath/Common/BridgeNoLesson.lean#L63)<br>[`appendix_J45_threshold`](PaperMath/Common/BridgeJConstant.lean#L65) |
| <a id="j-isolation-strengthening"></a>Argument | Isolation and the geometric lower bound | 72 | [`appendix_J31_strict`](PaperMath/Common/CompleteDerivatives.lean#L37)<br>[`appendix_J32`](PaperMath/Appendix/JIsolation.lean#L94) |
| <a id="j-partial"></a>Argument | A family with partial expertise | 76 | [`partial_family`](PaperMath/Common/BridgeJPartial.lean#L43) |
| <a id="j-nonlinear"></a>Argument | Acquisition and the nonlinear geometric term | 66–67, 73 | [`appendix_J37`](PaperMath/Common/CompleteNonlinear.lean#L65)<br>[`appendix_J35`](PaperMath/Common/CompleteAcquisition.lean#L48) |
| <a id="j-linear"></a>Argument | The fixed-linear geometric term | 73–74 | [`appendix_J42`](PaperMath/Common/CompleteLinear.lean#L97)<br>[`appendix_J41_means`](PaperMath/Common/CompleteKernelMeans.lean#L52) |
| <a id="j-raw"></a>Argument | Bounds before acquisition absorption | 71–72, 74 | [`appendix_J24_actual`](PaperMath/Common/BridgeJRaw.lean#L60)<br>[`high_comparison`](PaperMath/Common/BridgeJDispatch.lean#L45) |
| <a id="j-power"></a>Argument | Power checks at high confidence | 72, 74 | [`power_linear_comparison`](PaperMath/Common/BridgeJDispatch.lean#L20)<br>[`appendix_J29_actual`](PaperMath/Common/BridgeJPower.lean#L52) |

<a id="group-11"></a>

## K · Residual-kernel certificates

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="lemma-k-1"></a>Lemma K.1 | Residual characterization of linear teaching | 76–78, 97 | [`appendix_K1`](PaperMath/Appendix/K1.lean#L125)<br>[`matrix_K8`](PaperMath/Common/ResidualMatrix.lean#L46) |

<a id="group-12"></a>

## L · Graph parity

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="lemma-l-1"></a>Lemma L.1 | Cycle certificates and boundary checks | 80–81 | [`appendix_L1`](PaperMath/Appendix/L1.lean#L14)<br>[`equation_L3_boundary`](PaperMath/Common/GraphBoundaryRows.lean#L19) |
| <a id="lemma-l-2"></a>Lemma L.2 | Existence of high-girth graph inputs | 81–82 | [`appendix_L2`](PaperMath/Appendix/L2.lean#L59)<br>[`equation_L7`](PaperMath/Common/GraphSurvival.lean#L21) |
| <a id="proposition-l-3"></a>Proposition L.3 | Single-block graph records | 82–83, 85, 94 | [`appendix_L3`](PaperMath/Appendix/L3.lean#L16)<br>[`equation_L16`](PaperMath/Common/BridgeGraphInfimum.lean#L15) |
| <a id="corollary-l-4"></a>Corollary L.4 | Graph records under arbitrary past masks | 84–85, 95 | [`appendix_L4`](PaperMath/Appendix/L4.lean#L16)<br>[`equation_L23`](PaperMath/Common/BridgeGraphMasked.lean#L38) |
| <a id="lemma-l-5"></a>Lemma L.5 | A correction sketch for partial records | 85–87 | [`appendix_L5`](PaperMath/Appendix/L5.lean#L44)<br>[`rational_witness_L5`](PaperMath/Common/GraphFixedDraw.lean#L28) |
| <a id="lemma-l-6"></a>Lemma L.6 | Execution of the graph correction proposal | 87–88 | [`equation_L34`](PaperMath/Common/BridgeGraphExactFee.lean#L15)<br>[`appendix_L6`](PaperMath/Appendix/L6.lean#L45) |
| <a id="lemma-l-7"></a>Lemma L.7 | Two graph lower bounds at every confidence | 88–89 | [`equation_L37`](PaperMath/Common/BridgeGraphLower.lean#L20)<br>[`appendix_L7`](PaperMath/Appendix/L7.lean#L35) |
| <a id="theorem-l-8"></a>Theorem L.8 | Graph-parity fees at every confidence | 89–90, 95 | [`selected_L46`](PaperMath/Common/BridgeGraphScale.lean#L16)<br>[`appendix_L8`](PaperMath/Appendix/L8.lean#L60) |
| <a id="l-17-two-baseline-comparisons"></a>Argument | Two graph-record baselines | 83, 94 | [`equation_L17`](PaperMath/Common/BridgeGraphBasis.lean#L13)<br>[`zero_record_L17`](PaperMath/Common/BridgeGraphBasis.lean#L48) |
| <a id="l-geometric-confidence-threshold"></a>Argument | The geometric confidence threshold for graph records | 90, 95 | [`threshold_family`](PaperMath/Common/BridgeGraphFamily.lean#L44) |

<a id="group-13"></a>

## M · Conditioning and retention

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="lemma-m-1"></a>Lemma M.1 | Accounting on a retained event | 90 | [`appendix_M1`](PaperMath/Common/BridgeRetainConclusion.lean#L34)<br>[`appendix_M1_entropy_accounting`](PaperMath/Appendix/M1.lean#L61) |
| <a id="remark-m-2"></a>Remark M.2 | Messages can change likelihoods | 91 | [`appendix_M2`](PaperMath/Common/BridgeAdvicePrefix.lean#L57) |
| <a id="remark-m-3"></a>Remark M.3 | Conditioning on advice can couple stages | 91 | [`appendix_M3`](PaperMath/Common/BridgeAdvicePosterior.lean#L58) |
| <a id="m-noiseless-fractional-verification"></a>Argument | Noiseless fractional verification with a supplied root | 92 | [`appendix_M_noiseless_fractional_verification`](PaperMath/Appendix/MNoiselessVerification.lean#L57)<br>[`sound_verifier_lower`](PaperMath/Common/NoiselessTape.lean#L158) |
| <a id="m-retention-actual-cost-identity"></a>Argument [†](README.md#threshold-before-m4) | Actual fees on the retained event and the threshold before (M.4) | 91 | [`appendix_M4`](PaperMath/Common/BridgeRetainApplication.lean#L25)<br>[`branches`](PaperMath/Common/BridgeRetainApplication.lean#L42)<br>[`witness`](PaperMath/Common/BridgeRetainExample.lean#L61)<br>[`strict_height_iff`](PaperMath/Common/BridgeRetainStrict.lean#L16) |

<a id="group-14"></a>

## N · Applications and variants

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="proposition-n-1"></a>Proposition N.1 | Bounded-arity parity observations | 48, 96 | [`PaperMath.Sensors.appendix_N1`](PaperMath/Common/SensorMain.lean#L49)<br>[`PaperMath.LocalParity.appendix_N1`](PaperMath/Appendix/N1.lean#L58) |
| <a id="proposition-n-2"></a>Proposition N.2 | Common mathematical guarantees for the constructions | 48–49, 96–97 | [`appendix_N2`](PaperMath/Common/BridgeRoundedTable.lean#L54) |
| <a id="proposition-n-3"></a>Proposition N.3 | Unanchored relational calibration | 98–99 | [`cost_N3`](PaperMath/Common/BridgeExamples.lean#L54)<br>[`uniform_limits`](PaperMath/Common/ForestUniform.lean#L32) |
| <a id="n-incomparable-records-example"></a>Argument | Incomparable records with identical stage spaces | 43, 94 | [`incomparable_N4`](PaperMath/Common/BridgeDesignExample.lean#L65) |
| <a id="n-evidence-basis"></a>Argument | Evidence bases and submission in the original coordinates | 96 | [`optimum`](PaperMath/Common/BridgeEvidenceProfiles.lean#L48)<br>[`evidence_N10`](PaperMath/Common/SensorBasis.lean#L48) |
| <a id="n-representation-access-ratios"></a>Argument | Representation and access ratios | 42, 92–93 | [`growing_N1`](PaperMath/Common/BridgeDesignRatios.lean#L45)<br>[`initial_N1`](PaperMath/Common/BridgeDesignRatios.lean#L24) |
| <a id="n-finite-design-minimization"></a>Argument | Minimization over finite knowledge designs | 42–43, 93 | [`finite_N2`](PaperMath/Common/BridgeDesignChoice.lean#L16) |
| <a id="n-stage-space-equivalence"></a>Argument | Equal stage spaces and equivalent fee bounds | 43, 93–94 | [`diagonal_N4`](PaperMath/Common/BridgeDesignStage.lean#L36)<br>[`information_N4`](PaperMath/Common/BridgeDesignStage.lean#L16) |
| <a id="n-complete-block-corollaries"></a>Argument | Single-block consequences of complete expertise | 93 | [`complete_table_members`](PaperMath/Common/BridgeDesignTable.lean#L13) |
| <a id="n-summed-rank-envelope"></a>Argument | The rank envelope summed over stages | 96 | [`rank_N3`](PaperMath/Common/BridgeDesignRank.lean#L16) |
| <a id="n-general-code-evaluation"></a>Argument | Certificates and fees for general binary codes | 96 | [`code_N3`](PaperMath/Common/BridgeDesignCode.lean#L17) |

<a id="group-15"></a>

## O · Binary distinction

| Paper item | Mathematical content | PDF page | Lean entry points |
|---|---|---|---|
| <a id="o-binary-distinction"></a>Argument | Binary distinction with priced observations | 99–100 | [`exponential`](PaperMath/Common/BinaryPrice.lean#L33)<br>[`workflow_comparison`](PaperMath/Common/BinaryScope.lean#L28) |

† The strict threshold preceding (M.4) uses the remaining case of Proposition B.3 after (B.19). When K/γ ≥ Φ/2^14, (B.18) already holds. The low-fee case K/γ < Φ/2^14 gives the strict inequality. The identity (M.4) and the conclusion of Proposition B.3 hold with this split.
