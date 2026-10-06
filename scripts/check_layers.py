#!/usr/bin/env python3
"""Check the project import DAG, layer order, and abstract-cutting boundary."""

from pathlib import Path
import re
import sys
from typing import Dict, List, Optional, Set

ROOT = Path(__file__).resolve().parents[1]
SOURCE_ROOT = ROOT / "Boltzmann"
IMPORT = re.compile(
    r"^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)", re.MULTILINE
)

# Equal ranks may import one another; cycles are checked separately.  Spikes
# and examples sit above the production library, so production modules cannot
# acquire a dependency on them accidentally.
TOP_LEVEL_RANK = {
    "Basic": 0,
    "Combinatorics": 0,
    "ForMathlib": 0,
    "HardSphere": 3,
    "Kinetic": 1,
    # Molecule reductions consume hard-sphere trajectory semantics, while the
    # truncated and partial hard-sphere dynamics consume molecule reductions.
    # They therefore form one coupled source layer; acyclicity is enforced
    # separately below on the module-level import graph.
    "Molecule": 3,
    "Statistical": 3,
    "Expansion": 4,
    "Integral": 5,
    "Cutting": 6,
    "Estimates": 7,
    "Approximation": 7,
    "Error": 7,
    "Main": 8,
    "Spikes": 9,
    "Examples": 9,
}

# These estimate/assembly consumers retain their historical HardSphere paths.
# Assign their whole modules to Estimates; edge comparisons, cycle detection,
# and the abstract-cutting boundary remain unchanged.
EXPLICIT_MODULE_RANK = {
    # Actual-object blueprint contracts are Main assemblies at their historical
    # Estimates paths. This changes module placement, not cycle/boundary checks.
    "Boltzmann.Estimates.BlueprintClassIntegralRateContract": 8,
    "Boltzmann.Estimates.BlueprintEarlierLayerClassRateContract": 8,
    "Boltzmann.Estimates.BlueprintProposition62FromClassRates": 8,
    "Boltzmann.Estimates.BlueprintUniformClassRateSums": 8,
    "Boltzmann.Estimates.BlueprintNativeLayerRecursion": 8,
    "Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion": 8,
    "Boltzmann.Estimates.Section92ActualCoveredOriginalPlusAmplitude": 8,
    "Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSource": 8,
    "Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSpatialBox": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitude": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWordTestB": 8,
    "Boltzmann.Estimates.Section92ActualSelectedAtomsB": 8,
    # {33B} B chain on the extended co-spine: consumes the rank-8 Section 9.2 covered word modules.
    "Boltzmann.Estimates.MixedFixedRootCompositionReorderWordB": 8,
    "Boltzmann.Estimates.MixedFixedRootCompositionReorderWordGraphB": 8,
    "Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEventB": 8,
    "Boltzmann.Estimates.Section92ActualCanonicalNodeStepsB": 8,
    "Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB": 8,
    "Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB2": 8,
    "Boltzmann.Estimates.Section92ActualCoveredRestoredWordGaussianB": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWord975AssemblyB": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitudeGraphB": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWordOuterIntegralB": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWordSpeedGaussianB": 8,
    "Boltzmann.Estimates.Section92ActualEventFoldB": 8,
    "Boltzmann.Estimates.Section92ActualEventSectorB": 8,
    "Boltzmann.Estimates.Section92ActualOriginalPrefixTransitionReadbackB": 8,
    "Boltzmann.Estimates.Section92ActualOriginalPrefixUnpaidSpeedAtomsB": 8,
    "Boltzmann.Estimates.Section92ActualPrefixRestrictionSupportB": 8,
    "Boltzmann.Estimates.Section92ActualThirtyThreeBLeafSupport": 8,
    "Boltzmann.Estimates.Section92ActualThirtyThreeBLeafTimeDomainB": 8,
    "Boltzmann.Estimates.Section92ActualThirtyThreeBNodeMassB": 8,
    "Boltzmann.Estimates.Section92ActualThirtyThreeBNodeSeparationB": 8,
    "Boltzmann.Estimates.Section92ActualWordComponentFactorB": 8,
    "Boltzmann.Estimates.Section92ActualWordVelocityImageB": 8,
    "Boltzmann.Molecule.MixedFixedRootCompositionReorderObservationB": 8,
    # {33B} B chain, batch 2 ({33A} fold, good {3} events, event and terminal transfers, per-leaf
    # rate and counts, full assembly, velocity tail, per-candidate leaf sum): consumes the rank-8
    # Section 9.2 modules.
    "Boltzmann.Estimates.Section92ActualCandidateLeafSum": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWordFullAssemblyB": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWordVelocityTailB": 8,
    "Boltzmann.Estimates.Section92ActualEventTransfersB": 8,
    "Boltzmann.Estimates.Section92ActualGoodThreeEventParent": 8,
    "Boltzmann.Estimates.Section92ActualIsolatedEventTransfersB": 8,
    "Boltzmann.Estimates.Section92ActualLeafCountsB": 8,
    "Boltzmann.Estimates.Section92ActualPerLeafRateB": 8,
    "Boltzmann.Estimates.Section92ActualTerminalEventTransferB": 8,
    "Boltzmann.Estimates.Section92ActualTerminalTransferB": 8,
    "Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEvent": 8,
    "Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEventO": 8,
    "Boltzmann.Estimates.Section92ActualThirtyThreeAFoldSupport": 8,
    "Boltzmann.Estimates.Section92ActualThirtyThreeANodeCost": 8,
    # {33B} B chain, batch 3 (link-weighted payment, fold, outer integral and assemblies, event and link
    # dispatch, prefix readers, good {3}/{4}/{33A} transfers, (9.54) counts, Section 9.2 assembly):
    # consumes the rank-8 Section 9.2 modules.
    "Boltzmann.Estimates.Section92ActualEventDispatchB": 8,
    "Boltzmann.Estimates.Section92ActualEventDispatchDerivedB": 8,
    "Boltzmann.Estimates.Section92ActualGoodFourTransferB": 8,
    "Boltzmann.Estimates.Section92ActualGoodThreeExternalTransferB": 8,
    "Boltzmann.Estimates.Section92ActualGoodThreeTransfersB": 8,
    "Boltzmann.Estimates.Section92ActualLinkActualLedgerB": 8,
    "Boltzmann.Estimates.Section92ActualLinkAssignmentB": 8,
    "Boltzmann.Estimates.Section92ActualLinkDeficitAbsorptionB": 8,
    "Boltzmann.Estimates.Section92ActualLinkDeficitInputB": 8,
    "Boltzmann.Estimates.Section92ActualLinkDispatchB": 8,
    "Boltzmann.Estimates.Section92ActualLinkEmptyLedgerB": 8,
    "Boltzmann.Estimates.Section92ActualLinkEmptyMatchingB": 8,
    "Boltzmann.Estimates.Section92ActualLinkLeafRouteB": 8,
    "Boltzmann.Estimates.Section92ActualLinkReadOnceB": 8,
    "Boltzmann.Estimates.Section92ActualLinkTerminalLinksB": 8,
    "Boltzmann.Estimates.Section92ActualLinkWeighted975AssemblyB": 8,
    "Boltzmann.Estimates.Section92ActualLinkWeightedEventsB": 8,
    "Boltzmann.Estimates.Section92ActualLinkWeightedFoldB": 8,
    "Boltzmann.Estimates.Section92ActualLinkWeightedFullAssemblyB": 8,
    "Boltzmann.Estimates.Section92ActualLinkWeightedOuterB": 8,
    "Boltzmann.Estimates.Section92ActualLinkWeightedPaymentB": 8,
    "Boltzmann.Estimates.Section92ActualLinkWeightedSectorB": 8,
    "Boltzmann.Estimates.Section92ActualLinkWeightedTerminalB": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoAssembly": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoDeficitAssembly": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoDeficitBridge": 8,
    "Boltzmann.Estimates.Section92ActualPrefixBlockReaderB": 8,
    "Boltzmann.Estimates.Section92ActualPrefixClockSupportB": 8,
    "Boltzmann.Estimates.Section92ActualPrefixPortIdentificationB": 8,
    "Boltzmann.Estimates.Section92ActualTerminalFourCertificateB": 8,
    "Boltzmann.Estimates.Section92ActualThirtyThreeATransferB": 8,
    "Boltzmann.Estimates.Section92Eq954InputsB": 8,
    # {33B} B chain, batch 4 (good {44} event mass without the regularity after fixing, uniform node
    # inputs and terminal reading of the link route, good {44} certificate and terminal transfers, ledger
    # transfers, Section 9.2 matched-empty reduction): consumes the rank-8 Section 9.2 modules.
    "Boltzmann.Estimates.Section92ActualFortyFourCertificateB": 8,
    "Boltzmann.Estimates.Section92ActualFortyFourRegularityFreeTransfersB": 8,
    "Boltzmann.Estimates.Section92ActualFortyFourTransfersDerivedB": 8,
    "Boltzmann.Estimates.Section92ActualLinkInputsB": 8,
    "Boltzmann.Estimates.Section92ActualLinkTerminalFourB": 8,
    "Boltzmann.Estimates.Section92ActualLinkTerminalReadingB": 8,
    "Boltzmann.Estimates.Section92ActualLinkUniformInputsB": 8,
    # {33B} B chain, batch 5 (matched-empty reduction, ledger transfers and witness deficit route, empty
    # ends of layer-refining deletions, empty-end cut, step and prefix-lift equivariance and factor,
    # Proposition 9.7 no-O-born export, witness ledger route and terminal statement, Section 9.2 no-O-born
    # assembly and rate, cell symmetrization): consumes the rank-8 Section 9.2 modules.
    "Boltzmann.Estimates.Section92ActualCellSymmetrizationB": 8,
    "Boltzmann.Estimates.Section92ActualEmptyEndFactorB": 8,
    "Boltzmann.Estimates.Section92ActualEmptyEndLiftB": 8,
    "Boltzmann.Estimates.Section92ActualLinkLedgerTransfersB": 8,
    "Boltzmann.Estimates.Section92ActualLinkLedgerWitnessB": 8,
    "Boltzmann.Estimates.Section92ActualLinkWitnessDeficit2B": 8,
    "Boltzmann.Estimates.Section92ActualLinkWitnessDeficitB": 8,
    "Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalStatementB": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoMatchedEmptyReduction": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoNoOBornAssembly": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoNoOBornAssemblyRate": 8,
    # {33B} B chain, batch 6 (matched-empty terminal payment and the Section 9.2 closure: witness and
    # symmetrized per-leaf inputs, per-candidate leaf-sum producer and scaled rate head): consumes the
    # rank-8 Section 9.2 modules.
    "Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalProof2B": 8,
    "Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalProofB": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoClosure": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoClosureSymmetrized": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoClosureTarget": 8,
    "Boltzmann.Estimates.Section92ActualNinePointTwoClosureWitness": 8,
    # Proposition 6.1 closure, batch 7 (Proposition 6.1 class rates, counts and sums, NoTwo-keyed Choice-2
    # chain, gain packages, tree tail, sided fixed-top spine and leaf factories): 20 modules import rank-8
    # modules registered on main, directly or through another new module; Section14GeneralTreeRootBoundary
    # imports the rank-7 module Section14OriginalTreeNormalization (a recorded hand decision).
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateBranchDominationProof": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateBranchGeneric": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateFarPair": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeaves": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNear": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNearProof": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNearProofLeaf": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNearProofTree": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNumericsProof": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateOmittedCountProof": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateParallel": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRatePiece": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateTallyBranch": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateTallyBranchFar": 8,
    "Boltzmann.Estimates.Section14ChoiceTwoClassBolRateTallyBranchFold": 8,
    "Boltzmann.Estimates.Section14SingleAtomLeafFactoryFar": 8,
    "Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarInner": 8,
    "Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarOuter": 8,
    "Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarPairProof": 8,
    "Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarTree": 8,
    "Boltzmann.Molecule.Section14GeneralTreeRootBoundary": 7,
    # Proposition 6.3 and Theorem 1, batch 8 (small-width Proposition 6.3 head, Section 15 exports, class
    # coverage, class statement, DOWN-word exports and rate absorption, truncation-source per-leaf input,
    # supplied-class rate, its proof and the (6.5) assembly): 25 modules import rank-8 modules registered
    # on main, directly or through another new module; Section15SuppliedClassRate imports the rank-8
    # module ConcreteModel, SpatialEssentialDensityBound (a recorded hand decision);
    # Section15SuppliedClassRateLOne imports the rank-8 module ConcreteModel, TheoremOneMassNormalization
    # (a recorded hand decision).
    "Boltzmann.Estimates.Section15ClassCoverageFirstLayer": 8,
    "Boltzmann.Estimates.Section15ClassCoveragePositive": 8,
    "Boltzmann.Estimates.Section15ClassCoverageReadback": 8,
    "Boltzmann.Estimates.Section15ClassCoverageSupply": 8,
    "Boltzmann.Estimates.Section15ExportEq954": 8,
    "Boltzmann.Estimates.Section15QuantitativeLayerBound": 8,
    "Boltzmann.Estimates.Section15RateAbsorption": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRate": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateBranches": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateBranchesCarrier": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateCandidateBound": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateCandidates": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateClassBound": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateCore": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateLOne": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateLeafSum": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateProof": 8,
    "Boltzmann.Estimates.Section15SuppliedClassRateSourceRate": 8,
    "Boltzmann.Estimates.Section6ActualEquation65SuppliedClassSum": 8,
    "Boltzmann.Estimates.Section6ActualFullTruncationPreviousResidualPayment": 8,
    "Boltzmann.Estimates.Section6ActualSignedFullSourceMinimalPaid": 8,
    "Boltzmann.Estimates.Section6ActualTruncationPreviousResidualFamilyBound": 8,
    "Boltzmann.Estimates.Section6ActualTruncationPreviousResidualOrbitBound": 8,
    "Boltzmann.Estimates.Section92TruncationMemberInputs": 8,
    "Boltzmann.Estimates.Section92TruncationMemberOuter": 8,
    "Boltzmann.Estimates.Section92TruncationMemberPerLeaf": 8,
    "Boltzmann.Estimates.Section92TruncationMemberPrefactor": 8,
    # Proposition 6.2 and equation (3.20), batch 9 (standalone Proposition 6.2 and equation (3.20)): 1
    # module imports rank-8 modules registered on main, directly or through another new module.
    "Boltzmann.Estimates.Section6ActualEquation320ProofForm": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWordSpeedGaussian": 8,
    "Boltzmann.Estimates.Section92ActualCoveredRestoredWordGaussian": 8,
    "Boltzmann.Estimates.Section92ActualCanonicalPrefixJoint": 8,
    "Boltzmann.Estimates.Section92ActualGoodThreeTimesNearClock": 8,
    "Boltzmann.Estimates.Section92ActualOriginalPrefixTransitionReadback": 8,
    "Boltzmann.Estimates.Prop97ActualSourceFamilyQualification": 8,
    "Boltzmann.Estimates.Prop97ActualRegularImagePlusIngress": 8,
    "Boltzmann.Estimates.Prop97ActualFirstErrorImagePlusIngress": 8,
    "Boltzmann.Estimates.BlueprintActualImageClassRateAssembly": 8,
    # Rooted per-candidate rates: consumes the rank-8 actual image assembly.
    "Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates": 8,
    "Boltzmann.Estimates.Section6ActualEquation320AllSource": 8,
    "Boltzmann.Estimates.Section92ActualOriginalNormalThreeGaussianInventory": 8,
    "Boltzmann.Estimates.Section92ActualCoveredPlusVelocityTailConnected": 8,
    "Boltzmann.Estimates.Section92ThirtyThreeBLeafKernelMass": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWord975Assembly": 8,
    "Boltzmann.Estimates.Section92ActualCoveredOriginalPlusVelocityTail": 8,
    "Boltzmann.Estimates.Section92ActualWordComponentFactor": 8,
    "Boltzmann.Estimates.Section92ActualCoveredOriginalPlusDyadicReserve": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWeightedCanonicalThreeEvent": 8,
    "Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEvent": 8,
    "Boltzmann.Estimates.Section92ActualCoveredLatticeSourceEnvelope": 8,
    "Boltzmann.Estimates.Section92ActualCoveredWordOuterIntegral": 8,
    "Boltzmann.Estimates.ActualWordCanonicalPrefixPhysicalLayers": 8,
    "Boltzmann.Estimates.Section14ActualFNativePaperStep": 8,
    "Boltzmann.Estimates.Section6ActualCumulantIntegralSum": 8,
    "Boltzmann.Estimates.Section6ActualFirstErrorIntegralSum": 8,
    "Boltzmann.Estimates.Section6ActualFirstErrorSource": 8,
    "Boltzmann.Estimates.Section6ActualFirstErrorZero": 8,
    "Boltzmann.Estimates.Section6ActualFirstLayerErrorIntegralSum": 8,
    "Boltzmann.Estimates.Section6ActualFirstLayerTruncationIntegralSource": 8,
    "Boltzmann.Estimates.Section6ActualFirstLayerTruncationMajorant": 8,
    "Boltzmann.Estimates.Section6ActualTruncationPreviousCorrelationSource": 8,
    "Boltzmann.Estimates.Section6ActualPreviousHistoryEndpoint": 8,
    "Boltzmann.Estimates.Section6ActualPositiveLayerTruncationSplice": 8,
    "Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointBirthChart": 8,
    "Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointOutputChart": 8,
    "Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointSource": 8,
    "Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPaperSum": 8,
    "Boltzmann.Estimates.Section6ActualPositiveLayerTruncationBadMass": 8,
    "Boltzmann.Molecule.MixedFixedRootCompositionBlocksSteps": 7,
    "Boltzmann.Molecule.MixedFixedRootCompositionBlocks": 7,
    "Boltzmann.Molecule.MixedFixedRootCompositionBlocksOutput": 7,
    "Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback": 8,
    "Boltzmann.Estimates.Section6ActualZeroPriorLayerTruncationClassReadback": 8,
    "Boltzmann.Estimates.Section6ActualFullTruncationClassReadback": 8,
    "Boltzmann.Estimates.Section15QuantitativeActualTopPieceReadback": 8,
    "Boltzmann.Estimates.Section15ActualFullTruncationCountClassBridge": 8,
    "Boltzmann.Estimates.Section6ActualTruncationSection15Source": 8,
    "Boltzmann.Estimates.Section6ActualFirstLayerAmbientTail": 8,
    "Boltzmann.Estimates.Section6ActualFirstLayerTruncationClassSum": 8,
    "Boltzmann.Estimates.Section6ActualPositiveLayerTruncationQualification": 8,
    "Boltzmann.Estimates.Section6ActualPositiveLayerTruncationIntegralSource": 8,
    "Boltzmann.HardSphere.Proposition75InitialGainGeometricPlusIntegral": 8,
    "Boltzmann.Estimates.Section6ActualResidualBudget": 8,
    "Boltzmann.Estimates.Section6ActualResidualPaymentWidth": 8,
    "Boltzmann.HardSphere.Section5SupportedClassEpsilonCoefficient": 7,
    "Boltzmann.HardSphere.Section5ActualResidualFamilyNormBound": 7,
    "Boltzmann.HardSphere.Section5ActualResidualFamilyIteration": 7,
    # Actual initial-data construction and its layer-state assembly consume Main.
    "Boltzmann.HardSphere.Section5ActualInitialCoherentCumulant": 8,
    "Boltzmann.HardSphere.Section5ActualMeasurableLayerApproximation": 8,
    "Boltzmann.HardSphere.Equation571InitialGainForest": 7,
    "Boltzmann.HardSphere.Section5InitialGainForestWeight": 7,
    "Boltzmann.HardSphere.Section5InitialGainForestIntegrable": 7,
    "Boltzmann.HardSphere.Section5InitialGainLocalGraphBound": 7,
    "Boltzmann.HardSphere.Section5InitialGainLocalPenroseBound": 7,
    "Boltzmann.HardSphere.Section5ActualInitialCumulantLocalSeries": 8,
    "Boltzmann.HardSphere.Section5ActualInitialCumulantLocalGraph": 8,
    "Boltzmann.HardSphere.Section5ActualInitialGainCumulantBound": 8,
    "Boltzmann.HardSphere.Equation571InitialGainLinkForest": 7,
    "Boltzmann.HardSphere.Section5ActualConstructedErrorFamily": 8,
    "Boltzmann.HardSphere.Section5InitialGainActualErrorWholeBound": 8,
    "Boltzmann.HardSphere.Section5InitialGainActualFamily": 8,
    "Boltzmann.HardSphere.Section5InitialGainActualLayerPaperBound": 8,
    "Boltzmann.HardSphere.Section5InitialGainActualLayerWholeBound": 8,
    "Boltzmann.HardSphere.Section5InitialGainCandidateQualification": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorHistoryComparison": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorHistoryCoordinates": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorHistoryInput": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorHistoryIntegral": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorHistoryPrefix": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorHistoryProduct": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorHistoryRaw": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorPaperBound": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorSource": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorSourceFaithfulness": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorSourceTarget": 7,
    "Boltzmann.HardSphere.Section5InitialGainErrorWholeSum": 7,
    "Boltzmann.HardSphere.Section5InitialGainFirstPaperExpansion": 8,
    "Boltzmann.HardSphere.Section5InitialGainFirstSourceInjection": 7,
    "Boltzmann.HardSphere.Section5InitialGainFirstSourcePaper": 8,
    "Boltzmann.HardSphere.Section5InitialGainForestRealization": 7,
    "Boltzmann.HardSphere.Section5InitialGainForestRelabeling": 7,
    "Boltzmann.HardSphere.Section5InitialGainForestWeightRelabeling": 7,
    "Boltzmann.HardSphere.Section5InitialGainFullSourceGeometricHistoryIntegral": 7,
    "Boltzmann.HardSphere.Section5InitialGainFullSourceHistoryCoordinates": 7,
    "Boltzmann.HardSphere.Section5InitialGainFullSourcePaperHistory": 7,
    "Boltzmann.HardSphere.Section5InitialGainFullSourcePaperRecurrence": 7,
    "Boltzmann.HardSphere.Section5InitialGainFullSourcePaperSum": 7,
    "Boltzmann.HardSphere.Section5InitialGainFullSourceTarget": 7,
    "Boltzmann.HardSphere.Section5InitialGainFullSourceWholeSum": 7,
    "Boltzmann.HardSphere.Section5InitialGainGeometricHistoryProduct": 7,
    "Boltzmann.HardSphere.Section5InitialGainMarkedInputNaturality": 7,
    "Boltzmann.HardSphere.Section5InitialGainMarkedPaperNaturality": 7,
    "Boltzmann.HardSphere.Section5InitialGainPaperHistoryGeometricReadback": 7,
    "Boltzmann.HardSphere.Section5InitialGainRecursiveSource": 7,
    "Boltzmann.HardSphere.Section5InitialGainSourceDecoration": 7,
    "Boltzmann.HardSphere.Section5InitialGainSourceFaithfulness": 7,
    "Boltzmann.HardSphere.Section5InitialGainWholeSourceFaithfulness": 7,
}

HARD_SPHERE_FOUNDATIONS = {
    "Collision",
    "CollisionNormalReversal",
    "Configuration",
    "Geometry",
    "SphereMeasure",
    "SphereReflection",
}
ABSTRACT_CUTTING_PREFIX = "Boltzmann.Cutting.Abstract"
ABSTRACT_FORBIDDEN_PREFIXES = (
    "Boltzmann.HardSphere.Flow",
    "Boltzmann.Statistical",
    "Boltzmann.Integral.Realization",
    "Boltzmann.Estimates",
    "Boltzmann.Approximation",
    "Boltzmann.Error",
    "Boltzmann.Main",
    "Boltzmann.Spikes",
)


def module_name(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def source_files() -> List[Path]:
    return sorted(SOURCE_ROOT.rglob("*.lean"))


def internal_imports(path: Path) -> List[str]:
    text = path.read_text(encoding="utf-8")
    return [name for name in IMPORT.findall(text) if name.startswith("Boltzmann.")]


def layer(module: str) -> Optional[int]:
    parts = module.split(".")
    if len(parts) < 2 or parts[0] != "Boltzmann":
        return None
    if module in EXPLICIT_MODULE_RANK:
        return EXPLICIT_MODULE_RANK[module]
    top = parts[1]
    if top == "HardSphere" and len(parts) >= 3:
        return 1 if parts[2] in HARD_SPHERE_FOUNDATIONS else 3
    return TOP_LEVEL_RANK.get(top)


def is_prefix(module: str, prefix: str) -> bool:
    return module == prefix or module.startswith(prefix + ".")


def find_cycle(graph: Dict[str, List[str]]) -> Optional[List[str]]:
    state: Dict[str, int] = {}
    stack: List[str] = []

    def visit(node: str) -> Optional[List[str]]:
        state[node] = 1
        stack.append(node)
        for neighbor in graph.get(node, []):
            if neighbor not in graph:
                continue
            if state.get(neighbor, 0) == 0:
                cycle = visit(neighbor)
                if cycle is not None:
                    return cycle
            elif state.get(neighbor) == 1:
                start = stack.index(neighbor)
                return stack[start:] + [neighbor]
        stack.pop()
        state[node] = 2
        return None

    for node in sorted(graph):
        if state.get(node, 0) == 0:
            cycle = visit(node)
            if cycle is not None:
                return cycle
    return None


def transitive_imports(start: str, graph: Dict[str, List[str]]) -> Set[str]:
    seen: Set[str] = set()
    pending = list(graph.get(start, []))
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        pending.extend(graph.get(module, []))
    return seen


def main() -> int:
    files = source_files()
    paths = {module_name(path): path for path in files}
    graph = {module: internal_imports(path) for module, path in paths.items()}
    failures: List[str] = []

    for module, path in sorted(paths.items()):
        source_layer = layer(module)
        if source_layer is None:
            failures.append(
                "%s: no layer is assigned to module %s"
                % (path.relative_to(ROOT), module)
            )
            continue
        for dependency in graph[module]:
            if dependency not in paths:
                failures.append(
                    "%s: internal import has no source file: %s"
                    % (path.relative_to(ROOT), dependency)
                )
                continue
            dependency_layer = layer(dependency)
            if dependency_layer is None:
                failures.append(
                    "%s: imported module has no layer: %s"
                    % (path.relative_to(ROOT), dependency)
                )
            elif dependency_layer > source_layer:
                failures.append(
                    "%s: layer %d module imports higher layer %d module %s"
                    % (path.relative_to(ROOT), source_layer, dependency_layer, dependency)
                )
            if module.startswith("Boltzmann.ForMathlib.") and not dependency.startswith(
                "Boltzmann.ForMathlib."
            ):
                failures.append(
                    "%s: ForMathlib module imports project-specific module %s"
                    % (path.relative_to(ROOT), dependency)
                )

    cycle = find_cycle(graph)
    if cycle is not None:
        failures.append("import cycle: " + " -> ".join(cycle))

    for module, path in sorted(paths.items()):
        if not is_prefix(module, ABSTRACT_CUTTING_PREFIX):
            continue
        for dependency in sorted(transitive_imports(module, graph)):
            if any(is_prefix(dependency, prefix) for prefix in ABSTRACT_FORBIDDEN_PREFIXES):
                failures.append(
                    "%s: abstract cutting transitively imports forbidden module %s"
                    % (path.relative_to(ROOT), dependency)
                )

    if failures:
        for failure in failures:
            print("ERROR: " + failure)
        print("Layer check failed with %d error(s)." % len(failures))
        return 1

    edge_count = sum(len(imports) for imports in graph.values())
    print(
        "Import-layer check passed (%d modules, %d internal edges)."
        % (len(graph), edge_count)
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
