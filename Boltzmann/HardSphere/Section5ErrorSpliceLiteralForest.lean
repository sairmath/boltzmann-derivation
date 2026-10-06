module

public import Boltzmann.HardSphere.Section5ErrorSpliceTopClusters
public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge

/-!
# The literal initial forest qualifies the actual error splice

Locked source: the initial forest in (5.71) and (5.87), the reconstruction
(5.88), and the error modification following (5.95), printed pages 54,
57--59 of arXiv:2408.07818v3.

The source summand's literal finite forest has no isolated H0 vertex.
Its complete unordered endpoint-pair identification with the actual first
piece derives BOTH the first initial-link forest and its exact H0 support.
The existing actual exceptional splice consequently belongs to the complete
exact error family and its bounded subcarrier. No first-piece forest or
support conclusion is supplied independently; no target clause, cut iso,
inherited-label kernel or terminal root descent is assumed.

The original lower source qualifications, adjacent label inclusion and
displayed root cardinality bounds remain explicit. This is a concrete
source-summand qualification, not an assertion of prescribed-flow
composition, weight equality, summation multiplicities, (3.18), or equality
between the bounded and full error families.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
noncomputable section

/-- A genuine literal-forest error source summand produces a representative
in the existing complete error predicate, with all retained caps derived. -/
theorem actualErrorTerminalSplice_exactError_of_literalInitialForest
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (roots : CumulantLayerIndex ell.1 → Finset ℕ)
    (terminalRoot : roots (section15StructuralTerminalIndex ell.1) = H)
    (lower : ∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
      Definition57ExactFAtRoot
        (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
        k.1 (roots (equation587CurrentRootIndex k)))
    (lowerDescends : ∀ (k : PositiveCumulantLayerIndex ell.1) (before : k.1 < ell.1),
      Definition514RootDescendsIntoLabels (lower k before).1
        (roots (equation587PreviousRootIndex k)))
    (terminal : LabeledMolecule)
    (member : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H terminal)
    (terminalPrevious : roots (equation587PreviousRootIndex
      (equation587TerminalPositiveLayer ell)) ⊆ terminal.labels.labelSet)
    (rootBound : H.card ≤ parameters.A ell.1)
    (forest : Equation571InitialForestSummand (roots (equation588ZeroRootIndex ell))) :
    let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
      terminal member.1.2.1 member.1.2.2.1 terminalPrevious
    (∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
      (roots (equation587CurrentRootIndex k)).card ≤ parameters.A k.1) →
    forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1 →
    MoleculeData.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)
      sequence.terminalAnchoredCandidate := by
  dsimp only
  let sequence := section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
    terminal member.1.2.1 member.1.2.2.1 terminalPrevious
  intro lowerCaps realizes
  apply Section15StructuralEngine.Section5ErrorSplice.actualErrorTerminalSplice_exactErrorRepresentativeBounded
    roots terminalRoot lower lowerDescends terminal member terminalPrevious rootBound lowerCaps
  · exact forest.bottomInitialLinkGraphIsForest_of_realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1 realizes
      (sequence.piece_singleLayer (equation588FirstPositiveLayer ell)).1
  · exact forest.initialLinkLabelSet_eq_of_realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1 realizes

end
end Boltzmann.HardSphere
