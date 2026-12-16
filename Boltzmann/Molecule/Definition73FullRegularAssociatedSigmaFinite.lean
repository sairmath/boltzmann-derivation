module

public import Boltzmann.Molecule.Definition73RegularJointSigmaFinite
public import Boltzmann.Molecule.Definition73FullRegularAssociatedMeasure

/-!
# Sigma-finiteness on the original full real associated-variable carrier

Locked source: arXiv:2408.07818v3, Definition 7.3 and the explicitly full
molecule hypothesis of Proposition 7.5, printed pages 64--67.

The existing exact full-real star/all-edge chart sends the ACTUAL full
regular associated measure to the ACTUAL scheduled regular joint measure.
The latter's derived sigma-finiteness therefore pulls back along this
measurable chart. Fullness stays an explicit hypothesis; it is not inferred
from a general F representative or a C-only collision word.

Every original star-edge phase and real atom time remains. This changes no
normalization or singular measure and claims no general fixed-end integral,
full Delta identification, or physical-indicator equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- The original full-real-carrier regular measure is sigma-finite through
its exact measurable chart to the already constructed singular joint law. -/
theorem sigmaFinite_definition73FullRegularAssociatedMeasure
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    SigmaFinite (schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon) := by
  letI := schedule.sigmaFinite_definition73ScheduledRegularJointMeasure
    (d := d) hpath presentations epsilon
  have mapped : SigmaFinite
      ((schedule.definition73FullRegularAssociatedMeasure
        (d := d) hfull hpath presentations epsilon).map
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull)) := by
    rw [schedule.definition73FullRegularAssociatedMeasure_map_allEdge]
    infer_instance
  exact SigmaFinite.of_map _
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull
      ).measurable.aemeasurable mapped

end RawIncidence.Definition73AtomLinearization

end Boltzmann.Molecule
