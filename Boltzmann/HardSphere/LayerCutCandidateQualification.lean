module

public import Boltzmann.HardSphere.LayerCutPregluingData
public import Boltzmann.HardSphere.LayerCutPushoutRecovery
public import Boltzmann.HardSphere.Equation588CandidateTerminalRootCap
public import Boltzmann.Molecule.LayerCutInitialLinkGraph

/-!
# The candidate reassembled from actual cuts is source-exact qualifying

The supplied original representative gives its terminal root cap through
its actual top crossing set and gives its bottom initial-link forest by
the complete original Clause (1c). The actual first cut preserves that
forest through the proved full graph isomorphism. Together with the actual
pregluing data and the already DERIVED full inherited-label kernel, these
facts discharge every condition required for candidate qualification and
construct a member of the exact original root fiber.

Source: Definition 3.20, printed pages 31--32; the root fiber in (3.17),
page 34; and (5.87)--(5.88), pages 57--58, of the locked paper. No kernel,
cap, forest or qualifying candidate is an additional hypothesis. This
does NOT identify the candidate's class with the original molecule's class,
prove a gluing inverse, or descend a construction to arbitrary source classes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

include representative

/-- The original representative's own top crossing cap bounds its complete
literal terminal root-label set, using actual label injection. -/
theorem layerCutSource_terminalRootCap :
    (M.labels.rootLabelSet M.data.layers).card ≤ parameters.A ell.1 := by
  have cap := (representative.2.2.2.1 M.data.layers.bounds.top).1
  have top : M.data.layers.bounds.top.1 = ell.1 := representative.2.1
  change (M.data.layers.linesCrossingAt M.data.layers.bounds.top).card ≤
    parameters.A M.data.layers.bounds.top.1 at cap
  rw [M.data.layers.linesCrossingAt_top_eq_rootLines, top] at cap
  simpa only [LineLabeling.card_rootLabelSet, LayerData.rootLineNumber] using cap

/-- The first actual piece inherits the original bottom forest through
the full original-link and bottom-line carrier isomorphism. -/
theorem layerCutFirstPiece_bottomInitialLinkForest :
    ((layerCutExactRegularPregluingData parameters ell M representative).pieces
        (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
      ((layerCutExactRegularPregluingData parameters ell M representative).pieces
        (equation588FirstPositiveLayer ell)).1.wellFormed := by
  change (layerCutExactRegularPregluingData parameters ell M representative).firstPiece.data.BottomInitialLinkGraphIsForest
    (layerCutExactRegularPregluingData parameters ell M representative).firstPiece.wellFormed
  rw [layerCutExactRegularPregluingData_firstPiece]
  exact (M.data.layerCutBottomInitialLinkGraphIsForest_iff M.wellFormed).mp
    representative.2.2.2.2.2.1.2

/-- The candidate built from the original representative's actual cuts
satisfies the COMPLETE source-exact F predicate. Every formerly conditional
kernel, terminal cap and first-forest premise is derived from that source. -/
theorem layerCutCandidate_exactIsFRepresentative :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (equation588CandidateLabeledMolecule
        (layerCutExactRegularSequence parameters ell M representative)
        (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)) := by
  exact (equation588Candidate_exactIsFRepresentative_iff_terminalCap_and_firstForest
    (layerCutExactRegularPregluingData parameters ell M representative)
    (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)).mpr
      ⟨layerCutSource_terminalRootCap parameters ell M representative,
        layerCutFirstPiece_bottomInitialLinkForest parameters ell M representative⟩

/-- A supplied original source-exact representative constructs an actual
qualified candidate in its literal root fiber. No equality to the original
quotient class, and no existence of an original representative, is asserted. -/
def layerCutCandidateSourceExactFRootFiber :
    Proposition325SourceExactFRootFiber parameters ell
      (M.labels.rootLabelSet M.data.layers) :=
  equation588CandidateSourceExactFRootFiberOfTerminalCap
    (layerCutExactRegularPregluingData parameters ell M representative)
    (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)
    (layerCutSource_terminalRootCap parameters ell M representative)
    (layerCutFirstPiece_bottomInitialLinkForest parameters ell M representative)

end

end Boltzmann.HardSphere
