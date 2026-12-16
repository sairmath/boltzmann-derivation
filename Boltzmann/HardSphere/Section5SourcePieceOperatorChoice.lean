module

public import Boltzmann.HardSphere.Section5SourcePieceOperatorComposition

/-!
# Actual unsigned operators do not depend on the auxiliary AllO choices

The supported raw-fiber comparison compares two genuine whole deletion
choices through the SAME actual piece family. Conversely, equation (5.92)
compares two genuine piece deletion and normalized-label families through
the SAME original whole operator. Each statement concerns the operators
with their OWN original mixed indicators, on one output conull set before
all real input densities. No equality of bare raw fibers is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceOperatorChoice
open Classical Boltzmann.Molecule MeasureTheory
open Section5SourcePieceOperatorComposition Section5RawFiberTransport
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Two actual whole AllO deletion choices give the same original whole
unsigned operator AE, with each choice's OWN original mixed replay support.
One output conull set works before every real density. -/
theorem ae_wholeUnsignedOperator_independent_of_allODeletion
    (sequence : Section15StructuralSequence parameters ell H)
    (first second : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ,
        equation592WholeUnsignedOperator sequence first labels hd positive tau density output =
          equation592WholeUnsignedOperator sequence second labels hd positive tau density output := by
  filter_upwards [sourcePieceAllO_original_rawFiber_transport sequence first deleted labels originalLabels hd positive tau,
    sourcePieceAllO_original_rawFiber_transport sequence second deleted labels originalLabels hd positive tau]
    with output firstComparison secondComparison
  intro density
  exact (firstComparison.1 density).2.2.trans (secondComparison.1 density).2.2.symm

/-- The original full-coordinate ordered product is independent of its
auxiliary piece AllO deletions and normalized local label charts. Both
products keep their OWN original mixed supports at their actual prefix
inputs. One output conull set works before all real densities, with no
operator commutation or complete-raw-fiber identification. -/
theorem ae_sourcePieceOperatorProduct_independent_of_choices
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (first second : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (firstLabels secondLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ,
        equation592SourcePieceOperatorProduct sequence first labels firstLabels hd positive tau density output =
          equation592SourcePieceOperatorProduct sequence second labels secondLabels hd positive tau density output := by
  filter_upwards [ae_equation592_sourcePiece_unsigned_operators sequence globalDeleted first labels firstLabels hd positive tau,
    ae_equation592_sourcePiece_unsigned_operators sequence globalDeleted second labels secondLabels hd positive tau]
    with output firstComparison secondComparison
  intro density
  exact (firstComparison density).trans (secondComparison density).symm

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceOperatorChoice
