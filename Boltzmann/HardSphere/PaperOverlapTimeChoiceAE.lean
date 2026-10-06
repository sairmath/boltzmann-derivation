module

public import Boltzmann.HardSphere.Definition53FixedInteractionContactTimeAE
public import Boltzmann.HardSphere.PaperOverlapTimeChoiceNonzeroRelativeVelocity

/-!
# Almost-everywhere independence of the actual paper overlap-time choices

Fix the ORIGINAL one-layer molecule, exact reconstruction boundary and
paper O-atom indexing before taking ordinary full physical initial volume.
Each original O-atom determines a fixed pair of reconstructed C-molecules.
The actual fixed-context edge-velocity theorem supplies one AE statement
for that pair, including the vacuous non-disjoint case. A finite intersection
over ORIGINAL O-atoms precedes all paper-time realization choices.

Consequently every genuine reference realization has nonzero relative
velocity on its own displayed original edge pieces at almost every initial
configuration. The already proved conditional time-choice theorem then
gives equality of all actual time functions, the EXISTING paper order
choice-independence predicate, and equality of the EXISTING total PAPER
product with its value at every supplied realization.

No measurable realization selector, assumed velocity inequality, new
particle-label coherence, or intersection over all molecules/boundaries is
introduced. Reference existence is not assumed before AE. Off realization
support the universal realization statements are vacuous, consistently
with the existing total product. Empty O carriers remain included.
These conclusions do not identify certified full-trajectory order with
paper pair-composed order, or prove the physical operator formula (5.59).

Source: Definition 5.3, Remark 5.4 and the literal paper-time order factor
of Definition 5.7/equation (5.10), locked arXiv:2408.07818v3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (indexing : Definition57ExactPaperOAtomIndexing M)

/-- One ORIGINAL physical-initial exceptional set works for EVERY actual
paper-time realization and every original O-atom's displayed edge pair. -/
theorem ae_definition57ExactPaperOverlapTimeRealization_virtualVelocities_ne
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ reference : Definition57ExactPaperOverlapTimeRealization
        truncated M boundary z0 indexing,
        ∀ atom : Definition57LayerOAtom M,
          Boltzmann.velocity
            ((reference.interaction atom).context.toDefinition53InteractionContext.firstEdgePiece
              (boundary.joinedPair (indexing.joinedPair atom)).firstEdge).virtualPhase ≠
          Boltzmann.velocity
            ((reference.interaction atom).context.toDefinition53InteractionContext.secondEdgePiece
              (boundary.joinedPair (indexing.joinedPair atom)).secondEdge).virtualPhase := by
  have each (atom : Definition57LayerOAtom M) :
      ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
        ∀ reference : Definition57ExactPaperOverlapTimeRealization
          truncated M boundary z0 indexing,
          Boltzmann.velocity
            ((reference.interaction atom).context.toDefinition53InteractionContext.firstEdgePiece
              (boundary.joinedPair (indexing.joinedPair atom)).firstEdge).virtualPhase ≠
          Boltzmann.velocity
            ((reference.interaction atom).context.toDefinition53InteractionContext.secondEdgePiece
              (boundary.joinedPair (indexing.joinedPair atom)).secondEdge).virtualPhase := by
    have good := ae_definition57FixedInteractionContexts_all_edge_virtualVelocities_ne
      truncated
      (boundary.clusters.molecule (boundary.joinedPair (indexing.joinedPair atom)).first.1)
      (boundary.clusters.molecule (boundary.joinedPair (indexing.joinedPair atom)).second.1)
      hd hepsilon
    filter_upwards [good] with z0 allContexts
    intro reference
    exact allContexts (reference.interaction atom).context
      (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
      (boundary.joinedPair (indexing.joinedPair atom)).secondEdge
  have simultaneous := ae_all_iff.mpr each
  filter_upwards [simultaneous] with z0 allAtoms
  intro reference atom
  exact allAtoms atom reference

/-- At almost every original initial configuration, ANY two actual paper
realizations choose the same complete original O-atom time function. -/
theorem ae_definition57ExactPaperOverlapTime_function_eq
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ first second : Definition57ExactPaperOverlapTimeRealization
        truncated M boundary z0 indexing,
        first.overlapTime = second.overlapTime := by
  have good := ae_definition57ExactPaperOverlapTimeRealization_virtualVelocities_ne
    truncated M boundary indexing (by omega) hepsilon
  filter_upwards [good] with z0 allReferences
  intro first second
  exact definition57ExactPaperOverlapTime_function_eq_of_nonzeroRelativeVelocity
    hdimension hepsilon second (allReferences second) first

/-- The EXISTING literal paper order choice-independence predicate holds
almost everywhere, without an assumed reference or velocity condition. -/
theorem ae_definition57ExactPaperOverlapOrderChoiceIndependence
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      Definition57ExactPaperOverlapOrderChoiceIndependence
        (truncated := truncated) (boundary := boundary) (z0 := z0) (indexing := indexing) := by
  have good := ae_definition57ExactPaperOverlapTimeRealization_virtualVelocities_ne
    truncated M boundary indexing (by omega) hepsilon
  filter_upwards [good] with z0 allReferences
  intro first second
  exact (definition57ExactPaperOverlapOrderChoiceIndependence_of_nonzeroRelativeVelocity
    hdimension hepsilon first (allReferences first)) first second

/-- The EXISTING total PAPER product agrees almost everywhere with its
value at EVERY genuine realization introduced after the AE quantifier.
No claim about the separate certified-order multiplier is made. -/
theorem ae_definition57ExactTotalPaperIndicatorProduct_eq_atRealization
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ reference : Definition57ExactPaperOverlapTimeRealization
        truncated M boundary z0 indexing,
        definition57ExactTotalPaperIndicatorProduct truncated M boundary z0 indexing =
          definition57ExactPaperIndicatorProductAtRealization truncated M boundary reference := by
  have good := ae_definition57ExactPaperOverlapOrderChoiceIndependence
    truncated M boundary indexing hdimension hepsilon
  filter_upwards [good] with z0 independent
  intro reference
  exact definition57ExactTotalPaperIndicatorProduct_eq_atRealization_of_choiceIndependence
    independent reference

end

end Boltzmann.HardSphere
