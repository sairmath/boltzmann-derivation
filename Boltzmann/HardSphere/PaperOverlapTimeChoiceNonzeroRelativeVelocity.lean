module

public import Boltzmann.HardSphere.EdgePrecollisionWitnessIndependence
public import Boltzmann.HardSphere.Definition53EdgeContactTimeRigidity
public import Boltzmann.HardSphere.ExactPenroseEquation510TotalPaperIndicator

/-!
# Conditional uniqueness of the actual paper overlap-time selection

A supplied reference paper realization fixes the genuine pair-composed edge
pieces for each original O-atom. Under the EXPLICIT condition that their
virtual velocities differ at every such atom, every other genuine paper
realization selects exactly the same times. The other realization may choose
different reduction witnesses: same-time witness independence transfers its
contact into the reference context before applying the affine-contact result.

All conclusions here remain conditional on `2 <= d`, positive diameter and
the displayed reference-piece velocity inequalities. No blanket choice
independence, almost-everywhere regularity, or identification with the
certified full-trajectory order event is proved. The total-product conclusion
only removes the opaque choice within the existing PAPER-side product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon)
    (reference : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)
    (hvelocity : ∀ atom : Definition57LayerOAtom M,
      Boltzmann.velocity
        ((reference.interaction atom).context.toDefinition53InteractionContext.firstEdgePiece
          (boundary.joinedPair (indexing.joinedPair atom)).firstEdge).virtualPhase ≠
      Boltzmann.velocity
        ((reference.interaction atom).context.toDefinition53InteractionContext.secondEdgePiece
          (boundary.joinedPair (indexing.joinedPair atom)).secondEdge).virtualPhase)

include hdimension hepsilon hvelocity

/-- Under the explicit nonzero relative velocity in the reference's actual
edge pieces, every other genuine selector has the same time at each atom. -/
theorem definition57ExactPaperOverlapTime_eq_of_nonzeroRelativeVelocity
    (requested : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)
    (atom : Definition57LayerOAtom M) :
    requested.overlapTime atom = reference.overlapTime atom := by
  have hrequested : Definition53EdgePrecollisionAt
      (reference.interaction atom).context.toDefinition53InteractionContext
      (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
      (boundary.joinedPair (indexing.joinedPair atom)).secondEdge
      (requested.overlapTime atom) :=
    (definition57FixedInteractionContext_edgePrecollisionAt_iff
      (requested.interaction atom).context (reference.interaction atom).context
      (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
      (boundary.joinedPair (indexing.joinedPair atom)).secondEdge
      (requested.overlapTime atom)).mp (requested.actualPrecollision atom)
  exact definition53EdgePrecollisionAt_time_unique_of_virtualVelocities_ne
    hdimension hepsilon
    (reference.interaction atom).context.toDefinition53InteractionContext
    (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
    (boundary.joinedPair (indexing.joinedPair atom)).secondEdge
    hrequested (reference.actualPrecollision atom) (hvelocity atom)

/-- The complete original O-atom time functions agree, under the same
explicit reference-piece nonzero relative velocity condition. -/
theorem definition57ExactPaperOverlapTime_function_eq_of_nonzeroRelativeVelocity
    (requested : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) :
    requested.overlapTime = reference.overlapTime := by
  funext atom
  exact definition57ExactPaperOverlapTime_eq_of_nonzeroRelativeVelocity
    hdimension hepsilon reference hvelocity requested atom

/-- The EXISTING paper order choice-independence predicate follows on this
explicit nonzero-relative-velocity locus, not on every configuration. -/
theorem definition57ExactPaperOverlapOrderChoiceIndependence_of_nonzeroRelativeVelocity :
    Definition57ExactPaperOverlapOrderChoiceIndependence
      (truncated := truncated) (boundary := boundary) (z0 := z0)
      (indexing := indexing) := by
  intro first second
  change Definition57OverlapOrderEvent M first.overlapTime ↔
    Definition57OverlapOrderEvent M second.overlapTime
  rw [definition57ExactPaperOverlapTime_function_eq_of_nonzeroRelativeVelocity
    hdimension hepsilon reference hvelocity first,
    definition57ExactPaperOverlapTime_function_eq_of_nonzeroRelativeVelocity
    hdimension hepsilon reference hvelocity second]

/-- Any two realization-relative PAPER products agree under the reference
nonzero-relative-velocity condition. No certified-order bridge is used. -/
theorem definition57ExactPaperIndicatorProductAtRealization_eq_of_nonzeroRelativeVelocity
    (first second : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) :
    definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary first =
      definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary second :=
  definition57ExactPaperIndicatorProductAtRealization_eq_of_choiceIndependence
    (definition57ExactPaperOverlapOrderChoiceIndependence_of_nonzeroRelativeVelocity
      hdimension hepsilon reference hvelocity) first second

/-- On this explicit reference regular locus, the existing total PAPER
product equals its value at any genuine requested realization. This does
not identify that product with the certified full-reduction multiplier. -/
theorem definition57ExactTotalPaperIndicatorProduct_eq_atRealization_of_nonzeroRelativeVelocity
    (requested : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) :
    definition57ExactTotalPaperIndicatorProduct
        truncated M boundary z0 indexing =
      definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary requested :=
  definition57ExactTotalPaperIndicatorProduct_eq_atRealization_of_choiceIndependence
    (definition57ExactPaperOverlapOrderChoiceIndependence_of_nonzeroRelativeVelocity
      hdimension hepsilon reference hvelocity) requested

end

end Boltzmann.HardSphere
