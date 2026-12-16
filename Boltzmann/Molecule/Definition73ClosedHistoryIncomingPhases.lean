module

public import Boltzmann.Molecule.Definition73ClosedHistoryAtomClocks
public import Boltzmann.Molecule.Definition73AssembledTrajectoryEventReaders

/-!
# Exact incoming virtual phases at every strict retained original atom

Equal closed incoming histories first determine the SAME original retained
atom and its literal real clock by the eventwise decoder. At that time the
actual particle values are equal. The genuine event reader, applied with
the SAME supplied original branch presentation on both states, then
identifies both incoming virtual phases by invertibility of free transport.

The common presentation is only an orientation of the original incidence:
the two states may have independent regularity presentations. No physical
phase alignment is assumed. Only atoms strictly before the query are
covered; no future edge phase, outgoing endpoint germ, whole-state equality,
oracle, prescribed reduction, fullness or dimension hypothesis is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (firstPresentations secondPresentations :
      target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (firstState secondState : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (firstRegular : ∀ atom,
      firstState ∈ (firstPresentations atom).definition73RegularContactStateSet epsilon)
    (secondRegular : ∀ atom,
      secondState ∈ (secondPresentations atom).definition73RegularContactStateSet epsilon)
    (firstD : firstState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (secondD : secondState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (firstInjective : Function.Injective firstState.2)
    (secondInjective : Function.Injective secondState.2) (query : ℝ≥0)
    (history : TrajectoryPrefixEquivalent query
      (hWF.linePathWellFormed.definition73AssembledTrajectory labels firstState.1 firstState.2)
      (hWF.linePathWellFormed.definition73AssembledTrajectory labels secondState.1 secondState.2))


include hC firstLayer hepsilon firstRegular secondRegular firstD secondD
  firstInjective secondInjective history

/-- The SAME original presentation reads equal ordered incoming virtual
phase pairs at every original atom strictly before the observation time.
The presentation is arbitrary; no cross-state orientation choice is assumed. -/
theorem definition73RetainedIncomingPhasePair_eq_of_closedHistory
    (atom : target.incidence.Atom)
    (presentation : target.incidence.Definition73AtomBranchPresentation atom)
    (before : firstState.2 atom < (query : ℝ)) :
    presentation.incomingPhasePair firstState.1 =
      presentation.incomingPhasePair secondState.1 := by
  have sameClock := definition73RetainedAtomTime_eq_of_closedHistory hWF hC firstLayer
    labels firstPresentations secondPresentations tau hepsilon firstState secondState
    firstRegular secondRegular firstD secondD firstInjective secondInjective query history atom before
  have firstNonnegative : 0 ≤ firstState.2 atom :=
    (mem_definition73NonnegativeTimeOrthant_iff.mp
      (definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant target.layers tau
        (by simpa only [firstLayer] using (le_refl 1)) firstD)) atom
  have secondNonnegative : 0 ≤ secondState.2 atom := sameClock ▸ firstNonnegative
  have sameTime : (⟨firstState.2 atom, firstNonnegative⟩ : ℝ≥0) =
      ⟨secondState.2 atom, secondNonnegative⟩ := Subtype.ext sameClock
  have sameConfiguration := (trajectoryPrefixEquivalent_iff.mp history)
    ⟨firstState.2 atom, firstNonnegative⟩ (by exact_mod_cast before.le)
  have samePair := congrArg (fun configuration : Boltzmann.Configuration d target.incidence.lineCount =>
    (configuration (labels (target.incidence.lineOfEdge
        (target.incidence.portEdge presentation.bottomFirst))),
      configuration (labels (target.incidence.lineOfEdge
        (target.incidence.portEdge presentation.bottomSecond))))) sameConfiguration
  have firstReader :=
    (hWF.linePathWellFormed.definition73AssembledTrajectory_presentation_event labels
      firstState.1 firstState.2 firstD.2 presentation firstNonnegative).1
  have secondReader :=
    (hWF.linePathWellFormed.definition73AssembledTrajectory_presentation_event labels
      secondState.1 secondState.2 secondD.2 presentation secondNonnegative).1
  rw [← sameTime, ← sameClock] at secondReader
  have transported := firstReader.symm.trans (samePair.trans secondReader)
  apply Prod.ext
  · apply (Kinetic.freeTransportEquiv (firstState.2 atom)).injective
    exact congrArg Prod.fst transported
  · apply (Kinetic.freeTransportEquiv (firstState.2 atom)).injective
    exact congrArg Prod.snd transported

end

end Boltzmann.Molecule.MoleculeData.WellFormed
