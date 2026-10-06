module

public import Boltzmann.Molecule.ActualUnionSourcePrefixRecovery
public import Boltzmann.Molecule.ActualMaskedLocalResidualTransport

/-!
# Original union-mask local event substitution


Locked source: Definition 7.3 and Proposition 8.14 / Remark 8.15,
printed pp.64--67 and 72--74. Two ORIGINAL consumed masks are united;
they are not replaced by the mask of the union of the selections.
Original neighbor provenance forces a C atom's union mask to be empty.
The already proved empty C and arbitrary O local event laws therefore
apply at every actual schedule index, retaining ONE radial flux and
the signed clock. Arbitrary measurable strict events may couple all
remaining phases and the clock. No caller mask-kind, local-map, source
or diagonal premise is introduced. This is a local input to the actual
finite causal substitution, not the global source or profile limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionLocalResidualTransport

open Classical MeasureTheory Set
open ConsumedBranchLocalCompression ActualMaskedLocalResidualTransport
open ActualUnionSourcePrefixRecovery
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem local_event_of_collision_empty
    (mask : Finset Bool) (kind : AtomKind)
    (collisionEmpty : kind = .C → mask = ∅) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) {event : Set (CompressedOutput d mask)}
    (measurable : MeasurableSet event)
    (strict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    Measure.map (localResidualCoordinates mask kind epsilon incoming)
      (((volume : Measure (CompressedOutput d mask)).restrict event).withDensity
        (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) output.2)) =
      volume.restrict (localResidualCoordinates mask kind epsilon incoming '' event) := by
  cases kind with
  | C =>
      have empty := collisionEmpty rfl
      subst mask
      exact EmptyMaskLocalResidualTransport.map_literalResidualCoordinates_radialFlux_event
        .C epsilon incoming measurable strict
  | O =>
      rw [localResidualCoordinates_overlap]
      exact MaskedOverlapResidualEvents.map_residualCoordinates_radialFlux_event
        mask epsilon incoming measurable strict

/-- The actual original union-mask law; the atom-kind restriction is
derived from original bond-neighbor provenance, not supplied by the caller. -/
theorem map_localResidualCoordinates_radialFlux_event
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (index : Fin M.atomCount) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d)
    {event : Set (CompressedOutput d
      (unionBranchesAtIndex schedule hpath presentations first second index))}
    (measurable : MeasurableSet event)
    (strict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    Measure.map
      (localResidualCoordinates (unionBranchesAtIndex schedule hpath presentations first second index)
        (M.atomKind (schedule.atomAt index)) epsilon incoming)
      (((volume : Measure (CompressedOutput d
        (unionBranchesAtIndex schedule hpath presentations first second index))).restrict event).withDensity
          (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) output.2)) =
      volume.restrict
        (localResidualCoordinates (unionBranchesAtIndex schedule hpath presentations first second index)
          (M.atomKind (schedule.atomAt index)) epsilon incoming '' event) := by
  exact local_event_of_collision_empty
    (unionBranchesAtIndex schedule hpath presentations first second index)
    (M.atomKind (schedule.atomAt index))
    (unionBranchesAtIndex_eq_empty_of_collision schedule hpath presentations first second index)
    epsilon incoming measurable strict

end

end Boltzmann.Molecule.ActualUnionLocalResidualTransport
