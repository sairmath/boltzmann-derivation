module

public import Boltzmann.Molecule.MaskedOverlapResidualEvents
public import Boltzmann.Molecule.EmptyMaskLocalResidualTransport
public import Boltzmann.Molecule.Definition814ConsumedMaskScheduleGrouping

/-!
# Actual scheduled complementary local residual transport

Locked source: Definition 7.3 and Proposition 8.14 / Remark 8.15,
printed pp.64--67 and 72--74. The actual consumed mask is made from original
affected-chain neighbors. Its proved kind provenance forces a C atom's mask
to be empty; an O atom may consume neither, either, or both ordered branches.


The local map is the actual decoder followed by the printed vector/scalar
residuals and the actual complementary reader. The C empty-mask volume law
and the O arbitrary-mask volume law therefore give one exact event theorem
at every original schedule index. Events may couple every remaining phase
with the signed clock. All dimensions, real epsilon and empty strata remain.
There is one radial flux, not a substituted printed off-contact flux. No
global causal induction, source disintegration or residual limit is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskedLocalResidualTransport

open Classical MeasureTheory Set
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open ConsumedMaskScheduleGrouping
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The literal complementary local map. Its measure law below uses the
actual selection mask, not an arbitrary nonempty C mask. -/
def localResidualCoordinates (mask : Finset Bool) (kind : AtomKind) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) (output : CompressedOutput d mask) :
    CompressedOutput d mask :=
  compressOutput mask
    (definition73PrintedRadiusResidualMeasurableEquiv epsilon
      (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming
        (decodeOutput mask incoming output)))

/-- Joint measurability includes the genuinely varying causal incoming pair;
it does not regard that pair as independent of earlier schedule coordinates. -/
theorem measurable_localResidualCoordinates (mask : Finset Bool) (kind : AtomKind)
    (epsilon : ℝ) :
    Measurable (fun input : (PhasePoint d × PhasePoint d) × CompressedOutput d mask =>
      localResidualCoordinates mask kind epsilon input.1 input.2) := by
  have printed : Measurable (fun input :
      (PhasePoint d × PhasePoint d) × CompressedOutput d mask =>
      definition73PrintedPhaseRadiusCoordinates kind epsilon input.1
        (decodeOutput mask input.1 input.2)) :=
    Measurable.comp
      (g := fun input : (PhasePoint d × PhasePoint d) × Definition73LocalPhaseTimeOutput d =>
        definition73PrintedPhaseRadiusCoordinates kind epsilon input.1 input.2)
      (f := fun input : (PhasePoint d × PhasePoint d) × CompressedOutput d mask =>
        (input.1, decodeOutput mask input.1 input.2))
      (measurable_definition73PrintedPhaseRadiusCoordinates kind epsilon)
      (measurable_fst.prodMk (measurable_decodeOutput mask))
  have shifted : Measurable (fun input :
      (PhasePoint d × PhasePoint d) × CompressedOutput d mask =>
      definition73PrintedRadiusResidualMeasurableEquiv epsilon
        (definition73PrintedPhaseRadiusCoordinates kind epsilon input.1
          (decodeOutput mask input.1 input.2))) :=
    Measurable.comp
      (g := definition73PrintedRadiusResidualMeasurableEquiv (d := d) epsilon)
      (f := fun input : (PhasePoint d × PhasePoint d) × CompressedOutput d mask =>
        definition73PrintedPhaseRadiusCoordinates kind epsilon input.1
          (decodeOutput mask input.1 input.2))
      (definition73PrintedRadiusResidualMeasurableEquiv epsilon).measurable printed
  exact Measurable.comp (g := compressOutput (d := d) mask)
    (f := fun input : (PhasePoint d × PhasePoint d) × CompressedOutput d mask =>
      definition73PrintedRadiusResidualMeasurableEquiv epsilon
        (definition73PrintedPhaseRadiusCoordinates kind epsilon input.1
          (decodeOutput mask input.1 input.2)))
    (measurable_compressOutput mask) shifted

/-- Actual O residual readers are precisely the proved translated
complementary phases and the single radius-minus-epsilon coordinate. -/
theorem localResidualCoordinates_overlap (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    localResidualCoordinates mask .O epsilon incoming =
      MaskedOverlapResidualTransport.residualCoordinates mask epsilon incoming := by
  funext output
  exact MaskedOverlapResidualTransport.compress_literalResidual_decode
    mask epsilon incoming output

private theorem map_localResidualCoordinates_of_collision_empty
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
      (volume : Measure (CompressedOutput d mask)).restrict
        (localResidualCoordinates mask kind epsilon incoming '' event) := by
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

/-- ONE native radial-flux event law for the actual original atom and its
derived consumed mask. Collision-mask emptiness is proved by the existing
original-neighbor provenance theorem, never supplied by the caller. -/
theorem map_localResidualCoordinates_radialFlux_event
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (index : Fin M.atomCount) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    {event : Set (CompressedOutput d (branchesAtIndex schedule hpath presentations selection index))}
    (measurable : MeasurableSet event)
    (strict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    Measure.map
      (localResidualCoordinates (branchesAtIndex schedule hpath presentations selection index)
        (M.atomKind (schedule.atomAt index)) epsilon incoming)
      (((volume : Measure (CompressedOutput d
        (branchesAtIndex schedule hpath presentations selection index))).restrict event).withDensity
          (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) output.2)) =
      (volume : Measure (CompressedOutput d
        (branchesAtIndex schedule hpath presentations selection index))).restrict
          (localResidualCoordinates (branchesAtIndex schedule hpath presentations selection index)
            (M.atomKind (schedule.atomAt index)) epsilon incoming '' event) := by
  exact map_localResidualCoordinates_of_collision_empty
    (branchesAtIndex schedule hpath presentations selection index)
    (M.atomKind (schedule.atomAt index))
    (branchesAtIndex_eq_empty_of_C schedule hpath presentations selection index)
    epsilon incoming measurable strict

/-- SAME measurable joint residual test, on the actual image of the event;
no product-test, finite-integral or source-support premise is introduced. -/
theorem lintegral_localResidualCoordinates_radialFlux_event
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (index : Fin M.atomCount) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    {event : Set (CompressedOutput d (branchesAtIndex schedule hpath presentations selection index))}
    (measurable : MeasurableSet event)
    (strict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    {Q : CompressedOutput d (branchesAtIndex schedule hpath presentations selection index) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ residual in
      localResidualCoordinates (branchesAtIndex schedule hpath presentations selection index)
        (M.atomKind (schedule.atomAt index)) epsilon incoming '' event, Q residual) =
      ∫⁻ output, Q
        (localResidualCoordinates (branchesAtIndex schedule hpath presentations selection index)
          (M.atomKind (schedule.atomAt index)) epsilon incoming output)
        ∂(((volume : Measure (CompressedOutput d
          (branchesAtIndex schedule hpath presentations selection index))).restrict event).withDensity
            (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
              (incoming.1.2 - incoming.2.2) output.2)) := by
  rw [← map_localResidualCoordinates_radialFlux_event
    schedule hpath presentations selection index epsilon incoming measurable strict]
  exact lintegral_map hQ
    (Measurable.comp
      (g := fun input : (PhasePoint d × PhasePoint d) × CompressedOutput d
          (branchesAtIndex schedule hpath presentations selection index) =>
        localResidualCoordinates (branchesAtIndex schedule hpath presentations selection index)
          (M.atomKind (schedule.atomAt index)) epsilon input.1 input.2)
      (f := fun output : CompressedOutput d
          (branchesAtIndex schedule hpath presentations selection index) => (incoming, output))
      (measurable_localResidualCoordinates
        (branchesAtIndex schedule hpath presentations selection index)
        (M.atomKind (schedule.atomAt index)) epsilon)
      (measurable_const.prodMk measurable_id))

end

end Boltzmann.Molecule.ActualMaskedLocalResidualTransport
