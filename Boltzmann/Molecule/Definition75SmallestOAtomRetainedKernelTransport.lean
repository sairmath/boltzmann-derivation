module

public import Boltzmann.Molecule.Definition75SmallestOAtomRetainedPhaseReaders
public import Boltzmann.Molecule.Definition75RetainedAtomPresentation
public import Boltzmann.Molecule.Definition75SmallestOAtomTimeReindex
public import Boltzmann.Molecule.Definition75WindowedAtomStateKernel

/-!
# Proposition 7.5: exact retained local kernel transport

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5
proof part 3, printed pages 64--67, especially the remaining variables
in (7.14). The target presentation is pulled back along the actual port
equivalence. For smallest-O deletion, every one of these retained ports
reads its original phase under the outgoing-representative boundary map.
Retained atom kinds, times and closed layer windows also agree exactly.

Consequently each target regular-contact fiber equals its pulled-back
source fiber, including the same closed output-time restriction. The raw
atom kernels commute with the explicit measurable phase/time projection.
This does not identify independently chosen presentations, claim measure
preservation for that projection, transport a complete state-update kernel,
factor a product of singular distributions, or prove the physical indicator
recursion, equations (7.13)--(7.16), or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

namespace Definition75SmallestOAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestOAtomRemovalInput source)

local notation "target" => input.deletionResult.target
local notation "deletion" => input.deletionResult.deletion

/-- The incoming pair agrees with the exact pulled-back source presentation,
not with an independently chosen source ordering. -/
theorem incomingPhasePair_eq_pullback {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    presentation.incomingPhasePair
        ((deletion).upperRepresentativePhaseTransport phases) =
      ((deletion).pullbackDefinition73AtomBranchPresentation presentation).incomingPhasePair
        phases :=
  input.upperRepresentativePhaseTransport_incomingPhasePair phases presentation

/-- The outgoing pair preserves the same literal serial-branch order. -/
theorem outgoingPhasePair_eq_pullback {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    presentation.outgoingPhasePair
        ((deletion).upperRepresentativePhaseTransport phases) =
      ((deletion).pullbackDefinition73AtomBranchPresentation presentation).outgoingPhasePair
        phases :=
  input.upperRepresentativePhaseTransport_outgoingPhasePair phases presentation

/-- Preserve the external diameter and the two exact incoming readers. -/
theorem kernelInputCoordinates_eq_pullback {d : ℕ}
    (epsilon : ℝ)
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    presentation.kernelInputCoordinates
        (epsilon, (deletion).upperRepresentativePhaseTransport phases) =
      ((deletion).pullbackDefinition73AtomBranchPresentation presentation).kernelInputCoordinates
        (epsilon, phases) :=
  Prod.ext rfl (input.incomingPhasePair_eq_pullback phases presentation)

/-- Project the full source state to outgoing target phases and the literal
retained time tuple. This projection forgets two phases and one time. -/
def retainedAssociatedVariablesTransport {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (target).incidence :=
  ((deletion).upperRepresentativePhaseTransport state.1,
    (input.realAtomTimesHeadTailMeasurableEquiv state.2).2)

/-- The exact state projection is measurable; no volume claim is made. -/
theorem measurable_retainedAssociatedVariablesTransport {d : ℕ} :
    Measurable (input.retainedAssociatedVariablesTransport (d := d)) :=
  (((deletion).measurable_upperRepresentativePhaseTransport d).comp measurable_fst).prodMk
    (measurable_snd.comp
      (input.realAtomTimesHeadTailMeasurableEquiv.measurable.comp measurable_snd))

@[simp] theorem retainedAssociatedVariablesTransport_time {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (atom : (target).incidence.Atom) :
    (input.retainedAssociatedVariablesTransport state).2 atom =
      state.2 ((deletion).atomEquiv.symm atom).1 :=
  input.realAtomTimesHeadTailMeasurableEquiv_snd state.2 atom

/-- The outgoing pair and the atom's stored time are transported together. -/
theorem kernelOutputCoordinates_eq_pullback {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    presentation.kernelOutputCoordinates
        (input.retainedAssociatedVariablesTransport state) =
      ((deletion).pullbackDefinition73AtomBranchPresentation presentation).kernelOutputCoordinates
        state :=
  Prod.ext (input.outgoingPhasePair_eq_pullback state.1 presentation)
    (input.retainedAssociatedVariablesTransport_time state atom)

/-- A retained target atom keeps the original C/O tag. -/
theorem retainedTarget_atomKind (atom : (target).incidence.Atom) :
    (target).incidence.atomKind atom =
      source.incidence.atomKind ((deletion).atomEquiv.symm atom).1 := by
  simpa only [Equiv.apply_symm_apply] using
    (deletion).atomKind_map ((deletion).atomEquiv.symm atom)

/-- Equality of the actual regular-contact measures at a retained atom.
The removed atom is not part of this assertion. -/
theorem phaseTimeRegularContactFiber_eq_pullback {d : ℕ}
    (epsilon : ℝ)
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    presentation.phaseTimeRegularContactFiber
        (epsilon, (deletion).upperRepresentativePhaseTransport phases) =
      ((deletion).pullbackDefinition73AtomBranchPresentation presentation).phaseTimeRegularContactFiber
        (epsilon, phases) := by
  unfold RawIncidence.Definition73AtomBranchPresentation.phaseTimeRegularContactFiber
  rw [input.retainedTarget_atomKind,
    input.kernelInputCoordinates_eq_pullback epsilon phases presentation]

/-- Kernel-level equality after pulling back along the explicit retained
state projection. The local output carrier is identical on both sides. -/
theorem rawAtomPhaseTimeKernel_comap_retainedAssociatedVariablesTransport
    {d : ℕ} (epsilon : ℝ) {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    (presentation.definition73RawAtomPhaseTimeKernel (d := d) epsilon).comap
        input.retainedAssociatedVariablesTransport
        input.measurable_retainedAssociatedVariablesTransport =
      ((deletion).pullbackDefinition73AtomBranchPresentation presentation).definition73RawAtomPhaseTimeKernel
        epsilon := by
  apply Kernel.ext
  intro state
  rw [Kernel.comap_apply,
    RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomPhaseTimeKernel_apply,
    RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomPhaseTimeKernel_apply]
  exact input.phaseTimeRegularContactFiber_eq_pullback epsilon state.1 presentation

/-- Retained closed windows have the same endpoints and the same supplied
lower bound. In induction that lower bound can be the removed head time. -/
theorem closedInductionTimeWindow_retainedTarget
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (atom : (target).incidence.Atom) :
    definition75ClosedInductionTimeWindow (target).layers tau atom tMin =
      definition75ClosedInductionTimeWindow source.layers tau
        ((deletion).atomEquiv.symm atom).1 tMin := by
  have hlayer := congrArg Subtype.val
    ((deletion).atomLayer_map ((deletion).atomEquiv.symm atom))
  simp only [Equiv.apply_symm_apply, AtomLayer.val_cast] at hlayer
  unfold definition75ClosedInductionTimeWindow definition75AtomLayerLowerTime
    definition75AtomLayerUpperTime
  rw [hlayer]

/-- Exact transport of the local singular fiber with its closed time
restriction. It does not replace the closed window by an open one. -/
theorem phaseTimeRegularContactFiber_restrict_closedWindow_eq_pullback
    {d : ℕ} (epsilon : ℝ)
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (tau : PositiveLayerWidth) (tMin : ℝ)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    (presentation.phaseTimeRegularContactFiber
        (epsilon, (deletion).upperRepresentativePhaseTransport phases)).restrict
        (Prod.snd ⁻¹' definition75ClosedInductionTimeWindow
          (target).layers tau atom tMin) =
      (((deletion).pullbackDefinition73AtomBranchPresentation presentation).phaseTimeRegularContactFiber
        (epsilon, phases)).restrict
        (Prod.snd ⁻¹' definition75ClosedInductionTimeWindow source.layers tau
          ((deletion).atomEquiv.symm atom).1 tMin) := by
  rw [input.phaseTimeRegularContactFiber_eq_pullback epsilon phases presentation,
    input.closedInductionTimeWindow_retainedTarget tau tMin atom]

end Definition75SmallestOAtomRemovalInput

end

end Boltzmann.Molecule
