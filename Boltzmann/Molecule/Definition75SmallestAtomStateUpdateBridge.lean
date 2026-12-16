module

public import Boltzmann.Molecule.Definition75SmallestAtomRetainedKernelBridge
public import Boltzmann.Molecule.Definition75SmallestOAtomStateUpdateTransport

/-!
# Proposition 7.5: original-source retained state updates

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5
proof part 3, printed pages 64--67, especially the retained variables
in (7.14).

This module lifts the exact retained state-update laws to an original
smallest atom of either C/O kind. The original pulled presentation writes
the same literal upper-edge coordinates as its retagged presentation, and
the time write uses the original retained-atom equivalence. Both writes
commute with the explicit original-source phase/time projection. The raw
regular-contact state-update kernel commutes by the already proved retained
original-kind fiber identity and this pointwise update law.

The deletion certificate remains an O-deletion of the retagged source.
No statement concerns the removed atom's kernel or identifies a removed
C-kernel with an O-kernel. No fixed-state kernel, global scheduled product,
physical indicator recursion or complete identity (7.13)--(7.16) is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The original and retagged pulled presentations write the exact same
original upper-edge slots. This is an equality of writes, not of atom kinds
or local contact kernels. -/
theorem pullback_updateOutgoingAllEdgePhase_eq_retagged
    {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (outgoing : PhasePoint d × PhasePoint d)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (input.pullbackDefinition73AtomBranchPresentation presentation).updateOutgoingAllEdgePhase
        phases outgoing =
      (input.deletion.pullbackDefinition73AtomBranchPresentation presentation).updateOutgoingAllEdgePhase
        phases outgoing :=
  rfl

/-- Writing both retained outgoing phases commutes with the actual target
boundary projection, with the original source presentation and branch order. -/
theorem upperRepresentativePhaseTransport_updateOutgoingAllEdgePhase
    {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (outgoing : PhasePoint d × PhasePoint d)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    input.deletion.upperRepresentativePhaseTransport
        ((input.pullbackDefinition73AtomBranchPresentation presentation).updateOutgoingAllEdgePhase
          phases outgoing) =
      presentation.updateOutgoingAllEdgePhase
        (input.deletion.upperRepresentativePhaseTransport phases) outgoing := by
  rw [input.pullback_updateOutgoingAllEdgePhase_eq_retagged phases outgoing presentation]
  exact input.toRetaggedSmallestOAtomRemovalInput.upperRepresentativePhaseTransport_updateOutgoingAllEdgePhase
    phases outgoing presentation

/-- Writing a retained original atom time commutes with the actual target
time chart. The removed head coordinate is not the updated atom. -/
theorem realAtomTimesHeadTailMeasurableEquiv_snd_update
    (times : Definition73RealAtomTimes source.incidence)
    (atom : input.deletionTarget.incidence.Atom) (time : ℝ) :
    (input.realAtomTimesHeadTailMeasurableEquiv
        (Function.update times (input.retainedAtomEquiv.symm atom).1 time)).2 =
      Function.update (input.realAtomTimesHeadTailMeasurableEquiv times).2
        atom time := by
  let f : input.deletionTarget.incidence.Atom → source.incidence.Atom :=
    fun targetAtom ↦ (input.retainedAtomEquiv.symm targetAtom).1
  have hf : Function.Injective f :=
    Subtype.val_injective.comp input.retainedAtomEquiv.symm.injective
  have h := Function.update_comp_eq_of_injective times hf atom time
  have htimes : times ∘ f = (input.realAtomTimesHeadTailMeasurableEquiv times).2 := by
    funext targetAtom
    exact (input.realAtomTimesHeadTailMeasurableEquiv_snd times targetAtom).symm
  rw [htimes] at h
  funext targetAtom
  rw [input.realAtomTimesHeadTailMeasurableEquiv_snd]
  exact congrFun h targetAtom

/-- Both original-source writes commute pointwise with the reduced-state
projection, including the literal retained atom time and shared edge slots. -/
theorem retainedAssociatedVariablesTransport_updateAllEdgePhaseTimeState
    {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    input.retainedAssociatedVariablesTransport
        ((input.pullbackDefinition73AtomBranchPresentation presentation).updateAllEdgePhaseTimeState
          state localOutput) =
      presentation.updateAllEdgePhaseTimeState
        (input.retainedAssociatedVariablesTransport state) localOutput :=
  Prod.ext
    (input.upperRepresentativePhaseTransport_updateOutgoingAllEdgePhase
      state.1 localOutput.1 presentation)
    (input.realAtomTimesHeadTailMeasurableEquiv_snd_update state.2 atom localOutput.2)

/-- The original retained raw regular-contact state-update kernel commutes
with the exact measurable target projection. Retained original-kind fiber
equality is used; no removed-atom kernel identity enters this theorem. -/
theorem rawStateUpdateKernel_map_retainedAssociatedVariablesTransport
    {d : ℕ} (epsilon : ℝ) {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (definition73StateUpdateKernel
      ((input.pullbackDefinition73AtomBranchPresentation presentation).definition73RawAtomPhaseTimeKernel
        (d := d) epsilon)
      (fun pair ↦ (input.pullbackDefinition73AtomBranchPresentation presentation).updateAllEdgePhaseTimeState
        pair.1 pair.2)
      (input.pullbackDefinition73AtomBranchPresentation presentation).measurable_updateAllEdgePhaseTimeState).map
        input.retainedAssociatedVariablesTransport =
      (definition73StateUpdateKernel
        (presentation.definition73RawAtomPhaseTimeKernel epsilon)
        (fun pair ↦ presentation.updateAllEdgePhaseTimeState pair.1 pair.2)
        presentation.measurable_updateAllEdgePhaseTimeState).comap
          input.retainedAssociatedVariablesTransport
          input.measurable_retainedAssociatedVariablesTransport := by
  let pulled := input.pullbackDefinition73AtomBranchPresentation presentation
  letI := pulled.isSFiniteKernel_definition73RawAtomPhaseTimeKernel (d := d) epsilon
  letI := presentation.isSFiniteKernel_definition73RawAtomPhaseTimeKernel (d := d) epsilon
  apply Kernel.ext
  intro state
  have hupdate : Measurable
      (fun output : (PhasePoint d × PhasePoint d) × ℝ ↦
        pulled.updateAllEdgePhaseTimeState state output) :=
    pulled.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  rw [Kernel.map_apply _ input.measurable_retainedAssociatedVariablesTransport,
    Kernel.comap_apply, definition73StateUpdateKernel_apply,
    definition73StateUpdateKernel_apply,
    Measure.map_map input.measurable_retainedAssociatedVariablesTransport hupdate]
  have hfiber :
      pulled.definition73RawAtomPhaseTimeKernel epsilon state =
        presentation.definition73RawAtomPhaseTimeKernel epsilon
          (input.retainedAssociatedVariablesTransport state) := by
    rw [RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomPhaseTimeKernel_apply,
      RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomPhaseTimeKernel_apply]
    exact (input.phaseTimeRegularContactFiber_eq_pullback epsilon state.1 presentation).symm
  rw [hfiber]
  congr 1
  funext localOutput
  exact input.retainedAssociatedVariablesTransport_updateAllEdgePhaseTimeState
    state localOutput presentation

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
