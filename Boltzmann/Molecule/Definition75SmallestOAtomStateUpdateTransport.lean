module

public import Boltzmann.Molecule.Definition75SmallestOAtomRetainedKernelTransport

/-!
# Proposition 7.5: retained all-edge state updates commute with deletion

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5 proof
part 3, printed pages 64--67. These are exact all-edge state mutation laws:
the source presentation is the literal target-port pullback, the two outgoing
phases are written to actual corresponding edge slots, and the event time
is written to the actual corresponding atom slot. Shared bonds remain one
coordinate. The raw regular-contact state-update kernels therefore commute
with the measurable projection. No fixed-state kernel, global schedule or
physical trajectory identity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

namespace ODeletion

variable {source target : MoleculeData} (deletion : ODeletion source target)

/-- Every target phase reads the actual upper-representative source edge. -/
theorem upperRepresentativePhaseTransport_apply {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (edge : target.incidence.Edge) :
    deletion.upperRepresentativePhaseTransport phases edge =
      phases (deletion.upperRepresentativeEdgeEquiv.symm edge).1 := by
  have h := deletion.upperRepresentativePhaseTransport_apply_edgeMap phases
    (deletion.upperRepresentativeEdgeEquiv.symm edge)
  change deletion.upperRepresentativePhaseTransport phases
    (deletion.upperRepresentativeEdgeEquiv
      (deletion.upperRepresentativeEdgeEquiv.symm edge)) = _ at h
  simpa only [Equiv.apply_symm_apply] using h

/-- Updating an actual upper representative commutes with the target phase
projection. The update location belongs to the injective carrier. -/
theorem upperRepresentativePhaseTransport_update {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (edge : deletion.UpperRepresentativeEdge) (value : PhasePoint d) :
    deletion.upperRepresentativePhaseTransport
        (Function.update phases edge.1 value) =
      Function.update (deletion.upperRepresentativePhaseTransport phases)
        (deletion.edgeMap edge.1) value := by
  let f : target.incidence.Edge → source.incidence.Edge :=
    fun targetEdge ↦ (deletion.upperRepresentativeEdgeEquiv.symm targetEdge).1
  have hf : Function.Injective f :=
    Subtype.val_injective.comp deletion.upperRepresentativeEdgeEquiv.symm.injective
  have he : f (deletion.edgeMap edge.1) = edge.1 := by
    change (deletion.upperRepresentativeEdgeEquiv.symm
      (deletion.upperRepresentativeEdgeEquiv edge)).1 = edge.1
    rw [Equiv.symm_apply_apply]
  have h := Function.update_comp_eq_of_injective phases hf
    (deletion.edgeMap edge.1) value
  rw [he] at h
  have hphase : phases ∘ f = deletion.upperRepresentativePhaseTransport phases := by
    funext targetEdge
    exact (deletion.upperRepresentativePhaseTransport_apply phases targetEdge).symm
  rw [hphase] at h
  funext targetEdge
  rw [deletion.upperRepresentativePhaseTransport_apply]
  exact congrFun h targetEdge

end ODeletion

namespace Definition75SmallestOAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestOAtomRemovalInput source)

local notation "target" => input.deletionResult.target
local notation "deletion" => input.deletionResult.deletion

/-- The two retained outgoing edge writes commute with the actual boundary
projection, using the same ordered local output pair. -/
theorem upperRepresentativePhaseTransport_updateOutgoingAllEdgePhase
    {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (outgoing : PhasePoint d × PhasePoint d)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    (deletion).upperRepresentativePhaseTransport
        (((deletion).pullbackDefinition73AtomBranchPresentation presentation).updateOutgoingAllEdgePhase
          phases outgoing) =
      presentation.updateOutgoingAllEdgePhase
        ((deletion).upperRepresentativePhaseTransport phases) outgoing := by
  unfold RawIncidence.Definition73AtomBranchPresentation.updateOutgoingAllEdgePhase
  change (deletion).upperRepresentativePhaseTransport
    (Function.update (Function.update phases
      (input.retainedPortUpperRepresentativeEdge
        ((deletion).portEquiv.symm presentation.topFirst)).1 outgoing.1)
      (input.retainedPortUpperRepresentativeEdge
        ((deletion).portEquiv.symm presentation.topSecond)).1 outgoing.2) = _
  rw [(deletion).upperRepresentativePhaseTransport_update,
    (deletion).upperRepresentativePhaseTransport_update]
  simp only [retainedPortUpperRepresentativeEdge_val,
    ← (deletion).portEdge_map, Equiv.apply_symm_apply]

/-- Writing a retained source atom time commutes with the actual target
time reindexing. The removed head coordinate is not updated. -/
theorem realAtomTimesHeadTailMeasurableEquiv_snd_update
    (times : Definition73RealAtomTimes source.incidence)
    (atom : (target).incidence.Atom) (time : ℝ) :
    (input.realAtomTimesHeadTailMeasurableEquiv
        (Function.update times ((deletion).atomEquiv.symm atom).1 time)).2 =
      Function.update (input.realAtomTimesHeadTailMeasurableEquiv times).2
        atom time := by
  let f : (target).incidence.Atom → source.incidence.Atom :=
    fun targetAtom ↦ ((deletion).atomEquiv.symm targetAtom).1
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (deletion).atomEquiv.symm.injective
  have h := Function.update_comp_eq_of_injective times hf atom time
  have htimes : times ∘ f = (input.realAtomTimesHeadTailMeasurableEquiv times).2 := by
    funext targetAtom
    exact (input.realAtomTimesHeadTailMeasurableEquiv_snd times targetAtom).symm
  rw [htimes] at h
  funext targetAtom
  rw [input.realAtomTimesHeadTailMeasurableEquiv_snd]
  exact congrFun h targetAtom

/-- The complete retained all-edge phase/time update commutes exactly with
the reduced-state projection. This is a pointwise state identity. -/
theorem retainedAssociatedVariablesTransport_updateAllEdgePhaseTimeState
    {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ)
    {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    input.retainedAssociatedVariablesTransport
        (((deletion).pullbackDefinition73AtomBranchPresentation presentation).updateAllEdgePhaseTimeState
          state localOutput) =
      presentation.updateAllEdgePhaseTimeState
        (input.retainedAssociatedVariablesTransport state) localOutput :=
  Prod.ext
    (input.upperRepresentativePhaseTransport_updateOutgoingAllEdgePhase
      state.1 localOutput.1 presentation)
    (input.realAtomTimesHeadTailMeasurableEquiv_snd_update state.2 atom localOutput.2)

/-- The raw regular-contact all-edge state kernel commutes with the
retained-state projection. This combines the proved local fiber equality
and the literal update identity; no fixed-output restriction is inserted. -/
theorem rawStateUpdateKernel_map_retainedAssociatedVariablesTransport
    {d : ℕ} (epsilon : ℝ) {atom : (target).incidence.Atom}
    (presentation : (target).incidence.Definition73AtomBranchPresentation atom) :
    (definition73StateUpdateKernel
      (((deletion).pullbackDefinition73AtomBranchPresentation presentation).definition73RawAtomPhaseTimeKernel
        (d := d) epsilon)
      (fun pair ↦ ((deletion).pullbackDefinition73AtomBranchPresentation presentation).updateAllEdgePhaseTimeState
        pair.1 pair.2)
      ((deletion).pullbackDefinition73AtomBranchPresentation presentation).measurable_updateAllEdgePhaseTimeState).map
        input.retainedAssociatedVariablesTransport =
      (definition73StateUpdateKernel
        (presentation.definition73RawAtomPhaseTimeKernel epsilon)
        (fun pair ↦ presentation.updateAllEdgePhaseTimeState pair.1 pair.2)
        presentation.measurable_updateAllEdgePhaseTimeState).comap
          input.retainedAssociatedVariablesTransport
          input.measurable_retainedAssociatedVariablesTransport := by
  let pulled := (deletion).pullbackDefinition73AtomBranchPresentation presentation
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

end Definition75SmallestOAtomRemovalInput

end

end Boltzmann.Molecule
