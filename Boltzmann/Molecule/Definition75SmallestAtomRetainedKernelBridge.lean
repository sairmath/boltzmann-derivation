module

public import Boltzmann.Molecule.Definition75SmallestAtomTimeBridge
public import Boltzmann.Molecule.Definition75SmallestOAtomRetainedKernelTransport

/-!
# Proposition 7.5: original-source retained local kernels

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5
proof part 3, printed pages 64--67, especially the retained variables
in (7.14).

This module reconstructs a retained target atom's branch presentation on
the original C/O source. The four ports are the literal retained-port
preimages. Membership, serial pairing and exhaustivity are transported
through the kind-only retag, not assumed from carrier cardinalities.
Each retained atom keeps its original kind, so its actual local singular
fiber and raw kernel agree after the explicit phase/time projection.

The deleted atom is absent from these statements. In particular no removed
C-kernel is identified with an O-kernel, and the deletion certificate remains
an O-deletion of the retagged source. No state-update kernel, product of
singular kernels, physical indicator recursion, strict-endpoint replacement
or complete identity (7.13)--(7.16) is asserted.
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

/-- Kind-only retagging leaves each literal bottom-port fiber unchanged. -/
theorem retaggedSource_bottomPortsAt_eq (atom : source.incidence.Atom) :
    input.retaggedSource.incidence.bottomPortsAt atom =
      source.incidence.bottomPortsAt atom :=
  rfl

/-- Kind-only retagging leaves each literal top-port fiber unchanged. -/
theorem retaggedSource_topPortsAt_eq (atom : source.incidence.Atom) :
    input.retaggedSource.incidence.topPortsAt atom =
      source.incidence.topPortsAt atom :=
  rfl

/-- The complete serial pairing predicate keeps the same original atom,
ports and particle-line owner through the kind-only retag. -/
theorem retaggedSource_definition73SerialPairAt_iff
    (atom : source.incidence.Atom) (bottom top : source.incidence.Port) :
    input.retaggedSource.incidence.Definition73SerialPairAt atom bottom top ↔
      source.incidence.Definition73SerialPairAt atom bottom top :=
  Iff.rfl

/-- Pull a target presentation back to the original source using the actual
retained atom and port preimages. Only the structural presentation is
transported through retagging; its atom kind is handled separately below. -/
def pullbackDefinition73AtomBranchPresentation
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    source.incidence.Definition73AtomBranchPresentation
      (input.retainedAtomEquiv.symm atom).1 := by
  let pulled := input.deletion.pullbackDefinition73AtomBranchPresentation presentation
  refine {
    bottomFirst := pulled.bottomFirst
    bottomSecond := pulled.bottomSecond
    topFirst := pulled.topFirst
    topSecond := pulled.topSecond
    bottomFirst_mem := ?_
    bottomSecond_mem := ?_
    topFirst_mem := ?_
    topSecond_mem := ?_
    bottomFirst_ne_second := pulled.bottomFirst_ne_second
    topFirst_ne_second := pulled.topFirst_ne_second
    first_serial := ?_
    second_serial := ?_
    bottom_exhaustive := ?_
    top_exhaustive := ?_ }
  · exact pulled.bottomFirst_mem
  · exact pulled.bottomSecond_mem
  · exact pulled.topFirst_mem
  · exact pulled.topSecond_mem
  · simpa only [input.retaggedSource_definition73SerialPairAt_iff,
      input.retainedAtomEquiv_symm_apply_val] using pulled.first_serial
  · simpa only [input.retaggedSource_definition73SerialPairAt_iff,
      input.retainedAtomEquiv_symm_apply_val] using pulled.second_serial
  · intro port hport
    apply pulled.bottom_exhaustive port
    exact hport
  · intro port hport
    apply pulled.top_exhaustive port
    exact hport

@[simp] theorem pullbackDefinition73AtomBranchPresentation_bottomFirst
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (input.pullbackDefinition73AtomBranchPresentation presentation).bottomFirst =
      (input.deletion.portEquiv.symm presentation.bottomFirst).1 :=
  rfl

@[simp] theorem pullbackDefinition73AtomBranchPresentation_bottomSecond
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (input.pullbackDefinition73AtomBranchPresentation presentation).bottomSecond =
      (input.deletion.portEquiv.symm presentation.bottomSecond).1 :=
  rfl

@[simp] theorem pullbackDefinition73AtomBranchPresentation_topFirst
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (input.pullbackDefinition73AtomBranchPresentation presentation).topFirst =
      (input.deletion.portEquiv.symm presentation.topFirst).1 :=
  rfl

@[simp] theorem pullbackDefinition73AtomBranchPresentation_topSecond
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (input.pullbackDefinition73AtomBranchPresentation presentation).topSecond =
      (input.deletion.portEquiv.symm presentation.topSecond).1 :=
  rfl

/-- The target incoming pair reads the exact original source presentation,
with the same ordered serial branches. -/
theorem incomingPhasePair_eq_pullback {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    presentation.incomingPhasePair
        (input.deletion.upperRepresentativePhaseTransport phases) =
      (input.pullbackDefinition73AtomBranchPresentation presentation).incomingPhasePair
        phases := by
  apply Prod.ext
  · exact input.toRetaggedSmallestOAtomRemovalInput.upperRepresentativePhaseTransport_targetPort
      phases presentation.bottomFirst
  · exact input.toRetaggedSmallestOAtomRemovalInput.upperRepresentativePhaseTransport_targetPort
      phases presentation.bottomSecond

/-- The target outgoing pair reads the same original upper-port phases. -/
theorem outgoingPhasePair_eq_pullback {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    presentation.outgoingPhasePair
        (input.deletion.upperRepresentativePhaseTransport phases) =
      (input.pullbackDefinition73AtomBranchPresentation presentation).outgoingPhasePair
        phases := by
  apply Prod.ext
  · exact input.toRetaggedSmallestOAtomRemovalInput.upperRepresentativePhaseTransport_targetPort
      phases presentation.topFirst
  · exact input.toRetaggedSmallestOAtomRemovalInput.upperRepresentativePhaseTransport_targetPort
      phases presentation.topSecond

/-- The exact local input preserves the external diameter and the ordered
incoming phase pair on the original source. -/
theorem kernelInputCoordinates_eq_pullback {d : ℕ}
    (epsilon : ℝ)
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    presentation.kernelInputCoordinates
        (epsilon, input.deletion.upperRepresentativePhaseTransport phases) =
      (input.pullbackDefinition73AtomBranchPresentation presentation).kernelInputCoordinates
        (epsilon, phases) :=
  Prod.ext rfl (input.incomingPhasePair_eq_pullback phases presentation)

/-- Project original source phases and times to the actual canonical target.
The phase component reads upper representatives, not lower ones. -/
def retainedAssociatedVariablesTransport {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    Definition73AllEdgeRealAssociatedVariables d input.deletionTarget.incidence :=
  (input.deletion.upperRepresentativePhaseTransport state.1,
    (input.realAtomTimesHeadTailMeasurableEquiv state.2).2)

/-- The original-source state projection is measurable. It is not asserted
to preserve all-source product volume. -/
theorem measurable_retainedAssociatedVariablesTransport {d : ℕ} :
    Measurable (input.retainedAssociatedVariablesTransport (d := d)) :=
  ((input.deletion.measurable_upperRepresentativePhaseTransport d).comp measurable_fst).prodMk
    (measurable_snd.comp
      (input.realAtomTimesHeadTailMeasurableEquiv.measurable.comp measurable_snd))

@[simp] theorem retainedAssociatedVariablesTransport_time {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (atom : input.deletionTarget.incidence.Atom) :
    (input.retainedAssociatedVariablesTransport state).2 atom =
      state.2 (input.retainedAtomEquiv.symm atom).1 :=
  input.realAtomTimesHeadTailMeasurableEquiv_snd state.2 atom

/-- The output reader retains both original outgoing phases and the actual
retained original atom's stored time. -/
theorem kernelOutputCoordinates_eq_pullback {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    presentation.kernelOutputCoordinates (input.retainedAssociatedVariablesTransport state) =
      (input.pullbackDefinition73AtomBranchPresentation presentation).kernelOutputCoordinates
        state :=
  Prod.ext (input.outgoingPhasePair_eq_pullback state.1 presentation)
    (input.retainedAssociatedVariablesTransport_time state atom)

/-- Every retained target atom has its original source C/O kind, without
making any assertion about the removed atom's retagged kernel. -/
theorem retainedTarget_atomKind (atom : input.deletionTarget.incidence.Atom) :
    input.deletionTarget.incidence.atomKind atom =
      source.incidence.atomKind (input.retainedAtomEquiv.symm atom).1 :=
  input.deletionTarget_atomKind_eq_source atom

/-- Equality of actual retained regular-contact measures at the original
source input. The deleted atom is excluded by the retained-atom equivalence. -/
theorem phaseTimeRegularContactFiber_eq_pullback {d : ℕ}
    (epsilon : ℝ)
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    presentation.phaseTimeRegularContactFiber
        (epsilon, input.deletion.upperRepresentativePhaseTransport phases) =
      (input.pullbackDefinition73AtomBranchPresentation presentation).phaseTimeRegularContactFiber
        (epsilon, phases) := by
  unfold RawIncidence.Definition73AtomBranchPresentation.phaseTimeRegularContactFiber
  rw [input.retainedTarget_atomKind,
    input.kernelInputCoordinates_eq_pullback epsilon phases presentation]

/-- The retained raw atom kernel commutes with the exact original-source
state projection; its local output carrier is the same on both sides. -/
theorem rawAtomPhaseTimeKernel_comap_retainedAssociatedVariablesTransport
    {d : ℕ} (epsilon : ℝ) {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (presentation.definition73RawAtomPhaseTimeKernel (d := d) epsilon).comap
        input.retainedAssociatedVariablesTransport
        input.measurable_retainedAssociatedVariablesTransport =
      (input.pullbackDefinition73AtomBranchPresentation presentation).definition73RawAtomPhaseTimeKernel
        epsilon := by
  apply Kernel.ext
  intro state
  rw [Kernel.comap_apply,
    RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomPhaseTimeKernel_apply,
    RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomPhaseTimeKernel_apply]
  exact input.phaseTimeRegularContactFiber_eq_pullback epsilon state.1 presentation

/-- The retained target's closed time window has exactly the original
source endpoints and the same externally supplied lower bound. -/
theorem closedInductionTimeWindow_retainedTarget
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (atom : input.deletionTarget.incidence.Atom) :
    definition75ClosedInductionTimeWindow input.deletionTarget.layers tau atom tMin =
      definition75ClosedInductionTimeWindow source.layers tau
        (input.retainedAtomEquiv.symm atom).1 tMin := by
  unfold definition75ClosedInductionTimeWindow definition75AtomLayerLowerTime
    definition75AtomLayerUpperTime
  rw [input.deletionTarget_atomLayer_val atom]

/-- The same exact retained singular fiber equality with the same closed
time restriction; no strict/closed endpoint replacement is used. -/
theorem phaseTimeRegularContactFiber_restrict_closedWindow_eq_pullback
    {d : ℕ} (epsilon : ℝ)
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (tau : PositiveLayerWidth) (tMin : ℝ)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (presentation.phaseTimeRegularContactFiber
        (epsilon, input.deletion.upperRepresentativePhaseTransport phases)).restrict
        (Prod.snd ⁻¹' definition75ClosedInductionTimeWindow
          input.deletionTarget.layers tau atom tMin) =
      ((input.pullbackDefinition73AtomBranchPresentation presentation).phaseTimeRegularContactFiber
        (epsilon, phases)).restrict
        (Prod.snd ⁻¹' definition75ClosedInductionTimeWindow source.layers tau
          (input.retainedAtomEquiv.symm atom).1 tMin) := by
  rw [input.phaseTimeRegularContactFiber_eq_pullback epsilon phases presentation,
    input.closedInductionTimeWindow_retainedTarget tau tMin atom]

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
