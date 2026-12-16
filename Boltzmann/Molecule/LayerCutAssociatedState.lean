module

public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance
public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport

/-!
# Regular associated coordinates of the literal layer cut

Use the existing literal layer-cut molecule and its exact two-branch edge
carrier. Original incident edges read their own phase, while each induced
empty line has its own phase. Absolute atom clocks are not shifted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds)

/-- The actual cut reads original incident-edge coordinates and retains
one independent phase for every induced empty line. -/
def layerCutAssociatedState {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (emptyPhases : data.incidence.Line → PhasePoint d) :
    Definition73AllEdgeRealAssociatedVariables d
      (data.layerCutMoleculeData wellFormed layer).incidence :=
  (fun edge => match (data.layerCutEdgeEquivIdentity layer).symm edge with
    | .inl retained => state.1 retained.1
    | .inr empty => emptyPhases empty.1,
   fun atom => state.2 ((data.layerCutAtomEquivIdentity layer).symm atom).1)

/-- Every actual retained port uses the phase of its own original edge. -/
theorem layerCutAssociatedState_port {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (emptyPhases : data.incidence.Line → PhasePoint d)
    (port : (data.layerCutMoleculeData wellFormed layer).incidence.Port) :
    (data.layerCutAssociatedState wellFormed layer state emptyPhases).1
      ((data.layerCutMoleculeData wellFormed layer).incidence.portEdge port) =
      state.1 (data.incidence.portEdge ((data.layerCutPortEquivIdentity layer).symm port).1) := by
  change (match (data.layerCutEdgeEquivIdentity layer).symm
      (data.layerCutEdgeEquivIdentity layer
        (data.layerPortCutEdge layer ((data.layerCutPortEquivIdentity layer).symm port))) with
    | .inl retained => state.1 retained.1
    | .inr empty => emptyPhases empty.1) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The synthetic empty edge retains exactly its own line's phase. -/
theorem layerCutAssociatedState_empty {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (emptyPhases : data.incidence.Line → PhasePoint d)
    (empty : data.LayerEmptyEdge layer) :
    (data.layerCutAssociatedState wellFormed layer state emptyPhases).1
      (data.layerCutEdgeEquivIdentity layer (.inr empty)) = emptyPhases empty.1 := by
  simp only [layerCutAssociatedState, Equiv.symm_apply_apply]

/-- The original atom decoder is injective, even if several atoms have
the same layer or the same physical particle pair. -/
theorem layerCutAssociatedState_atom_injective :
    Function.Injective (fun atom : (data.layerCutMoleculeData wellFormed layer).incidence.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1) := by
  intro first second equal
  exact (data.layerCutAtomEquivIdentity layer).symm.injective (Subtype.ext equal)

/-- Strict original physical-layer windows and parent-time order both
restrict to the actual cut, with the original absolute clock unchanged. -/
theorem layerCutAssociatedState_timeDomain {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (emptyPhases : data.incidence.Line → PhasePoint d)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    (data.layerCutAssociatedState wellFormed layer state emptyPhases).2 ∈
      definition73RealAssociatedTimeDomain
        (data.layerCutMoleculeData wellFormed layer).layers tau := by
  refine ⟨?_, ?_⟩
  · intro atom
    let original := (data.layerCutAtomEquivIdentity layer).symm atom
    have originalLayer := (data.layers.mem_atomsAt layer original.1).mp original.2
    have actual := domain.1 original.1
    rw [originalLayer] at actual
    exact actual
  · intro parent child relation
    exact domain.2 _ _ (data.layerCutRawIncidence_parent_decode wellFormed layer
      (data.layerCutInitialLinkCount layer) parent child relation)

/-- Distinct original event clocks remain distinct under literal layer
restriction; no pair-level identification is introduced. -/
theorem layerCutAssociatedState_time_injective {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (emptyPhases : data.incidence.Line → PhasePoint d)
    (distinct : Function.Injective state.2) :
    Function.Injective (data.layerCutAssociatedState wellFormed layer state emptyPhases).2 :=
  distinct.comp (data.layerCutAssociatedState_atom_injective wellFormed layer)

private theorem original_port_mem
    (atom : (data.layerCutMoleculeData wellFormed layer).incidence.Atom)
    (port : (data.layerCutMoleculeData wellFormed layer).incidence.Port) (side : Side)
    (member : port ∈ (data.layerCutMoleculeData wellFormed layer).incidence.portsAtAtomOnSide
      atom side) :
    ((data.layerCutPortEquivIdentity layer).symm port).1 ∈ data.incidence.portsAtAtomOnSide
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 side := by
  rw [RawIncidence.mem_portsAtAtomOnSide] at member ⊢
  refine ⟨?_, member.2⟩
  have same := congrArg (data.layerCutAtomEquivIdentity layer).symm member.1
  change (data.layerCutAtomEquivIdentity layer).symm
    (data.layerCutAtomEquivIdentity layer
      (data.layerPortAtom layer ((data.layerCutPortEquivIdentity layer).symm port))) =
    (data.layerCutAtomEquivIdentity layer).symm atom at same
  rw [Equiv.symm_apply_apply] at same
  exact congrArg Subtype.val same

private theorem original_port_exhaustive
    (atom : (data.layerCutMoleculeData wellFormed layer).incidence.Atom)
    (port : data.incidence.Port) (side : Side)
    (member : port ∈ data.incidence.portsAtAtomOnSide
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 side) :
    ∃ localPort : (data.layerCutMoleculeData wellFormed layer).incidence.Port,
      localPort ∈ (data.layerCutMoleculeData wellFormed layer).incidence.portsAtAtomOnSide
        atom side ∧ ((data.layerCutPortEquivIdentity layer).symm localPort).1 = port := by
  have atAtom := (RawIncidence.mem_portsAtAtomOnSide _ _ _ _).mp member
  have retained : data.layers.atomLayer (data.incidence.portAtom port) = layer := by
    rw [atAtom.1]
    exact (data.layers.mem_atomsAt layer _).mp ((data.layerCutAtomEquivIdentity layer).symm atom).2
  let original : data.LayerPort layer := ⟨port, retained⟩
  refine ⟨data.layerCutPortEquivIdentity layer original, ?_, ?_⟩
  · rw [RawIncidence.mem_portsAtAtomOnSide]
    constructor
    · change data.layerCutAtomEquivIdentity layer
        (data.layerPortAtom layer ((data.layerCutPortEquivIdentity layer).symm
          (data.layerCutPortEquivIdentity layer original))) = atom
      rw [Equiv.symm_apply_apply]
      exact (congrArg (data.layerCutAtomEquivIdentity layer)
        (Subtype.ext atAtom.1)).trans ((data.layerCutAtomEquivIdentity layer).apply_symm_apply atom)
    · change data.incidence.portSide ((data.layerCutPortEquivIdentity layer).symm
        (data.layerCutPortEquivIdentity layer original)).1 = side
      simpa only [Equiv.symm_apply_apply] using atAtom.2
  · exact congrArg Subtype.val ((data.layerCutPortEquivIdentity layer).symm_apply_apply original)

private theorem original_port_injective :
    Function.Injective (fun port : (data.layerCutMoleculeData wellFormed layer).incidence.Port =>
      ((data.layerCutPortEquivIdentity layer).symm port).1) := by
  intro first second equal
  exact (data.layerCutPortEquivIdentity layer).symm.injective (Subtype.ext equal)

private theorem original_serial
    {atom : (data.layerCutMoleculeData wellFormed layer).incidence.Atom}
    {bottom top : (data.layerCutMoleculeData wellFormed layer).incidence.Port}
    (paired : (data.layerCutMoleculeData wellFormed layer).incidence.Definition73SerialPairAt
      atom bottom top) :
    data.incidence.Definition73SerialPairAt ((data.layerCutAtomEquivIdentity layer).symm atom).1
      ((data.layerCutPortEquivIdentity layer).symm bottom).1
      ((data.layerCutPortEquivIdentity layer).symm top).1 := by
  refine ⟨original_port_mem data wellFormed layer atom bottom .bottom paired.1,
    original_port_mem data wellFormed layer atom top .top paired.2.1, ?_⟩
  have original := congrArg (fun line => ((data.layerCutLineEquivIdentity layer).symm line).1) paired.2.2
  change ((data.layerCutLineEquivIdentity layer).symm
      (data.layerCutLineEquivIdentity layer (data.layerCutEdgeLine wellFormed layer
        ((data.layerCutEdgeEquivIdentity layer).symm (data.layerCutEdgeEquivIdentity layer
          (data.layerPortCutEdge layer ((data.layerCutPortEquivIdentity layer).symm bottom))))))).1 =
    ((data.layerCutLineEquivIdentity layer).symm
      (data.layerCutLineEquivIdentity layer (data.layerCutEdgeLine wellFormed layer
        ((data.layerCutEdgeEquivIdentity layer).symm (data.layerCutEdgeEquivIdentity layer
          (data.layerPortCutEdge layer ((data.layerCutPortEquivIdentity layer).symm top))))))).1 at original
  simpa only [Equiv.symm_apply_apply, layerCutEdgeLine_port, layerPortLine_val] using original

private def originalPresentation
    {atom : (data.layerCutMoleculeData wellFormed layer).incidence.Atom}
    (presentation : (data.layerCutMoleculeData wellFormed layer).incidence.Definition73AtomBranchPresentation atom) :
    data.incidence.Definition73AtomBranchPresentation
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 where
  bottomFirst := ((data.layerCutPortEquivIdentity layer).symm presentation.bottomFirst).1
  bottomSecond := ((data.layerCutPortEquivIdentity layer).symm presentation.bottomSecond).1
  topFirst := ((data.layerCutPortEquivIdentity layer).symm presentation.topFirst).1
  topSecond := ((data.layerCutPortEquivIdentity layer).symm presentation.topSecond).1
  bottomFirst_mem := original_port_mem data wellFormed layer _ _ _ presentation.bottomFirst_mem
  bottomSecond_mem := original_port_mem data wellFormed layer _ _ _ presentation.bottomSecond_mem
  topFirst_mem := original_port_mem data wellFormed layer _ _ _ presentation.topFirst_mem
  topSecond_mem := original_port_mem data wellFormed layer _ _ _ presentation.topSecond_mem
  bottomFirst_ne_second := (original_port_injective data wellFormed layer).ne presentation.bottomFirst_ne_second
  topFirst_ne_second := (original_port_injective data wellFormed layer).ne presentation.topFirst_ne_second
  first_serial := original_serial data wellFormed layer presentation.first_serial
  second_serial := original_serial data wellFormed layer presentation.second_serial
  bottom_exhaustive port member := by
    obtain ⟨localPort, localMem, rfl⟩ := original_port_exhaustive data wellFormed layer atom port .bottom member
    exact (presentation.bottom_exhaustive localPort localMem).imp
      (congrArg (fun port => ((data.layerCutPortEquivIdentity layer).symm port).1))
      (congrArg (fun port => ((data.layerCutPortEquivIdentity layer).symm port).1))
  top_exhaustive port member := by
    obtain ⟨localPort, localMem, rfl⟩ := original_port_exhaustive data wellFormed layer atom port .top member
    exact (presentation.top_exhaustive localPort localMem).imp
      (congrArg (fun port => ((data.layerCutPortEquivIdentity layer).symm port).1))
      (congrArg (fun port => ((data.layerCutPortEquivIdentity layer).symm port).1))

/-- Every retained C/O atom keeps its original regular contact relation.
This is proved for every branch presentation of the existing cut molecule. -/
theorem layerCutAssociatedState_regular {d : ℕ} {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (emptyPhases : data.incidence.Line → PhasePoint d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (localPresentations : (data.layerCutMoleculeData wellFormed layer).incidence.Definition73AtomBranchPresentationFamily) :
    ∀ atom, data.layerCutAssociatedState wellFormed layer state emptyPhases ∈
      (localPresentations atom).definition73RegularContactStateSet epsilon := by
  intro atom
  have actual := regular ((data.layerCutAtomEquivIdentity layer).symm atom).1
  rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
    wellFormed.linePathWellFormed (presentations _)
    (originalPresentation data wellFormed layer (localPresentations atom)) epsilon] at actual
  have timeRead : (data.layerCutAssociatedState wellFormed layer state emptyPhases).2 atom =
      state.2 ((data.layerCutAtomEquivIdentity layer).symm atom).1 := rfl
  have kindRead : (data.layerCutMoleculeData wellFormed layer).incidence.atomKind atom =
      data.incidence.atomKind ((data.layerCutAtomEquivIdentity layer).symm atom).1 := rfl
  simpa only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
    RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
    originalPresentation, layerCutAssociatedState_port, timeRead, kindRead] using actual

/-- The original state's regularity and strict clocks construct an actual
associated reduction of the existing temporal cut, with exact coordinate
readers. Agreement with a restricted original trajectory is a separate step. -/
theorem layerCutAssociatedState_assembledReduction
    {d : ℕ} (dimension : 2 ≤ d) {epsilon : ℝ} (diameter : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ layer.1)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (emptyPhases : data.incidence.Line → PhasePoint d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (distinct : Function.Injective state.2) :
    let cut := data.layerCutMoleculeData wellFormed layer
    let cutWF := data.layerCutMoleculeData_wellFormed wellFormed layer
    let cutState := data.layerCutAssociatedState wellFormed layer state emptyPhases
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((cut.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm cutState
    ∃ actual : AssociatedTopologicalReduction cut epsilon
      (cutWF.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) tau.1,
      actual.lineParticleEquiv = labels ∧ actual.absoluteClockEdgePhase = cutState.1 ∧
        actual.absoluteClockAtomTimes = cutState.2 := by
  dsimp only
  let cut := data.layerCutMoleculeData wellFormed layer
  let cutWF := data.layerCutMoleculeData_wellFormed wellFormed layer
  let cutState := data.layerCutAssociatedState wellFormed layer state emptyPhases
  let localPresentations := cutWF.definition73AtomBranchPresentationFamily
  have localRegular := data.layerCutAssociatedState_regular wellFormed layer state emptyPhases
    presentations regular localPresentations
  have localDomain := data.layerCutAssociatedState_timeDomain wellFormed layer tau state emptyPhases domain
  have localDistinct := data.layerCutAssociatedState_time_injective wellFormed layer state emptyPhases distinct
  refine ⟨cutWF.definition73AssembledGeneralAssociatedReduction dimension lowest labels
    localPresentations tau diameter cutState localRegular localDomain localDistinct, ?_, ?_, ?_⟩
  · exact cutWF.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv dimension lowest
      labels localPresentations tau diameter cutState localRegular localDomain localDistinct
  · exact cutWF.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase dimension lowest
      labels localPresentations tau diameter cutState localRegular localDomain localDistinct
  · exact cutWF.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes dimension lowest
      labels localPresentations tau diameter cutState localRegular localDomain localDistinct

end
end Boltzmann.Molecule.MoleculeData
