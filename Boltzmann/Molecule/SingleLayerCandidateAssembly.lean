module

public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates
public import Boltzmann.Molecule.Submolecule

/-!
# Auxiliary one-layer assembly of the same candidate incidence

Keep the existing incidence, all original end forms and links, and give
only the auxiliary candidate one local layer with full lifespans. Existing
associated assembly then uses the actual positive terminal time as its
width when all its event clocks lie strictly inside that time interval.

The original ambient molecule, roots and physical layer width are not
changed. Returning to the original width uses the existing prescribed
relayer separately. No target reduction or physical history is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- One local auxiliary layer on exactly the same incidence and links.
Full auxiliary lifespans include all original empty particle lines. -/
def MoleculeData.singleLayerCandidateData (data : MoleculeData) : MoleculeData where
  incidence := data.incidence
  layers := {
    bounds := ⟨1, 1, le_rfl⟩
    atomLayer := fun _ => (⟨1, 1, le_rfl⟩ : LayerBounds).bottom
    startLayer := fun _ => (⟨1, 1, le_rfl⟩ : LayerBounds).bottom
    finishLayer := fun _ => .rootSentinel }
  links := data.links

/-- Auxiliary local layers preserve actual incidence well-formedness
and all original link endpoint requirements. -/
theorem MoleculeData.singleLayerCandidateData_wellFormed
    (data : MoleculeData) (wellFormed : data.WellFormed) :
    data.singleLayerCandidateData.WellFormed where
  linePathWellFormed := wellFormed.linePathWellFormed
  atomsHaveTwoTopPorts := wellFormed.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := wellFormed.atomsHaveTwoBottomPorts
  parentAcyclic := wellFormed.parentAcyclic
  layerWellFormed := {
    parentLayersMonotone := fun {_} {_} _ => le_rfl
    atomsWithinLifespans := fun {_} {_} _ => ⟨le_rfl, trivial⟩ }
  initialLinkWellFormed := {
    linkEnds_injective := wellFormed.linkEnds_injective
    ellLo_eq_one := fun _ => rfl
    endpoints_start_at_one := fun _ _ _ => rfl }

/-- Relayering only the auxiliary target retains its exact original
induced atom/port/incident-edge realization and incident-line reader. -/
def AtomSubmoleculeRealization.singleLayerCandidateData
    {ambient target : MoleculeData} {completed : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target completed) :
    AtomSubmoleculeRealization ambient target.singleLayerCandidateData completed :=
  { realization with
    targetWellFormed := target.singleLayerCandidateData_wellFormed realization.targetWellFormed }

/-- The original regular state constructs actual geometry of width equal
to its positive endpoint. Every particle, phase and atom clock is read back
exactly, with the auxiliary zero clock origin proved rather than assumed. -/
theorem MoleculeData.exists_singleLayerCandidateAssociatedReduction
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (dimension : 2 ≤ d) {epsilon : ℝ} (diameter : 0 < epsilon)
    (terminal : PositiveLayerWidth)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (times : ∀ atom, 0 < state.2 atom ∧ state.2 atom < (terminal.1 : ℝ))
    (ordered : ∀ parent child, data.incidence.Parent parent child → state.2 child < state.2 parent)
    (distinct : Function.Injective state.2) :
    ∃ actual : AssociatedTopologicalReduction data.singleLayerCandidateData epsilon
        (wellFormed.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2) terminal.1,
      actual.lineParticleEquiv = labels ∧ actual.absoluteClockEdgePhase = state.1 ∧
        actual.absoluteClockAtomTimes = state.2 := by
  let auxiliary := data.singleLayerCandidateData
  let auxiliaryWF := data.singleLayerCandidateData_wellFormed wellFormed
  have domain : state.2 ∈ definition73RealAssociatedTimeDomain auxiliary.layers terminal := by
    refine ⟨?_, ordered⟩
    intro atom
    simpa only [auxiliary, singleLayerCandidateData, LayerBounds.bottom,
      Nat.cast_one, sub_self, zero_mul, one_mul] using times atom
  let origin : ℝ := ((auxiliary.layers.bounds.ellLo : ℝ) - 1) * (terminal.1 : ℝ)
  have zero : origin = 0 := by
    simp only [origin, auxiliary, singleLayerCandidateData, Nat.cast_one, sub_self, zero_mul]
  have shifted : (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state = state := by
    rw [zero]
    apply Prod.ext
    · funext edge
      change Kinetic.freeTransport 0 (state.1 edge) = state.1 edge
      exact Kinetic.freeTransport_zero _
    · funext atom
      exact sub_zero _
  let actual := auxiliaryWF.definition73AssembledGeneralAssociatedReduction dimension
    (by exact le_rfl) labels presentations terminal diameter state regular domain distinct
  have result : ∃ actual : AssociatedTopologicalReduction auxiliary epsilon
      (auxiliaryWF.linePathWellFormed.definition73AssembledTrajectory labels
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state).1
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state).2) terminal.1,
      actual.lineParticleEquiv = labels ∧ actual.absoluteClockEdgePhase = state.1 ∧
        actual.absoluteClockAtomTimes = state.2 :=
    ⟨actual,
      auxiliaryWF.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv dimension
        (by exact le_rfl) labels presentations terminal diameter state regular domain distinct,
      auxiliaryWF.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase dimension
        (by exact le_rfl) labels presentations terminal diameter state regular domain distinct,
      auxiliaryWF.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes dimension
        (by exact le_rfl) labels presentations terminal diameter state regular domain distinct⟩
  rw [shifted] at result
  exact result

end
end Boltzmann.Molecule
