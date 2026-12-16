module

public import Boltzmann.Molecule.Definition317GeometricPrescription
public import Boltzmann.Molecule.LayerCutMolecule

/-!
# All-line temporal completion of an auxiliary geometric candidate

The relative predicate fixes incidence, physical particles and atom layers,
but does not equate a candidate's lifespans with the ambient lifespans.
Before taking a temporal cut, give the AUXILIARY candidate full lifespans.
This retains its incidence, links, event clocks, trajectory and complete
maximal-piece map. Every original physical line then occurs in every cut,
including lines having no selected atom.

The ambient molecule and its roots are unchanged. The auxiliary completion
has different lifespan/root data; no data isomorphism or equality with the
paper's source-piece carrier is asserted. Restricting this full carrier to
the genuine source piece remains a separate construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Retain the original incidence, atom layers and links, while extending
every auxiliary line from the lowest layer to the root sentinel. -/
def MoleculeData.allLineLayerCompletion (data : MoleculeData) : MoleculeData where
  incidence := data.incidence
  layers := {
    bounds := data.layers.bounds
    atomLayer := data.layers.atomLayer
    startLayer := fun _ => data.layers.bounds.bottom
    finishLayer := fun _ => .rootSentinel }
  links := data.links

/-- Full auxiliary lifespans preserve all well-formedness conditions.
The old link certificate supplies layer one whenever a link exists. -/
theorem MoleculeData.allLineLayerCompletion_wellFormed
    (data : MoleculeData) (wellFormed : data.WellFormed) :
    data.allLineLayerCompletion.WellFormed where
  linePathWellFormed := wellFormed.linePathWellFormed
  atomsHaveTwoTopPorts := wellFormed.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := wellFormed.atomsHaveTwoBottomPorts
  parentAcyclic := wellFormed.parentAcyclic
  layerWellFormed := {
    parentLayersMonotone := wellFormed.parentLayersMonotone
    atomsWithinLifespans := fun {atom} {_} _ =>
      ⟨(data.layers.atomLayer atom).lower_le, trivial⟩ }
  initialLinkWellFormed := {
    linkEnds_injective := wellFormed.linkEnds_injective
    ellLo_eq_one := wellFormed.ellLo_eq_one_of_link
    endpoints_start_at_one := fun link _ _ => wellFormed.ellLo_eq_one_of_link link }

/-- Every original physical line, including an empty one, belongs to
every physical layer of this auxiliary completion. -/
theorem MoleculeData.allLineLayerCompletion_line_occurs
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    (line : data.incidence.Line) :
    line ∈ data.allLineLayerCompletion.layers.linesOccurringAt layer :=
  (data.allLineLayerCompletion.layers.mem_linesOccurringAt layer line).mpr
    ⟨layer.lower_le, trivial⟩

/-- A temporal cut of the auxiliary completion has exactly the complete
original line carrier. This includes one cut line for every spectator. -/
def MoleculeData.allLineLayerCompletion_cutLineEquiv
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    (data.allLineLayerCompletion.layerCutMoleculeData
      (data.allLineLayerCompletion_wellFormed wellFormed) layer).incidence.Line ≃
        data.incidence.Line where
  toFun line := ((data.allLineLayerCompletion.layerCutLineEquivIdentity layer).symm line).1
  invFun line := data.allLineLayerCompletion.layerCutLineEquivIdentity layer
    ⟨line, data.allLineLayerCompletion_line_occurs layer line⟩
  left_inv line := by
    apply (data.allLineLayerCompletion.layerCutLineEquivIdentity layer).symm.injective
    rw [Equiv.symm_apply_apply]
  right_inv line := congrArg Subtype.val
    ((data.allLineLayerCompletion.layerCutLineEquivIdentity layer).symm_apply_apply
      ⟨line, data.allLineLayerCompletion_line_occurs layer line⟩)

/-- Auxiliary lifespan completion keeps every field of the original
associated geometry; only its well-formedness proof is reconstructed. -/
def AssociatedTopologicalReduction.allLineLayerCompletion
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau) :
    AssociatedTopologicalReduction data.allLineLayerCompletion epsilon gamma tau :=
  { reduction with
    moleculeWellFormed := data.allLineLayerCompletion_wellFormed reduction.moleculeWellFormed
    events := {
      eventTime := reduction.events.eventTime
      collisionEquiv := reduction.events.collisionEquiv
      overlapEmbedding := reduction.events.overlapEmbedding
      collision_time := reduction.events.collision_time
      overlap_time := reduction.events.overlap_time } }

/-- The whole actual maximal-piece map is literally preserved. -/
theorem AssociatedTopologicalReduction.allLineLayerCompletion_segmentPieceEquiv
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau) :
    reduction.allLineLayerCompletion.segmentPieceEquiv = reduction.segmentPieceEquiv := rfl

/-- The same unchanged-map completion is available before the last layer
has run for a full layer width. Its original terminal band is retained. -/
def CompletedPrescribedTopologicalReduction.allLineLayerCompletion
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal) :
    CompletedPrescribedTopologicalReduction data.allLineLayerCompletion epsilon gamma tau terminal :=
  { reduction with
    moleculeWellFormed := data.allLineLayerCompletion_wellFormed reduction.moleculeWellFormed
    events := {
      eventTime := reduction.events.eventTime
      collisionEquiv := reduction.events.collisionEquiv
      overlapEmbedding := reduction.events.overlapEmbedding
      collision_time := reduction.events.collision_time
      overlap_time := reduction.events.overlap_time } }

/-- Complete only the auxiliary candidate's lifespans. The same physical
history is represented, with exactly the same C atoms and clocks. -/
def CompletedPrescribedCMoleculeReductionCandidate.allLineLayerCompletion
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal) :
    CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal where
  data := candidate.data.allLineLayerCompletion
  isCMolecule := candidate.isCMolecule
  reduction := candidate.reduction.allLineLayerCompletion

/-- Completing auxiliary lifespans changes neither the actual event
clock nor the complete global maximal-piece correspondence. -/
theorem CompletedPrescribedCMoleculeReductionCandidate.allLineLayerCompletion_readers
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal) :
    candidate.allLineLayerCompletion.reduction.events.eventTime =
        candidate.reduction.events.eventTime ∧
      candidate.allLineLayerCompletion.reduction.segmentPieceEquiv =
        candidate.reduction.segmentPieceEquiv := ⟨rfl, rfl⟩

/-- Every literal relative candidate admits the all-line temporal
completion, with the SAME ambient subset, all-particle labels and exact
original atom layers. No ambient lifespan or root field is modified. -/
def CompletedPrescribedCandidateSubmoleculeRealization.allLineLayerCompletion
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed) :
    CompletedPrescribedCandidateSubmoleculeRealization labels
      candidate.allLineLayerCompletion completed where
  lineRealization := {
    lineEquiv := relative.lineRealization.lineEquiv
    particleLabel_map := relative.lineRealization.particleLabel_map }
  submoleculeRealization := { relative.submoleculeRealization with
    targetWellFormed := candidate.data.allLineLayerCompletion_wellFormed
      candidate.reduction.moleculeWellFormed }
  ambientLowestLayerPositive := relative.ambientLowestLayerPositive
  atomLayer_map := relative.atomLayer_map
  atomIncidentLine_map := relative.atomIncidentLine_map

end
end Boltzmann.Molecule
