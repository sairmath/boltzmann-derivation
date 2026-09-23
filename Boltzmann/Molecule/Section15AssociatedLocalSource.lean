import Boltzmann.Molecule.Section15LocalLayerRenumbering
import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv
import Boltzmann.HardSphere.PrescribedCollisionEventGraph

/-!
# The original associated history on exact local layers

Source: Definitions 3.8 and 3.22, equation (3.10), and Remark 3.24.
The actual associated reduction is transported to the auxiliary exactly
renumbered layer carrier. Every raw identity, physical particle, maximal
piece and collision clock is the SAME original one. No original first-layer
equals one hypothesis is imposed, and the trajectory is never replaced.

This local positive-grid adapter does not fix the arbitrary-history first
band. It does not infer E dynamics from a prescribed or admissible source.
Its purpose is to reuse proved event geometry with the actual shifted
associated clock and with label agreement derived from that same reduction.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem local_prescribed_window (data : MoleculeData) (tau : ℝ≥0)
    (layer : AtomLayer data.layers.bounds) :
    prescribedLayerTimeWindow data.section15LocalLayers tau (associatedTransportTime data tau)
        (section15LocalLayerEquiv _ layer) = associatedLayerTimeWindow data tau layer := by
  rw [← data.section15LocalLayers_window tau layer]
  by_cases earlier : (section15LocalLayerEquiv data.layers.bounds layer).1 <
      data.section15LocalLayers.layers.bounds.ellHi
  · simp only [prescribedLayerTimeWindow, earlier, if_pos]
    rfl
  · have last : (section15LocalLayerEquiv data.layers.bounds layer).1 =
        data.section15LocalLayers.layers.bounds.ellHi :=
      le_antisymm (AtomLayer.le_upper _) (le_of_not_gt earlier)
    simp only [prescribedLayerTimeWindow, earlier, if_false, layerTimeWindow]
    rw [last]
    rfl

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (reduction : AssociatedTopologicalReduction data epsilon gamma tau)

/-- The same physical reduction on explicitly translated local layers.
All original thirteen prescribed fields are constructed. -/
def section15LocalPrescribedReduction :
    PrescribedTopologicalReduction data.section15LocalLayers epsilon gamma tau
      (associatedTransportTime data tau) where
  dimension_at_least_two := reduction.dimension_at_least_two
  firstLayer_eq_one := rfl
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  terminal_in_band := by
    unfold InPrescribedTerminalBand InPrescribedLayerBand
    change (associatedLayerCount data : ℝ≥0) * tau ≤ (associatedLayerCount data : ℝ≥0) * tau ∧
      (associatedLayerCount data : ℝ≥0) * tau ≤ ((associatedLayerCount data + 1 : ℕ) : ℝ≥0) * tau
    refine ⟨le_rfl, mul_le_mul_of_nonneg_right ?_ (show 0 ≤ tau from bot_le)⟩
    exact_mod_cast Nat.le_succ (associatedLayerCount data)
  moleculeWellFormed := data.section15LocalLayers_wellFormed reduction.moleculeWellFormed
  trajectoryAdmissible := reduction.trajectoryAdmissible
  segmentPieceEquiv := reduction.segmentPieceEquiv
  events :=
    { eventTime := reduction.events.eventTime
      collisionEquiv := reduction.events.collisionEquiv
      overlapEmbedding := reduction.events.overlapEmbedding
      collision_time := reduction.events.collision_time
      overlap_time := reduction.events.overlap_time }
  collision_incidence := reduction.collision_incidence
  overlap_incidence := reduction.overlap_incidence
  parent_time_order := reduction.parent_time_order
  sameLine_sameParticle := reduction.sameLine_sameParticle
  layer_time := by
    intro atom
    change reduction.events.eventTime atom ∈
      prescribedLayerTimeWindow data.section15LocalLayers tau (associatedTransportTime data tau)
        (section15LocalLayerEquiv _ (data.layers.atomLayer atom))
    rw [local_prescribed_window]
    exact reduction.layer_time atom

theorem section15LocalPrescribedReduction_eventTime (atom : data.incidence.Atom) :
    reduction.section15LocalPrescribedReduction.events.eventTime atom = reduction.events.eventTime atom := rfl

theorem section15LocalPrescribedReduction_particle (segment : data.incidence.MaximalOvSegment) :
    (reduction.section15LocalPrescribedReduction.segmentPieceEquiv segment).1.particle =
      (reduction.segmentPieceEquiv segment).1.particle := rfl

end AssociatedTopologicalReduction

namespace AssociatedTopologicalReduction
variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
  (reduction : AssociatedTopologicalReduction data epsilon gamma tau) (allC : data.IsCMolecule)

/-- The actual physical labels of the original reduction give the view;
an independently chosen labeling is not presumed to agree. -/
def section15LocalCMoleculeView : Definition43PositiveCMoleculePrefixView data.incidence.lineCount where
  data := data.section15LocalLayers
  wellFormed := data.section15LocalLayers_wellFormed reduction.moleculeWellFormed
  isCMolecule := allC
  particleLabelEquiv := reduction.lineParticleEquiv

/-- Actual label agreement is derived, including isolated original lines. -/
theorem section15LocalCMoleculeView_particleLabels :
    Definition43PositiveParticleLabelAgreement (reduction.section15LocalCMoleculeView allC)
      reduction.section15LocalPrescribedReduction := by
  intro segment
  let edge := (data.incidence.orientedCSkeletonEdge
    reduction.moleculeWellFormed.linePathWellFormed segment).firstEdge
  have member : edge ∈ segment.1 := data.incidence.firstEdge_mem_segment
    reduction.moleculeWellFormed.linePathWellFormed segment
  have represented : data.incidence.maximalOvSegmentOf edge = segment :=
    (data.incidence.existsUnique_maximalOvSegment edge).unique
      (data.incidence.mem_maximalOvSegmentOf edge) member
  change reduction.lineParticleEquiv (data.incidence.lineOfEdge edge) =
    (reduction.segmentPieceEquiv segment).1.particle
  exact (reduction.segmentPiece_particle_eq_lineParticle edge).symm.trans
    (congrArg (fun current : data.incidence.MaximalOvSegment =>
      (reduction.segmentPieceEquiv current).1.particle) represented)

end AssociatedTopologicalReduction
end
end Boltzmann.Molecule
