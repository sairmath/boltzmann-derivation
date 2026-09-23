import Boltzmann.HardSphere.CanonicalCollisionWordOriginalReduction
import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv
import Boltzmann.HardSphere.TruncatedDynamics

/-!
# A constructed prescribed source on the ORIGINAL canonical trajectory

Source: Definitions 3.8 and 4.3, with the original closed-horizon conventions.
At a positive grid query without a terminal collision, the existing actual
canonical-word original reduction supplies all prescribed fields. The view
inherits physical labels from THAT original reduction's segment equivalence.
The final source trajectory is the original certificate trajectory, not its
incoming history-free continuation. Atom clocks and all edge forms remain
those of the canonical actual collision word, including spectator lines.

Regularity, the positive grid equality and terminal noncollision remain
pointwise qualifiers. No AE statement is specialized, no reduction or label
agreement is assumed, and no nongrid or terminal-collision extension is made.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem originalGrid_prescribedLayerTimeWindow
    {data : MoleculeData} (firstLayer : data.layers.bounds.ellLo = 1)
    (tau : ℝ≥0) (layer : AtomLayer data.layers.bounds) :
    prescribedLayerTimeWindow data tau (associatedTransportTime data tau) layer =
      layerTimeWindow tau layer := by
  rw [associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one firstLayer]
  by_cases earlier : layer.1 < data.layers.bounds.ellHi
  · simp only [prescribedLayerTimeWindow, earlier, if_pos]
  · have last : layer.1 = data.layers.bounds.ellHi :=
      le_antisymm (AtomLayer.le_upper layer) (le_of_not_gt earlier)
    simp only [prescribedLayerTimeWindow, layerTimeWindow, reductionHorizon, last, ite_self]

private def originalGridPrescribedReduction
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {trajectory : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon trajectory tau)
    (firstLayer : data.layers.bounds.ellLo = 1)
    (terminal : ℝ≥0) (horizon : associatedTransportTime data tau = terminal) :
    PrescribedTopologicalReduction data epsilon trajectory tau terminal := by
  subst terminal
  refine
    { dimension_at_least_two := reduction.dimension_at_least_two
      firstLayer_eq_one := firstLayer
      epsilon_pos := reduction.epsilon_pos
      tau_pos := reduction.tau_pos
      terminal_in_band := ?_
      moleculeWellFormed := reduction.moleculeWellFormed
      trajectoryAdmissible := reduction.trajectoryAdmissible
      segmentPieceEquiv := reduction.segmentPieceEquiv
      events := {
        eventTime := reduction.events.eventTime
        collisionEquiv := reduction.events.collisionEquiv
        overlapEmbedding := reduction.events.overlapEmbedding
        collision_time := reduction.events.collision_time
        overlap_time := reduction.events.overlap_time }
      collision_incidence := reduction.collision_incidence
      overlap_incidence := reduction.overlap_incidence
      parent_time_order := reduction.parent_time_order
      sameLine_sameParticle := reduction.sameLine_sameParticle
      layer_time := ?_ }
  · unfold InPrescribedTerminalBand InPrescribedLayerBand
    rw [associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one firstLayer]
    change (data.layers.bounds.ellHi : ℝ≥0) * tau ≤
        (data.layers.bounds.ellHi : ℝ≥0) * tau ∧
      (data.layers.bounds.ellHi : ℝ≥0) * tau ≤
        ((data.layers.bounds.ellHi + 1 : ℕ) : ℝ≥0) * tau
    refine ⟨le_rfl, mul_le_mul_of_nonneg_right ?_ (show 0 ≤ tau from bot_le)⟩
    exact_mod_cast Nat.le_succ data.layers.bounds.ellHi
  · intro atom
    rw [originalGrid_prescribedLayerTimeWindow firstLayer]
    rw [← associatedLayerTimeWindow_eq_layerTimeWindow_of_ellLo_eq_one firstLayer]
    exact reduction.layer_time atom

private theorem originalGridPrescribedReduction_particle
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {trajectory : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon trajectory tau)
    (firstLayer : data.layers.bounds.ellLo = 1)
    (terminal : ℝ≥0) (horizon : associatedTransportTime data tau = terminal)
    (segment : data.incidence.MaximalOvSegment) :
    ((originalGridPrescribedReduction reduction firstLayer terminal horizon).segmentPieceEquiv
      segment).1.particle = (reduction.segmentPieceEquiv segment).1.particle := by
  subst terminal
  rfl

private theorem originalGridPrescribedReduction_eventTime
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {trajectory : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon trajectory tau)
    (firstLayer : data.layers.bounds.ellLo = 1)
    (terminal : ℝ≥0) (horizon : associatedTransportTime data tau = terminal)
    (atom : data.incidence.Atom) :
    (originalGridPrescribedReduction reduction firstLayer terminal horizon).events.eventTime atom =
      reduction.events.eventTime atom := by
  subst terminal
  rfl

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryAtGrid : query = (ell : ℝ≥0) * tau.1)
  (noTerminalCollision : ¬ HardSphere.CollisionAt epsilon certificate.trajectory query)

/-- The actual original-word view with the SAME original reduction's physical labels. -/
def section15CanonicalOriginalView : Definition43PositiveCMoleculePrefixView N where
  data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryAtGrid.le
  wellFormed := regular.strictPastCollisionWordMoleculeData_wellFormed
    ell ellPositive tau queryAtGrid.le
  isCMolecule := physicalCollisionWordRawIncidence_isCMolecule regular.strictPastCollisionOrderedPairs
  particleLabelEquiv := (certificate.strictPastCollisionWordOriginalReduction
    regular ell ellPositive tau queryAtGrid noTerminalCollision).lineParticleEquiv

/-- Every prescribed field is constructed on the ORIGINAL certificate trajectory. -/
def section15CanonicalOriginalReduction :
    PrescribedTopologicalReduction
      (certificate.section15CanonicalOriginalView regular ell ellPositive tau queryAtGrid
        noTerminalCollision).data epsilon certificate.trajectory tau.1 query :=
  originalGridPrescribedReduction
    (certificate.strictPastCollisionWordOriginalReduction regular ell ellPositive tau
      queryAtGrid noTerminalCollision) (by rfl) query
    ((regular.strictPastCollisionWordMoleculeData_associatedTransportTime
      ell ellPositive tau queryAtGrid.le).trans queryAtGrid.symm)

/-- The actual event clock is unchanged by the exact-grid field adapter. -/
theorem section15CanonicalOriginalReduction_eventTime
    (atom : (regular.strictPastCollisionWordMoleculeData
      ell ellPositive tau queryAtGrid.le).incidence.Atom) :
    (certificate.section15CanonicalOriginalReduction regular ell ellPositive tau queryAtGrid
      noTerminalCollision).events.eventTime atom = regular.strictPastCollisionWordAtomTime atom := by
  exact (originalGridPrescribedReduction_eventTime
    (certificate.strictPastCollisionWordOriginalReduction regular ell ellPositive tau
      queryAtGrid noTerminalCollision) (by rfl) query
    ((regular.strictPastCollisionWordMoleculeData_associatedTransportTime
      ell ellPositive tau queryAtGrid.le).trans queryAtGrid.symm) atom).trans
      (certificate.strictPastCollisionWordOriginalReduction_eventTime regular ell ellPositive tau
        queryAtGrid noTerminalCollision atom)

/-- Label agreement is proved from the SAME actual maximal-piece equivalence. -/
theorem section15CanonicalOriginalReduction_particleLabels :
    Definition43PositiveParticleLabelAgreement
      (certificate.section15CanonicalOriginalView regular ell ellPositive tau queryAtGrid
        noTerminalCollision)
      (certificate.section15CanonicalOriginalReduction regular ell ellPositive tau queryAtGrid
        noTerminalCollision) := by
  let data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryAtGrid.le
  let reduction := certificate.strictPastCollisionWordOriginalReduction
    regular ell ellPositive tau queryAtGrid noTerminalCollision
  intro segment
  let edge := (data.incidence.orientedCSkeletonEdge
    (regular.strictPastCollisionWordMoleculeData_wellFormed
      ell ellPositive tau queryAtGrid.le).linePathWellFormed segment).firstEdge
  have member : edge ∈ segment.1 := data.incidence.firstEdge_mem_segment
    (regular.strictPastCollisionWordMoleculeData_wellFormed
      ell ellPositive tau queryAtGrid.le).linePathWellFormed segment
  have represented : data.incidence.maximalOvSegmentOf edge = segment :=
    (data.incidence.existsUnique_maximalOvSegment edge).unique
      (data.incidence.mem_maximalOvSegmentOf edge) member
  change reduction.lineParticleEquiv (data.incidence.lineOfEdge edge) =
    ((certificate.section15CanonicalOriginalReduction regular ell ellPositive tau queryAtGrid
      noTerminalCollision).segmentPieceEquiv segment).1.particle
  exact (reduction.segmentPiece_particle_eq_lineParticle edge).symm.trans
    ((congrArg (fun current : data.incidence.MaximalOvSegment =>
      (reduction.segmentPieceEquiv current).1.particle) represented).trans
      (originalGridPrescribedReduction_particle reduction (by rfl) query
        ((regular.strictPastCollisionWordMoleculeData_associatedTransportTime
          ell ellPositive tau queryAtGrid.le).trans queryAtGrid.symm) segment).symm)

/-- The canonical collision-word source is full by its actual edge forms. -/
theorem section15CanonicalOriginalView_full :
    (certificate.section15CanonicalOriginalView regular ell ellPositive tau queryAtGrid
      noTerminalCollision).data.incidence.IsFull :=
  physicalCollisionWordRawIncidence_isFull regular.strictPastCollisionOrderedPairs

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
