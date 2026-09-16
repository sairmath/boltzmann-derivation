import Boltzmann.HardSphere.CanonicalCollisionWordClosedReduction
import Boltzmann.HardSphere.Definition43FreeContinuationWordGate
import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv

/-!
# A genuine prescribed history witness at an exact positive grid endpoint

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17 with the COMPLETE Footnote-6 paragraph, and Definition 4.3,
printed pages 27--30 and 35. At query = ell*tau, ell >= 1, the actual
canonical associated reduction has exactly the prescribed terminal
horizon. Its closed layer windows are precisely the old prescribed ones.
No terminal band is enlarged and no layer convention is changed.

The positive view's physical labels are the equivalence DERIVED from that
same reduction's genuine maximal pieces. Its label-agreement clause is
proved, not supplied. The resulting witness realizes the original closed
history through its actual incoming free continuation. The original
trajectory may collide at the query; that event is absent only from this
continuation, as required by its strict-past word.

Finally the EXISTING ordered gate is read on the SAME actual physical
collision word, with both size readings and integer Gamma-1 unchanged.
No arbitrary selected oracle is identified with this witness. There is
no first-band repair, nongrid witness, whole-molecule uniqueness, strict D,
source-measurability or almost-everywhere assertion.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

private theorem canonicalGrid_prescribedLayerTimeWindow
    {data : MoleculeData} (firstLayer : data.layers.bounds.ellLo = 1)
    (tau : ℝ≥0) (layer : AtomLayer data.layers.bounds) :
    prescribedLayerTimeWindow data tau (associatedTransportTime data tau) layer =
      layerTimeWindow tau layer := by
  rw [associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one firstLayer]
  by_cases earlier : layer.1 < data.layers.bounds.ellHi
  · simp only [prescribedLayerTimeWindow, earlier, if_pos]
  · have last : layer.1 = data.layers.bounds.ellHi :=
      le_antisymm (AtomLayer.le_upper layer) (le_of_not_gt earlier)
    simp only [prescribedLayerTimeWindow,
      layerTimeWindow, reductionHorizon, last, ite_self]

/-- Proof-local equality transport to the existing prescribed structure.
All event and piece carriers are retained before transporting the horizon. -/
private def canonicalGridPrescribedReduction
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
    rw [canonicalGrid_prescribedLayerTimeWindow firstLayer]
    rw [← associatedLayerTimeWindow_eq_layerTimeWindow_of_ellLo_eq_one firstLayer]
    exact reduction.layer_time atom

private theorem canonicalGridPrescribedReduction_particle
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {trajectory : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon trajectory tau)
    (firstLayer : data.layers.bounds.ellLo = 1)
    (terminal : ℝ≥0) (horizon : associatedTransportTime data tau = terminal)
    (segment : data.incidence.MaximalOvSegment) :
    ((canonicalGridPrescribedReduction reduction firstLayer terminal horizon).segmentPieceEquiv
      segment).1.particle = (reduction.segmentPieceEquiv segment).1.particle := by
  subst terminal
  rfl

private theorem canonicalGridPrescribedReduction_eventTime
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {trajectory : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon trajectory tau)
    (firstLayer : data.layers.bounds.ellLo = 1)
    (terminal : ℝ≥0) (horizon : associatedTransportTime data tau = terminal)
    (atom : data.incidence.Atom) :
    (canonicalGridPrescribedReduction reduction firstLayer terminal horizon).events.eventTime atom =
      reduction.events.eventTime atom := by
  subst terminal
  rfl

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryAtGrid : query = (ell : ℝ≥0) * tau.1)

/-- The actual positive view uses the SAME canonical molecule and the
physical labeling derived from its actual closed reduction, not an
externally supplied labeling or a chosen oracle. -/
def strictPastCollisionWordGridView : Definition43PositiveCMoleculePrefixView N where
  data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryAtGrid.le
  wellFormed := regular.strictPastCollisionWordMoleculeData_wellFormed
    ell ellPositive tau queryAtGrid.le
  isCMolecule := physicalCollisionWordRawIncidence_isCMolecule regular.strictPastCollisionOrderedPairs
  particleLabelEquiv := (certificate.strictPastCollisionWordClosedReduction
    regular ell ellPositive tau queryAtGrid.le).lineParticleEquiv

/-- At the exact grid endpoint, the SAME full associated reduction
supplies all original prescribed fields, including the closed terminal band. -/
def strictPastCollisionWordGridReduction :
    PrescribedTopologicalReduction
      (certificate.strictPastCollisionWordGridView regular ell ellPositive tau queryAtGrid).data
      epsilon (historyFreeContinuation (restrictTrajectory certificate.trajectory query))
      tau.1 query :=
  canonicalGridPrescribedReduction
    (certificate.strictPastCollisionWordClosedReduction
      regular ell ellPositive tau queryAtGrid.le) (by rfl) query
    ((regular.strictPastCollisionWordMoleculeData_associatedTransportTime
      ell ellPositive tau queryAtGrid.le).trans queryAtGrid.symm)

/-- Horizon transport preserves every original actual event clock. -/
theorem strictPastCollisionWordGridReduction_eventTime
    (atom : (regular.strictPastCollisionWordMoleculeData
      ell ellPositive tau queryAtGrid.le).incidence.Atom) :
    (certificate.strictPastCollisionWordGridReduction
      regular ell ellPositive tau queryAtGrid).events.eventTime atom =
        regular.strictPastCollisionWordAtomTime atom := by
  exact (canonicalGridPrescribedReduction_eventTime
    (certificate.strictPastCollisionWordClosedReduction
      regular ell ellPositive tau queryAtGrid.le) (by rfl) query
    ((regular.strictPastCollisionWordMoleculeData_associatedTransportTime
      ell ellPositive tau queryAtGrid.le).trans queryAtGrid.symm) atom).trans
      (certificate.strictPastCollisionWordClosedReduction_eventTime
        regular ell ellPositive tau queryAtGrid.le atom)

/-- The physical-label agreement in the EXISTING semantic witness is
derived from the actual segment equivalence and actual first-edge membership. -/
theorem strictPastCollisionWordGridReduction_particleLabels :
    Definition43PositiveParticleLabelAgreement
      (certificate.strictPastCollisionWordGridView regular ell ellPositive tau queryAtGrid)
      (certificate.strictPastCollisionWordGridReduction regular ell ellPositive tau queryAtGrid) := by
  let data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryAtGrid.le
  let reduction := certificate.strictPastCollisionWordClosedReduction
    regular ell ellPositive tau queryAtGrid.le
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
    ((certificate.strictPastCollisionWordGridReduction
      regular ell ellPositive tau queryAtGrid).segmentPieceEquiv segment).1.particle
  exact (reduction.segmentPiece_particle_eq_lineParticle edge).symm.trans
    ((congrArg (fun current : data.incidence.MaximalOvSegment =>
      (reduction.segmentPieceEquiv current).1.particle) represented).trans
      (canonicalGridPrescribedReduction_particle reduction (by rfl) query
        ((regular.strictPastCollisionWordMoleculeData_associatedTransportTime
          ell ellPositive tau queryAtGrid.le).trans queryAtGrid.symm) segment).symm)

/-- A genuine positive semantic witness of the actual CLOSED history at
an exact positive grid endpoint. A terminal event of the original trajectory
need not be excluded: the explicitly supplied extension is its incoming eta. -/
def strictPastCollisionWordGridHistoryWitness :
    Definition43HistoryReductionWitness (tau := tau.1) (certificate.history query)
      (.positiveLayers (certificate.strictPastCollisionWordGridView
        regular ell ellPositive tau queryAtGrid)) :=
  .positiveLayers
    (certificate.strictPastCollisionWordGridView regular ell ellPositive tau queryAtGrid)
    (historyFreeContinuation (restrictTrajectory certificate.trajectory query))
    (certificate.historyFreeContinuationCutoff regular).admissible
    (restrictTrajectory_historyFreeContinuation (restrictTrajectory certificate.trajectory query))
    (certificate.strictPastCollisionWordGridReduction regular ell ellPositive tau queryAtGrid)
    (certificate.strictPastCollisionWordGridReduction_particleLabels
      regular ell ellPositive tau queryAtGrid)

/-- The now-CONSTRUCTED grid witness has the original gate on the SAME
physical ordered collision word. Neither its reduction nor label agreement
is a hypothesis; both original size readings and integer thresholds remain. -/
theorem definition43OrderedClusterGate_strictPastCollisionWordGridView_iff
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    let graph := orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs
    let size : graph.Component → ℕ := fun component =>
      match reading with
      | .printedAtomCount => Fintype.card (graph.ComponentEdge component)
      | .particleLineCount => Fintype.card (graph.ComponentVertex component)
    Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers (certificate.strictPastCollisionWordGridView
          regular ell ellPositive tau queryAtGrid)) first second ↔
      (graph.componentOf first = graph.componentOf second ∧
        (graph.componentSubgraph (graph.componentOf first)).circuitRank ≤ (Gamma : ℤ) - 1) ∨
      (graph.componentOf first ≠ graph.componentOf second ∧
        size (graph.componentOf first) + size (graph.componentOf second) ≤ Lambda ∧
        (graph.componentSubgraph (graph.componentOf first)).circuitRank +
          (graph.componentSubgraph (graph.componentOf second)).circuitRank ≤ (Gamma : ℤ)) := by
  have result := definition43OrderedClusterGate_positive_freeContinuation_iff_canonicalWordGraph
    (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
    certificate regular.strictPastCollisionWordLineLabeling regular
    (certificate.strictPastCollisionWordGridView regular ell ellPositive tau queryAtGrid)
    (certificate.strictPastCollisionWordGridReduction regular ell ellPositive tau queryAtGrid)
    (certificate.strictPastCollisionWordGridReduction_particleLabels
      regular ell ellPositive tau queryAtGrid) reading Lambda Gamma first second
  rw [regular.strictPastCanonicalCollisionPhysicalWord_eq_orderedPairs
    (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
    regular.strictPastCollisionWordLineLabeling] at result
  exact result

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
