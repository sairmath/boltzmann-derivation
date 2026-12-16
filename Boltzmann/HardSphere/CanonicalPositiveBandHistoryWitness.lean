module

public import Boltzmann.HardSphere.CanonicalPositiveBandPrescribedReduction
public import Boltzmann.Molecule.PrescribedReductionLineParticleEquiv
public import Boltzmann.HardSphere.Definition43FreeContinuationWordGate

/-!
# Constructed history witnesses throughout the literal positive terminal bands

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17 with COMPLETE Footnote 6, and Definition 4.3, printed
pages 27--30 and 35. The actual clipped positive-band molecule and
its proved prescribed reduction give an EXISTING semantic witness
at every supplied positive band ell*tau <= query <= (ell+1)*tau.

No grid equality is needed. The final layer ends at the actual query,
with the original physical width unchanged. The line/particle labeling
is induced by the actual prescribed reduction, and agreement with every
represented segment is proved using its genuine first edge. The witness
uses the literal incoming-history continuation, which reproduces the
entire closed history even when the original trajectory collides at query.

The existing Definition-4.3 gate is then read on the SAME physical
chronological word, preserving both size readings and integer Gamma-1.
This constructs a witness; it does not identify an arbitrary selected
oracle, repair the zero-layer first band, prove uniqueness of molecule
data, or establish flow measurability or a numbered paper proposition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (band : InPrescribedLayerBand ell tau.1 query)

/-- The actual positive view has the original clipped molecule and the
physical line labeling induced by its genuine prescribed reduction. -/
def strictPastCollisionWordPositiveBandView : Definition43PositiveCMoleculePrefixView N where
  data := regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau
  wellFormed := regular.strictPastCollisionWordPrescribedMoleculeData_wellFormed
    ell ellPositive tau
  isCMolecule := physicalCollisionWordRawIncidence_isCMolecule
    regular.strictPastCollisionOrderedPairs
  particleLabelEquiv := (certificate.strictPastCollisionWordPositiveBandReduction
    regular ell ellPositive tau band).lineParticleEquiv

/-- Physical label agreement is derived from the represented first edge,
not supplied as an independent reduction-alignment hypothesis. -/
theorem strictPastCollisionWordPositiveBandReduction_particleLabels :
    Definition43PositiveParticleLabelAgreement
      (certificate.strictPastCollisionWordPositiveBandView regular ell ellPositive tau band)
      (certificate.strictPastCollisionWordPositiveBandReduction regular ell ellPositive tau band) := by
  let data := regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau
  let reduction := certificate.strictPastCollisionWordPositiveBandReduction
    regular ell ellPositive tau band
  intro segment
  let edge := (data.incidence.orientedCSkeletonEdge
    (regular.strictPastCollisionWordPrescribedMoleculeData_wellFormed
      ell ellPositive tau).linePathWellFormed segment).firstEdge
  have member : edge ∈ segment.1 := data.incidence.firstEdge_mem_segment
    (regular.strictPastCollisionWordPrescribedMoleculeData_wellFormed
      ell ellPositive tau).linePathWellFormed segment
  have represented : data.incidence.maximalOvSegmentOf edge = segment :=
    (data.incidence.existsUnique_maximalOvSegment edge).unique
      (data.incidence.mem_maximalOvSegmentOf edge) member
  change reduction.lineParticleEquiv (data.incidence.lineOfEdge edge) =
    (reduction.segmentPieceEquiv segment).1.particle
  exact (reduction.segmentPiece_particle_eq_lineParticle edge).symm.trans
    (congrArg (fun current : data.incidence.MaximalOvSegment =>
      (reduction.segmentPieceEquiv current).1.particle) represented)

/-- A genuine semantic witness at the exact query throughout every
positive printed band. An original terminal collision is still allowed. -/
def strictPastCollisionWordPositiveBandHistoryWitness :
    Definition43HistoryReductionWitness (tau := tau.1) (certificate.history query)
      (.positiveLayers (certificate.strictPastCollisionWordPositiveBandView
        regular ell ellPositive tau band)) :=
  .positiveLayers
    (certificate.strictPastCollisionWordPositiveBandView regular ell ellPositive tau band)
    (historyFreeContinuation (restrictTrajectory certificate.trajectory query))
    (certificate.historyFreeContinuationCutoff regular).admissible
    (restrictTrajectory_historyFreeContinuation (restrictTrajectory certificate.trajectory query))
    (certificate.strictPastCollisionWordPositiveBandReduction regular ell ellPositive tau band)
    (certificate.strictPastCollisionWordPositiveBandReduction_particleLabels
      regular ell ellPositive tau band)

/-- The constructed witness's cluster gate is the original gate on the
SAME physical word; both size readings and integer recollision thresholds
are retained without a grid or supplied-witness premise. -/
theorem definition43OrderedClusterGate_strictPastCollisionWordPositiveBandView_iff
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    let graph := orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs
    let size : graph.Component → ℕ := fun component =>
      match reading with
      | .printedAtomCount => Fintype.card (graph.ComponentEdge component)
      | .particleLineCount => Fintype.card (graph.ComponentVertex component)
    Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers (certificate.strictPastCollisionWordPositiveBandView
          regular ell ellPositive tau band)) first second ↔
      (graph.componentOf first = graph.componentOf second ∧
        (graph.componentSubgraph (graph.componentOf first)).circuitRank ≤ (Gamma : ℤ) - 1) ∨
      (graph.componentOf first ≠ graph.componentOf second ∧
        size (graph.componentOf first) + size (graph.componentOf second) ≤ Lambda ∧
        (graph.componentSubgraph (graph.componentOf first)).circuitRank +
          (graph.componentSubgraph (graph.componentOf second)).circuitRank ≤ (Gamma : ℤ)) := by
  have result := definition43OrderedClusterGate_positive_freeContinuation_iff_canonicalWordGraph
    (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
    certificate regular.strictPastCollisionWordLineLabeling regular
    (certificate.strictPastCollisionWordPositiveBandView regular ell ellPositive tau band)
    (certificate.strictPastCollisionWordPositiveBandReduction regular ell ellPositive tau band)
    (certificate.strictPastCollisionWordPositiveBandReduction_particleLabels
      regular ell ellPositive tau band) reading Lambda Gamma first second
  rw [regular.strictPastCanonicalCollisionPhysicalWord_eq_orderedPairs
    (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
    regular.strictPastCollisionWordLineLabeling] at result
  exact result

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
