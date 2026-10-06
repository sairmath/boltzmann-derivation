module

public import Boltzmann.HardSphere.GeneralProjectedPrescribedWordRestriction
public import Boltzmann.HardSphere.CanonicalPositiveBandPieceDescriptors
public import Boltzmann.HardSphere.GeneralProjectedWordTimeCells
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.TrajectoryPieceEmbedding
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# The exact actual positive-band reduction piece square

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8 and
3.15--3.17 with the complete Footnote 6, Definition 5.14 and
Definition 7.3 / Remark 7.4.

The independently constructed local and ambient positive-band reductions
assign exactly corresponding global maximal pieces through the SAME full
prescribed-word restriction. This is equality of the existing assigned
pieces, not a fresh piece equivalence or a supplied compatibility premise.
Their particles are the literal embedded physical particles; their complete
time carriers agree, including the unbounded final piece and isolated lines.

Both reduced paths are the literal incoming-history free continuations.
Projection commutes with this continuation coordinatewise. Original future
trajectories are not identified, and the positive-band restriction is kept.
No original O-containing molecule/word identification, independent local
oracle acceptance, first-band repair or operator identity follows here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private theorem cSegmentTimeCell_eq_edgeCell
    {incidence : RawIncidence} (onlyC : incidence.IsCMolecule)
    (times : Definition73RealAtomTimes incidence)
    (segment : incidence.MaximalOvSegment) (edge : incidence.Edge)
    (member : edge ∈ segment.1) :
    definition73OvSegmentTimeCell times segment = definition73EdgeTimeCell times edge := by
  ext query
  change (∃ other ∈ segment.1, query ∈ definition73EdgeTimeCell times other) ↔
    query ∈ definition73EdgeTimeCell times edge
  constructor
  · rintro ⟨other, otherMember, cell⟩
    have equal : other = edge := (onlyC.sameMaximalOvSegment_iff_eq other edge).mp
      (incidence.sameMaximalOvSegment_of_mem_maximalOvSegment segment otherMember member)
    exact equal ▸ cell
  · intro cell
    exact ⟨edge, member, cell⟩

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (prescribedEll : ℕ) (prescribedEllPositive : 1 ≤ prescribedEll)
    (layerWidth : PositiveLayerWidth)
    (band : InPrescribedLayerBand prescribedEll layerWidth.1 query)

local notation "LocalCertificate" => definition514GeneralPrescriptionProjectedDynamicsCertificate
  M Hprev context ambientLabels z0 certificate part componentLabels
local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "AmbientWord" => regular.strictPastCollisionOrderedPairs
local notation "LocalIncidence" => physicalCollisionWordRawIncidence LocalWord
local notation "AmbientIncidence" => physicalCollisionWordRawIncidence AmbientWord
local notation "Embedding" => definition514ComponentIndexEmbedding M Hprev ambientLabels
  part componentLabels
local notation "EdgeEquiv" => definition514GeneralProjectedComponentWordEdgeEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "Restriction" => definition514GeneralProjectedPrescribedWordRestriction M Hprev
  context ambientLabels z0 certificate part componentLabels regular prescribedEll
  prescribedEllPositive layerWidth band
local notation "AmbientContinuation" => historyFreeContinuation
  (restrictTrajectory certificate.trajectory query)
local notation "AmbientReduction" => ModifiedDynamicsCertificate.strictPastCollisionWordPositiveBandReduction
  certificate regular prescribedEll prescribedEllPositive layerWidth band
local notation "LocalReduction" => ModifiedDynamicsCertificate.strictPastCollisionWordPositiveBandReduction
  LocalCertificate Projected prescribedEll prescribedEllPositive layerWidth band

/-- Projecting the piece assigned by the EXISTING local positive-band
reduction gives exactly the piece assigned by the EXISTING ambient reduction
to the SAME decoded maximal segment. The full global carrier is preserved. -/
theorem definition514GeneralProjectedPositiveBandReduction_piece
    (segment : (LocalIncidence).MaximalOvSegment) :
    (maximalTrajectoryLinearPieceEquivOfEmbedding AmbientContinuation Embedding query
      ((LocalReduction).segmentPieceEquiv segment)).1 =
      (AmbientReduction).segmentPieceEquiv
        (((Restriction).cSkeletonEdgeEquivSelectedSource segment).1) := by
  obtain ⟨edge, member⟩ := segment.nonempty
  let sourceSegment := ((Restriction).cSkeletonEdgeEquivSelectedSource segment).1
  have segmentMap : sourceSegment =
      (AmbientIncidence).maximalOvSegmentOf ((EdgeEquiv) edge).1 :=
    ((Restriction).cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
      segment member).trans
        (congrArg (AmbientIncidence).maximalOvSegmentOf
          (definition514GeneralProjectedPrescribedWordRestriction_edge M Hprev context
            ambientLabels z0 certificate part componentLabels regular prescribedEll
            prescribedEllPositive layerWidth band edge))
  have sourceMember : ((EdgeEquiv) edge).1 ∈ sourceSegment.1 := by
    rw [segmentMap]
    exact (AmbientIncidence).mem_maximalOvSegmentOf ((EdgeEquiv) edge).1
  apply Subtype.ext
  apply TrajectoryLinearPiece.ext
  · change (Embedding) (((LocalReduction).segmentPieceEquiv segment).1.particle) =
      ((AmbientReduction).segmentPieceEquiv sourceSegment).1.particle
    exact (congrArg Embedding
      ((LocalCertificate).strictPastCollisionWordPositiveBandReduction_segmentPiece_particle
        Projected prescribedEll prescribedEllPositive layerWidth band segment edge member)).trans
      ((definition514GeneralProjectedComponentWordEdgeEquiv_line M Hprev context
        ambientLabels z0 certificate part componentLabels regular edge).symm.trans
          (certificate.strictPastCollisionWordPositiveBandReduction_segmentPiece_particle
            regular prescribedEll prescribedEllPositive layerWidth band sourceSegment
              ((EdgeEquiv) edge).1 sourceMember).symm)
  · change ((LocalReduction).segmentPieceEquiv segment).1.times =
      ((AmbientReduction).segmentPieceEquiv sourceSegment).1.times
    exact ((LocalCertificate).strictPastCollisionWordPositiveBandReduction_segmentPiece_times
      Projected prescribedEll prescribedEllPositive layerWidth band segment).trans
      ((cSegmentTimeCell_eq_edgeCell (physicalCollisionWordRawIncidence_isCMolecule LocalWord)
        (fun atom => ((Projected).strictPastCollisionWordAtomTime atom : ℝ))
          segment edge member).trans
        ((definition514GeneralProjectedComponentWordEdgeEquiv_timeCell M Hprev context
          ambientLabels z0 certificate part componentLabels regular edge).symm.trans
          ((cSegmentTimeCell_eq_edgeCell
            (physicalCollisionWordRawIncidence_isCMolecule AmbientWord)
            (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ))
            sourceSegment ((EdgeEquiv) edge).1 sourceMember).symm.trans
            (certificate.strictPastCollisionWordPositiveBandReduction_segmentPiece_times
              regular prescribedEll prescribedEllPositive layerWidth band sourceSegment).symm)))

end

end Boltzmann.HardSphere
