module

public import Boltzmann.Molecule.UnionScheduleCoordinates
public import Boltzmann.Molecule.ActualMaskHistoryPacking

/-!
# The original union source in its actual decoded coordinates


The SAME original union-vector blocks, ALL original fixed phases and ALL
signed atom clocks map to native bottom times union-complement volume.
This is the composition of the proved original retained-basis transport
with the identity on clocks and literal product reassociation, coefficient
one. It is not a conditional law at a separately fixed bottom tuple.

The schedule chart reads precisely the unconsumed original Atom/Bool
phases and their unchanged signed clocks. A finite packing identity turns
these coordinates into the existing compressed prefix of the original
history. The union source's proved decode-after-compress recovery then
gives complete decoded-history and all-edge/time recovery on ONE own-block
AE set, simultaneously for EVERY original fixed tuple and clock tuple.

No contact, strictness, epsilon, diagonal, readback or source-map premise
is supplied by the caller. The two masks belong to the two ORIGINAL
selections; they are not replaced by the mask of their union. Shared
affected classes have one root, and untouched, fixed and isolated empty
coordinates are retained. No radial substitution, Jacobian, profile limit
or equality with a nested cut source is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionDecodedSource

open Classical MeasureTheory
open OriginalUnionClassMeasure OriginalUnionStarSource
open UnionComplementVectorCoordinates UnionScheduleCoordinates
open ActualUnionSourcePrefixRecovery ActualMaskPrefixCoordinates ActualMaskHistoryPacking
open ConsumedBranchLocalCompression MaskedOverlapLocalDisintegration

noncomputable section

variable {M : RawIncidence}

/-- The original source reader with every signed clock, reassociated into
the literal bottom and union-complement coordinates. -/
def originalHybridCoordinates (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ)
    (input : (UnionPhaseBlocks hpath first second d ×
      Definition73FixedPhaseConfiguration d M) × Definition73RealAtomTimes M) :
    Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d :=
  let coordinates := originalCoordinates hpath presentations first second d input.1
  (coordinates.1, (coordinates.2, input.2))

/-- Scalar-one native transport with ALL fixed phases and clocks integrated
jointly. The source is the genuine original union-chain product. -/
theorem measurePreserving_originalHybridCoordinates
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (originalHybridCoordinates hpath presentations first second d)
      (((blockMeasure hpath first second hacyclic d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M))).prod
          (volume : Measure (Definition73RealAtomTimes M)))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (volume : Measure (UnionResidual hpath presentations first second d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure
      (UnionUntouchedStar hpath first second → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (chainProduct hpath first second hacyclic d) := by
    unfold chainProduct
    infer_instance
  letI : SigmaFinite (blockMeasure hpath first second hacyclic d) := by
    unfold blockMeasure
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73RealAtomTimes M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure
      (ComplementVectorCoordinate hpath presentations first second → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have vectorClock :=
    (measurePreserving_originalCoordinates hpath hacyclic presentations first second d).prod
      (MeasurePreserving.id (volume : Measure (Definition73RealAtomTimes M)))
  have law := (measurePreserving_prodAssoc
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
    (volume : Measure (ComplementVectorCoordinate hpath presentations first second → PhasePoint d))
    (volume : Measure (Definition73RealAtomTimes M))).comp vectorClock
  change MeasurePreserving (originalHybridCoordinates hpath presentations first second d) _ _ at law
  exact law

private theorem packed_compression
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (masks : Fin M.atomCount → Finset Bool) (d count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    prefixMeasurableEquiv schedule hpath presentations masks d count bound
      (history.1, fun index =>
        compressOutput (masks (Fin.castLE bound index)) (history.2 index)) =
      compressPrefix schedule hpath presentations masks count bound history := by
  revert bound
  induction count with
  | zero =>
      intro bound
      rfl
  | succ count ih =>
      intro bound
      apply Prod.ext
      · exact ih (definition73GrowingHistoryTruncation (Nat.le_succ count) history)
          (Nat.le_trans (Nat.le_succ count) bound)
      · rfl

private theorem scheduled_coordinates_eq_projection
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ)
    (input : (UnionPhaseBlocks hpath first second d ×
      Definition73FixedPhaseConfiguration d M) × Definition73RealAtomTimes M) :
    let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
      (allEdgeReader hpath first second d input.1.2 input.1.1, input.2)
    let coordinates := originalHybridCoordinates hpath presentations first second d input
    (coordinates.1,
      scheduleMeasurableEquiv schedule hpath presentations first second d coordinates.2) =
      projectHistory schedule
        (unionBranchesAtIndex schedule hpath presentations first second) history := by
  dsimp only
  apply Prod.ext
  · funext bottom
    rfl
  · funext index
    apply Prod.ext
    · funext branch
      rcases branch with ⟨branch, remaining⟩
      cases branch <;> rfl
    · rfl

/-- Complete decoded-history AND all-edge/time readback on one full-measure
set of the OWN original union blocks, before all fixed and clock choices. -/
theorem ae_originalUnionBlock_decodedHistory
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    ∀ᵐ block ∂blockMeasure hpath first second hacyclic d,
      ∀ fixed : Definition73FixedPhaseConfiguration d M, ∀ times : Definition73RealAtomTimes M,
        let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
          (allEdgeReader hpath first second d fixed block, times)
        let coordinates := originalHybridCoordinates hpath presentations first second d
          ((block, fixed), times)
        let decoded := decodedHistory schedule hpath presentations
          (unionBranchesAtIndex schedule hpath presentations first second) coordinates.1
          (scheduleMeasurableEquiv schedule hpath presentations first second d coordinates.2)
        decoded = history ∧
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm decoded =
            (allEdgeReader hpath first second d fixed block, times) := by
  filter_upwards [ae_decode_compress_original_history schedule hpath hacyclic presentations
    first second d] with block recovered
  intro fixed times
  let masks := unionBranchesAtIndex schedule hpath presentations first second
  let state : Definition73AllEdgeRealAssociatedVariables d M :=
    (allEdgeReader hpath first second d fixed block, times)
  let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations state
  let coordinates := originalHybridCoordinates hpath presentations first second d
    ((block, fixed), times)
  let decoded := decodedHistory schedule hpath presentations masks coordinates.1
    (scheduleMeasurableEquiv schedule hpath presentations first second d coordinates.2)
  have projected : (coordinates.1,
      scheduleMeasurableEquiv schedule hpath presentations first second d coordinates.2) =
      projectHistory schedule masks history :=
    scheduled_coordinates_eq_projection schedule hpath presentations first second d
      ((block, fixed), times)
  have packed := packed_compression schedule hpath presentations masks d M.atomCount
    (Nat.le_refl _) (schedule.definition73GrowingHistoryTerminalMeasurableEquiv history)
  change prefixMeasurableEquiv schedule hpath presentations masks d M.atomCount
      (Nat.le_refl _) (projectHistory schedule masks history) =
    compressPrefix schedule hpath presentations masks M.atomCount (Nat.le_refl _)
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv history) at packed
  have prefixRecovered : decodeCompressedPrefix schedule hpath presentations masks
      M.atomCount (Nat.le_refl _)
      (compressPrefix schedule hpath presentations masks M.atomCount (Nat.le_refl _)
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv history)) =
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv history := recovered fixed times
  have historyEq : decoded = history := by
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodeCompressedPrefix schedule hpath presentations masks M.atomCount (Nat.le_refl _)
        (prefixMeasurableEquiv schedule hpath presentations masks d M.atomCount (Nat.le_refl _)
          (coordinates.1,
            scheduleMeasurableEquiv schedule hpath presentations first second d coordinates.2))) =
      history
    have packedProjected := congrArg
      (prefixMeasurableEquiv schedule hpath presentations masks d M.atomCount (Nat.le_refl _))
      projected
    have decodedPrefix := congrArg
      (decodeCompressedPrefix schedule hpath presentations masks M.atomCount (Nat.le_refl _))
      (packedProjected.trans packed)
    exact (congrArg schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodedPrefix.trans prefixRecovered)).trans
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm_apply_apply history)
  change decoded = history ∧
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm decoded = state
  refine ⟨historyEq, ?_⟩
  rw [historyEq]
  exact (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm_apply_apply state

end

end Boltzmann.Molecule.ActualUnionDecodedSource
