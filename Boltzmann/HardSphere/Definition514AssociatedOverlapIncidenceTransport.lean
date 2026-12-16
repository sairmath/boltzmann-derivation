module

public import Boltzmann.HardSphere.Definition514AssociatedEventOrderGluing

/-!
# General overlap-incidence transport for Definition 5.14

This file transports side-resolved overlap incidence from the genuine
labeled associated reductions of the canonical residual and single-root
components to the ambient trajectory.  The time, maximal-piece time carrier,
and unordered particle pair are transported literally through the proved
associated-horizon equality and the canonical particle embedding.

The construction retains arbitrary Definition-5.7 overlap atoms.  It does
not use a C-molecule specialization, an empty overlap carrier, or a
cardinality replacement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

/-! ## Horizon casts preserve every field used by overlap touching -/

@[simp]
theorem definition514OverlapOccurrenceHorizonCast_time
    {d n : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d n}
    {first second : ℝ≥0} (horizon_eq : first = second)
    (event : OverlapOccurrenceOn epsilon trajectory first) :
    (overlapOccurrenceHorizonCast horizon_eq event).time = event.time := by
  subst second
  rfl

@[simp]
theorem definition514OverlapOccurrenceHorizonCast_pair
    {d n : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d n}
    {first second : ℝ≥0} (horizon_eq : first = second)
    (event : OverlapOccurrenceOn epsilon trajectory first) :
    (overlapOccurrenceHorizonCast horizon_eq event).pair = event.pair := by
  subst second
  rfl

/-- A common horizon cast changes neither side approach nor pair membership,
so it preserves the full side-resolved overlap-touch predicate. -/
theorem definition514TouchesOverlapOnSide_horizonCast
    {d n : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d n}
    {first second : ℝ≥0} (horizon_eq : first = second)
    (piece : MaximalTrajectoryLinearPiece trajectory first)
    (event : OverlapOccurrenceOn epsilon trajectory first) (side : Side) :
    ((maximalPieceHorizonCast horizon_eq piece).1
      ).TouchesOverlapOnSide side
        (overlapOccurrenceHorizonCast horizon_eq event) ↔
      piece.1.TouchesOverlapOnSide side event := by
  subst second
  rfl

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-! ## Projected overlap touching at a common horizon -/

/-- At one common horizon, the dependent-sum piece and overlap-event maps
preserve side approach and map pair membership through the exact component
particle embedding. -/
theorem definition514ProjectedOverlapTouchFamily
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (part : Option (Definition514SingleRoot M Hprev))
    (piece : MaximalTrajectoryLinearPiece
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) horizon)
    (event : OverlapOccurrenceOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) horizon)
    (side : Side)
    (htouch : piece.1.TouchesOverlapOnSide side event) :
    (definition514ProjectedMaximalPieceFamilyEquiv M Hprev ambientLabels
      componentLabels trajectory horizon ⟨part, piece⟩).1
        |>.TouchesOverlapOnSide side
          (definition514ProjectedOverlapOccurrenceFamilyEmbedding M Hprev
            ambientLabels componentLabels trajectory horizon ⟨part, event⟩) := by
  constructor
  · change
      (definition514ProjectedMaximalPieceFamilyEquiv M Hprev ambientLabels
        componentLabels trajectory horizon ⟨part, piece⟩).1
          |>.ApproachesTimeFromSide side event.time
    cases side <;>
      simpa [TrajectoryLinearPiece.ApproachesTimeFromSide] using htouch.1
  · rw [definition514ProjectedMaximalPieceFamilyEquiv_apply_particle,
      definition514ProjectedOverlapOccurrenceFamilyEmbedding_pair]
    exact Sym2.mem_map.mpr ⟨piece.1.particle, htouch.2, rfl⟩

variable {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part))

/-- A local component overlap touch transports through the component horizon
cast and then through both ambient dependent-sum carrier maps. -/
theorem definition514ComponentOverlapTouch_glue
    (part : Option (Definition514SingleRoot M Hprev))
    (segment :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom)
    (side : Side)
    (htouch :
      ((componentReductions part).reduction.segmentPieceEquiv segment).1
        |>.TouchesOverlapOnSide side
          ((componentReductions part).reduction.events.overlapEmbedding atom)) :
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        (definition514ComponentMaximalSegmentFamilyEquiv M Hprev
          ⟨part, segment⟩)).1
      |>.TouchesOverlapOnSide side
        (definition514GlueLabeledAssociatedOverlapEmbedding M Hprev layerWidth
          ambientLabels componentLabels trajectory componentReductions
            (definition514ComponentOverlapAtomFamilyEquiv M Hprev
              ⟨part, atom⟩)) := by
  let horizon_eq :=
    (definition514Ambient_component_associatedTransportTime_eq M Hprev
      layerWidth.1 part).symm
  have hcast :=
    (definition514TouchesOverlapOnSide_horizonCast horizon_eq
      ((componentReductions part).reduction.segmentPieceEquiv segment)
      ((componentReductions part).reduction.events.overlapEmbedding atom)
      side).mpr htouch
  have hmapped := definition514ProjectedOverlapTouchFamily M Hprev
    ambientLabels componentLabels trajectory
      (associatedTransportTime M.1.data layerWidth.1) part
      (maximalPieceHorizonCast horizon_eq
        ((componentReductions part).reduction.segmentPieceEquiv segment))
      (overlapOccurrenceHorizonCast horizon_eq
        ((componentReductions part).reduction.events.overlapEmbedding atom))
      side hcast
  have heventEntry :
      definition514ComponentOverlapEventFamilyEmbedding M Hprev layerWidth
          ambientLabels componentLabels trajectory componentReductions
            ⟨part, atom⟩ =
        ⟨part, overlapOccurrenceHorizonCast horizon_eq
          ((componentReductions part).reduction.events.overlapEmbedding atom)⟩ :=
    rfl
  simpa only [definition514GlueLabeledAssociatedReductionSegmentPieceEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply,
    definition514GlueLabeledAssociatedOverlapEmbedding,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    heventEntry] using hmapped

/-! ## Exact reflection of source incidence to a component restriction -/

/-- An incidence between the selected-source image of a local maximal
segment and the selected-source image of a local atom reflects to the exact
local incidence.  The statement is kind-independent; it therefore applies
to O-atoms without an empty-carrier specialization. -/
theorem definition514ActualComponentRestriction_segment_incident_target
    (part : Option (Definition514SingleRoot M Hprev))
    (segment :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom)
    (side : Side)
    (hsource :
      ((definition514ActualComponentRestriction M Hprev part
        ).cSkeletonEdgeEquivSelectedSource segment).1.IncidentAtOnSide
          (definition514ComponentAtomEmbedding M Hprev part atom) side) :
    segment.IncidentAtOnSide atom side := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let retainedAtom := restriction.atomEquiv.symm atom
  rcases hsource with ⟨sourceEdge, hsourceEdge, hsourceIncidence⟩
  have hedgeSelected : sourceEdge ∈
      M.1.data.edgesInMoleculeComponents
        (definition514ActualComponentSet M Hprev part) :=
    restriction.edge_mem_of_mem_componentRestrictionCSkeletonEdge
      (restriction.cSkeletonEdgeEquivSelectedSource segment) hsourceEdge
  let retainedEdge : ComponentRestrictionEdge M.1.data
      (definition514ActualComponentSet M Hprev part) :=
    ⟨sourceEdge, hedgeSelected⟩
  let targetEdge := restriction.edgeEquiv retainedEdge
  have htargetIncidence :
      (definition514ComponentPart M Hprev part).data.incidence.EdgeAtAtomOnSide
        atom side targetEdge := by
    have hatomMap : restriction.atomEquiv retainedAtom = atom :=
      restriction.atomEquiv.apply_symm_apply atom
    have hsourceIncidence' : M.1.data.incidence.EdgeAtAtomOnSide
        retainedAtom.1 side retainedEdge.1 := by
      change M.1.data.incidence.EdgeAtAtomOnSide retainedAtom.1 side sourceEdge
      rw [definition514ActualComponentRestriction_atom_source M Hprev part
        atom]
      exact hsourceIncidence
    simpa [hatomMap, targetEdge] using
      (restriction.edgeAtAtomOnSide_iff retainedAtom side retainedEdge).mpr
        hsourceIncidence'
  have htargetEdge : targetEdge ∈ segment.1 := by
    let targetRepresentative := Classical.choose segment.nonempty
    have htargetRepresentative : targetRepresentative ∈ segment.1 :=
      Classical.choose_spec segment.nonempty
    have hsegment : segment =
        ((definition514ComponentPart M Hprev part).data.incidence
          ).maximalOvSegmentOf targetRepresentative := by
      exact
        ((definition514ComponentPart M Hprev part).data.incidence
          ).eq_maximalOvSegmentOf_of_mem segment htargetRepresentative
    have hsourceRepresentative :
        (restriction.edgeEquiv.symm targetRepresentative).1 ∈
          (restriction.cSkeletonEdgeEquivSelectedSource segment).1.1 := by
      rw [hsegment,
        restriction.cSkeletonEdgeEquivSelectedSource_maximalOvSegmentOf]
      exact M.1.data.incidence.mem_maximalOvSegmentOf _
    have hsameSource : M.1.data.incidence.SameMaximalOvSegment
        (restriction.edgeEquiv.symm targetRepresentative).1 sourceEdge :=
      M.1.data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
        (restriction.cSkeletonEdgeEquivSelectedSource segment).1
          hsourceRepresentative hsourceEdge
    have hsameTarget := restriction.sameMaximalOvSegment_map
      (restriction.edgeEquiv.symm targetRepresentative).2 hedgeSelected
        hsameSource
    have hsameTarget' :
        ((definition514ComponentPart M Hprev part).data.incidence
          ).SameMaximalOvSegment targetRepresentative targetEdge := by
      simpa [targetEdge] using hsameTarget
    rw [hsegment]
    change targetEdge ∈
      ((definition514ComponentPart M Hprev part).data.incidence
        ).maximalOvSegmentEdges targetRepresentative
    rw [((definition514ComponentPart M Hprev part).data.incidence
      ).mem_maximalOvSegmentEdges]
    exact hsameTarget'
  exact ⟨targetEdge, htargetEdge, htargetIncidence⟩

/-! ## The incident atom and segment have one canonical component tag -/

/-- An incident glued maximal segment and glued O-atom necessarily carry the
same residual/single-root tag.  This follows from actual complete-component
membership of the incident source edge, not from a cardinality argument. -/
theorem definition514OverlapAtomSegmentPart_eq_of_incidence
    (atomEntry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom)
    (segmentEntry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (side : Side)
    (hincidence :
      (definition514ComponentMaximalSegmentFamilyEquiv M Hprev segmentEntry
        ).IncidentAtOnSide
          (definition514ComponentOverlapAtomFamilyEquiv M Hprev atomEntry).1
          side) :
    segmentEntry.1 = atomEntry.1 := by
  rcases hincidence with ⟨edge, hedge, hedgeAt⟩
  let restriction := definition514ActualComponentRestriction M Hprev
    segmentEntry.1
  have hedgeSource : edge ∈
      (restriction.cSkeletonEdgeEquivSelectedSource segmentEntry.2).1.1 := by
    simpa only [restriction,
      definition514ComponentMaximalSegmentFamilyEquiv_apply] using hedge
  have hedgeSelected : edge ∈
      M.1.data.edgesInMoleculeComponents
        (definition514ActualComponentSet M Hprev segmentEntry.1) :=
    restriction.edge_mem_of_mem_componentRestrictionCSkeletonEdge
      (restriction.cSkeletonEdgeEquivSelectedSource segmentEntry.2) hedgeSource
  have hsegmentOwner :
      definition514AmbientAtomOwnerComponent M
          (definition514ComponentOverlapAtomFamilyEquiv M Hprev atomEntry).1 ∈
        definition514ActualComponentSet M Hprev segmentEntry.1 := by
    have hedgeComponent : M.1.data.incidence.moleculeComponentOfEdge edge ∈
        definition514ActualComponentSet M Hprev segmentEntry.1 :=
      (M.1.data.mem_edgesInMoleculeComponents_iff
        (definition514ActualComponentSet M Hprev segmentEntry.1) edge).mp
          hedgeSelected
    change M.1.data.incidence.moleculeComponentOfAtom
        M.1.wellFormed.atomsHaveTwoBottomPorts
          (definition514ComponentOverlapAtomFamilyEquiv M Hprev atomEntry).1 ∈
      definition514ActualComponentSet M Hprev segmentEntry.1
    rw [← M.1.data.incidence
      |>.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        M.1.wellFormed.atomsHaveTwoBottomPorts
        (definition514ComponentOverlapAtomFamilyEquiv M Hprev atomEntry).1 side
        edge hedgeAt]
    exact hedgeComponent
  have hatomOwner :
      definition514AmbientAtomOwnerComponent M
          (definition514ComponentOverlapAtomFamilyEquiv M Hprev atomEntry).1 ∈
        definition514ActualComponentSet M Hprev atomEntry.1 := by
    simpa only [definition514ComponentOverlapAtomFamilyEquiv_apply_val,
      definition514ComponentAtomFamilyEquiv_apply] using
        (definition514ComponentAtomEmbedding_owner_mem M Hprev atomEntry.1
          atomEntry.2.1)
  exact definition514ActualComponentSet_owner_unique M Hprev hsegmentOwner
    hatomOwner

/-! ## Assembly of the ambient overlap-incidence field -/

/-- Overlap incidence for source carriers presented through the exact atom
and maximal-segment dependent-sum equivalences.  Incidence itself forces the
two tags to agree; the local reduction then supplies the physical touch. -/
theorem definition514ComponentOverlapIncidence_glue
    (atomEntry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom)
    (segmentEntry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (side : Side)
    (hincidence :
      (definition514ComponentMaximalSegmentFamilyEquiv M Hprev segmentEntry
        ).IncidentAtOnSide
          (definition514ComponentOverlapAtomFamilyEquiv M Hprev atomEntry).1
          side) :
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        (definition514ComponentMaximalSegmentFamilyEquiv M Hprev segmentEntry)
      ).1.TouchesOverlapOnSide side
        (definition514GlueLabeledAssociatedOverlapEmbedding M Hprev layerWidth
          ambientLabels componentLabels trajectory componentReductions
            (definition514ComponentOverlapAtomFamilyEquiv M Hprev atomEntry)) := by
  rcases atomEntry with ⟨atomPart, atom⟩
  rcases segmentEntry with ⟨segmentPart, segment⟩
  have hparts : segmentPart = atomPart :=
    definition514OverlapAtomSegmentPart_eq_of_incidence M Hprev
      ⟨atomPart, atom⟩ ⟨segmentPart, segment⟩ side hincidence
  subst segmentPart
  have hsource :
      ((definition514ActualComponentRestriction M Hprev atomPart
        ).cSkeletonEdgeEquivSelectedSource segment).1.IncidentAtOnSide
          (definition514ComponentAtomEmbedding M Hprev atomPart atom.1) side := by
    simpa only [definition514ComponentMaximalSegmentFamilyEquiv_apply,
      definition514ComponentOverlapAtomFamilyEquiv_apply_val,
      definition514ComponentAtomFamilyEquiv_apply] using hincidence
  have hlocal :=
    definition514ActualComponentRestriction_segment_incident_target M Hprev
      atomPart segment atom.1 side hsource
  have htouch := (componentReductions atomPart).reduction.overlap_incidence
    atom segment side hlocal
  exact definition514ComponentOverlapTouch_glue M Hprev layerWidth
    ambientLabels componentLabels trajectory componentReductions atomPart
      segment atom side htouch

/-- The complete ambient overlap-incidence field required by
`AssociatedTopologicalReduction`, assembled from the local labeled associated
reductions. -/
theorem definition514GlueLabeledAssociatedReduction_overlap_incidence
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1))
    (atom : M.1.data.incidence.OverlapAtom)
    (segment : M.1.data.incidence.MaximalOvSegment)
    (side : Side)
    (hincidence : segment.IncidentAtOnSide atom.1 side) :
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        segment).1.TouchesOverlapOnSide side
      ((definition514GlueLabeledAssociatedAtomEventCorrespondence_of_componentReductions
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions ambientAdmissible).overlapEmbedding atom) := by
  let atomEntry :=
    (definition514ComponentOverlapAtomFamilyEquiv M Hprev).symm atom
  let segmentEntry :=
    (definition514ComponentMaximalSegmentFamilyEquiv M Hprev).symm segment
  have hatom :
      definition514ComponentOverlapAtomFamilyEquiv M Hprev atomEntry = atom :=
    (definition514ComponentOverlapAtomFamilyEquiv M Hprev).apply_symm_apply atom
  have hsegment :
      definition514ComponentMaximalSegmentFamilyEquiv M Hprev segmentEntry =
        segment :=
    (definition514ComponentMaximalSegmentFamilyEquiv M Hprev).apply_symm_apply
      segment
  have hincidence' :
      (definition514ComponentMaximalSegmentFamilyEquiv M Hprev segmentEntry
        ).IncidentAtOnSide
          (definition514ComponentOverlapAtomFamilyEquiv M Hprev atomEntry).1
          side := by
    rw [hsegment, hatom]
    exact hincidence
  have hglued := definition514ComponentOverlapIncidence_glue M Hprev
    layerWidth ambientLabels componentLabels trajectory componentReductions
      atomEntry segmentEntry side hincidence'
  change
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        segment).1.TouchesOverlapOnSide side
      (definition514GlueLabeledAssociatedOverlapEmbedding M Hprev layerWidth
        ambientLabels componentLabels trajectory componentReductions atom)
  rw [← hsegment, ← hatom]
  exact hglued

end

end Boltzmann.HardSphere
