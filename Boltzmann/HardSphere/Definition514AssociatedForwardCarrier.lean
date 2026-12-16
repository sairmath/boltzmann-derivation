module

public import Boltzmann.HardSphere.Definition514ProjectedAssociatedAdmissibility
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly

/-!
# Forward restriction of associated segment and piece carriers

A label-compatible associated topological reduction of the ambient exact
Definition-5.7 F-molecule restricts to the literal maximal-segment and maximal
trajectory-piece carriers of every Definition-5.14 component.  The proof uses
the exact component restriction, the normalized particle embeddings, and the
unchanged shifted associated horizon.

The construction retains atom-free singleton segments and works at arbitrary
positive physical layers.  It neither converts through the ordinary
layer-one reduction nor asserts any event, operator, or integral identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (ambientReduction : LabeledAssociatedTopologicalReduction M.1.data
      epsilon trajectory layerWidth.1 ambientLabels)

/-- Edgewise label compatibility implies the segment-oriented form for every
ambient maximal ov-segment. -/
theorem definition514AmbientAssociatedSegmentLabelAlignment
    (segment : M.1.data.incidence.MaximalOvSegment) :
    (ambientReduction.reduction.segmentPieceEquiv segment).1.particle =
      ambientLabels (definition514AmbientSegmentLine M segment) := by
  let oriented := M.1.data.incidence.orientedCSkeletonEdge
    M.1.wellFormed.linePathWellFormed segment
  have hedge : oriented.firstEdge ∈ segment.1 := by
    have hfirst : oriented.firstEdge ∈ oriented.edges.toFinset := by
      simpa using oriented.firstEdge_mem
    simpa [oriented,
      M.1.data.incidence.orientedCSkeletonEdge_toFinset
        M.1.wellFormed.linePathWellFormed segment] using hfirst
  have hsegment :
      segment = M.1.data.incidence.maximalOvSegmentOf oriented.firstEdge :=
    M.1.data.incidence.eq_maximalOvSegmentOf_of_mem segment hedge
  rw [hsegment]
  simpa only [definition514AmbientSegmentLine_maximalOvSegmentOf] using
    ambientReduction.matchesLabels oriented.firstEdge

/-- Selected ambient source segments are exactly the associated maximal
pieces whose normalized particle belongs to the selected component range. -/
theorem definition514AmbientAssociatedSegment_selected_iff_piece_mem_componentRange
    (part : Option (Definition514SingleRoot M Hprev))
    (segment : M.1.data.incidence.MaximalOvSegment) :
    M.1.data.incidence.deletedClusterToMoleculeComponent
        (M.1.data.incidence.deletedClusterOfCSkeletonEdge segment) ∈
          definition514ActualComponentSet M Hprev part ↔
      (ambientReduction.reduction.segmentPieceEquiv segment).1.particle ∈
        Set.range (definition514ComponentIndexEmbedding M Hprev ambientLabels
          part (componentLabels part)) := by
  rw [definition514AmbientSegment_retained_iff_line_mem_support M Hprev part,
    definition514AmbientLabel_mem_componentRange_iff M Hprev ambientLabels part
      (componentLabels part),
    ← definition514AmbientAssociatedSegmentLabelAlignment M layerWidth
      ambientLabels trajectory ambientReduction segment]

/-- Exact local maximal-segment--projected-piece equivalence obtained by
restricting the ambient associated equivalence to one component fiber. -/
def definition514RestrictLabeledAssociatedSegmentPieceEquiv
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment ≃
      MaximalTrajectoryLinearPiece
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory)
        (associatedTransportTime
          (definition514ComponentPart M Hprev part).data layerWidth.1) := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let ambientToComponentHorizon :=
    ambientReduction.reduction.segmentPieceEquiv.trans
      (maximalPieceHorizonCast
        (definition514Ambient_component_associatedTransportTime_eq M Hprev
          layerWidth.1 part))
  let selectedToPieces := ambientToComponentHorizon.subtypeEquiv
    (p := fun segment =>
      M.1.data.incidence.deletedClusterToMoleculeComponent
          (M.1.data.incidence.deletedClusterOfCSkeletonEdge segment) ∈
        definition514ActualComponentSet M Hprev part)
    (q := fun piece => piece.1.particle ∈ Set.range
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part)))
    (fun segment => by
      simpa only [ambientToComponentHorizon, Equiv.trans_apply,
        maximalPieceHorizonCast_particle] using
        (definition514AmbientAssociatedSegment_selected_iff_piece_mem_componentRange
          M Hprev layerWidth ambientLabels componentLabels trajectory
            ambientReduction part segment))
  exact (restriction.cSkeletonEdgeEquivSelectedSource.trans selectedToPieces).trans
    (definition514ProjectedMaximalPieceEquiv M Hprev ambientLabels part
      (componentLabels part) trajectory
        (associatedTransportTime
          (definition514ComponentPart M Hprev part).data layerWidth.1)).symm

/-- Restriction retains the complete maximal-piece time carrier. -/
@[simp]
theorem definition514RestrictLabeledAssociatedSegmentPieceEquiv_times
    (part : Option (Definition514SingleRoot M Hprev))
    (segment :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment) :
    (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part
        segment).1.times =
      (ambientReduction.reduction.segmentPieceEquiv
        ((definition514ActualComponentRestriction M Hprev part
          ).cSkeletonEdgeEquivSelectedSource segment).1).1.times := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let sourceSegment := restriction.cSkeletonEdgeEquivSelectedSource segment
  let hHorizon := definition514Ambient_component_associatedTransportTime_eq M
    Hprev layerWidth.1 part
  let projectedEquiv := definition514ProjectedMaximalPieceEquiv M Hprev
    ambientLabels part (componentLabels part) trajectory
      (associatedTransportTime
        (definition514ComponentPart M Hprev part).data layerWidth.1)
  have hRange :
      ((maximalPieceHorizonCast hHorizon)
        (ambientReduction.reduction.segmentPieceEquiv sourceSegment.1)
        ).1.particle ∈
        Set.range (definition514ComponentIndexEmbedding M Hprev ambientLabels
          part (componentLabels part)) := by
    simpa only [maximalPieceHorizonCast_particle] using
      (definition514AmbientAssociatedSegment_selected_iff_piece_mem_componentRange
        M Hprev layerWidth ambientLabels componentLabels trajectory
          ambientReduction part sourceSegment.1).mp sourceSegment.2
  let ambientPiece :
      {piece : MaximalTrajectoryLinearPiece trajectory
          (associatedTransportTime
            (definition514ComponentPart M Hprev part).data layerWidth.1) //
        piece.1.particle ∈ Set.range
          (definition514ComponentIndexEmbedding M Hprev ambientLabels part
            (componentLabels part))} :=
    ⟨(maximalPieceHorizonCast hHorizon)
      (ambientReduction.reduction.segmentPieceEquiv sourceSegment.1), hRange⟩
  have hlocal :
      definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory ambientReduction
            part segment = projectedEquiv.symm ambientPiece := by
    change projectedEquiv.symm _ = projectedEquiv.symm ambientPiece
    apply congrArg projectedEquiv.symm
    apply Subtype.ext
    rfl
  have hroundtrip : projectedEquiv (projectedEquiv.symm ambientPiece) =
      ambientPiece := projectedEquiv.apply_symm_apply ambientPiece
  calc
    (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory ambientReduction part
        segment).1.times =
        (projectedEquiv (projectedEquiv.symm ambientPiece)).1.1.times := by
      rw [hlocal, definition514ProjectedMaximalPieceEquiv_times]
    _ = ambientPiece.1.1.times :=
      congrArg (fun piece => piece.1.1.times) hroundtrip
    _ = (ambientReduction.reduction.segmentPieceEquiv sourceSegment.1
        ).1.times := maximalPieceHorizonCast_times hHorizon _

/-- The local projected particle maps to the literal ambient particle of the
source segment's assigned maximal piece. -/
@[simp]
theorem definition514RestrictLabeledAssociatedSegmentPieceEquiv_particle
    (part : Option (Definition514SingleRoot M Hprev))
    (segment :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment) :
    definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part)
        (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory ambientReduction
            part segment).1.particle =
      (ambientReduction.reduction.segmentPieceEquiv
        ((definition514ActualComponentRestriction M Hprev part
          ).cSkeletonEdgeEquivSelectedSource segment).1).1.particle := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let sourceSegment := restriction.cSkeletonEdgeEquivSelectedSource segment
  let hHorizon := definition514Ambient_component_associatedTransportTime_eq M
    Hprev layerWidth.1 part
  let projectedEquiv := definition514ProjectedMaximalPieceEquiv M Hprev
    ambientLabels part (componentLabels part) trajectory
      (associatedTransportTime
        (definition514ComponentPart M Hprev part).data layerWidth.1)
  have hRange :
      ((maximalPieceHorizonCast hHorizon)
        (ambientReduction.reduction.segmentPieceEquiv sourceSegment.1)
        ).1.particle ∈
        Set.range (definition514ComponentIndexEmbedding M Hprev ambientLabels
          part (componentLabels part)) := by
    simpa only [maximalPieceHorizonCast_particle] using
      (definition514AmbientAssociatedSegment_selected_iff_piece_mem_componentRange
        M Hprev layerWidth ambientLabels componentLabels trajectory
          ambientReduction part sourceSegment.1).mp sourceSegment.2
  let ambientPiece :
      {piece : MaximalTrajectoryLinearPiece trajectory
          (associatedTransportTime
            (definition514ComponentPart M Hprev part).data layerWidth.1) //
        piece.1.particle ∈ Set.range
          (definition514ComponentIndexEmbedding M Hprev ambientLabels part
            (componentLabels part))} :=
    ⟨(maximalPieceHorizonCast hHorizon)
      (ambientReduction.reduction.segmentPieceEquiv sourceSegment.1), hRange⟩
  have hlocal :
      definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory ambientReduction
            part segment = projectedEquiv.symm ambientPiece := by
    change projectedEquiv.symm _ = projectedEquiv.symm ambientPiece
    apply congrArg projectedEquiv.symm
    apply Subtype.ext
    rfl
  have hroundtrip : projectedEquiv (projectedEquiv.symm ambientPiece) =
      ambientPiece := projectedEquiv.apply_symm_apply ambientPiece
  calc
    definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part)
        (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory ambientReduction
            part segment).1.particle =
      (projectedEquiv (projectedEquiv.symm ambientPiece)).1.1.particle := by
        rw [hlocal, definition514ProjectedMaximalPieceEquiv_particle]
    _ = ambientPiece.1.1.particle :=
      congrArg (fun piece => piece.1.1.particle) hroundtrip
    _ = (ambientReduction.reduction.segmentPieceEquiv sourceSegment.1
        ).1.particle := maximalPieceHorizonCast_particle hHorizon _

/-- The restricted associated segment correspondence agrees edgewise with the
independently supplied normalized component chart. -/
theorem definition514RestrictLabeledAssociatedSegmentPieceEquiv_matchesLabels
    (part : Option (Definition514SingleRoot M Hprev)) :
    ∀ edge : (definition514ComponentPart M Hprev part).data.incidence.Edge,
      (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
        layerWidth ambientLabels componentLabels trajectory ambientReduction
          part
          ((definition514ComponentPart M Hprev part).data.incidence
            |>.maximalOvSegmentOf edge)).1.particle =
        componentLabels part
          ((definition514ComponentPart M Hprev part).data.incidence
            |>.lineOfEdge edge) := by
  intro edge
  let localData := (definition514ComponentPart M Hprev part).data
  let localSegment := localData.incidence.maximalOvSegmentOf edge
  let restriction := definition514ActualComponentRestriction M Hprev part
  let sourceSegment := restriction.cSkeletonEdgeEquivSelectedSource localSegment
  let sourceEdge := restriction.edgeEquiv.symm edge
  have hsourceSegment : sourceSegment.1 =
      M.1.data.incidence.maximalOvSegmentOf sourceEdge.1 :=
    restriction.cSkeletonEdgeEquivSelectedSource_maximalOvSegmentOf edge
  have hlineMap := restriction.lineOfEdge_map sourceEdge
  rw [restriction.edgeEquiv.apply_symm_apply] at hlineMap
  have hdecoded := congrArg
    (fun line => (restriction.lineEquiv.symm line).1) hlineMap
  have hsourceLine :
      M.1.data.incidence.lineOfEdge sourceEdge.1 =
        definition514ComponentLineEmbedding M Hprev part
          (localData.incidence.lineOfEdge edge) := by
    rw [restriction.lineEquiv.symm_apply_apply] at hdecoded
    rw [definition514ActualComponentRestriction_line_source M Hprev part]
      at hdecoded
    exact hdecoded.symm
  apply (definition514ComponentIndexEmbedding M Hprev ambientLabels part
    (componentLabels part)).injective
  calc
    definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part)
        (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory ambientReduction
            part localSegment).1.particle =
      (ambientReduction.reduction.segmentPieceEquiv sourceSegment.1
        ).1.particle :=
        definition514RestrictLabeledAssociatedSegmentPieceEquiv_particle M
          Hprev layerWidth ambientLabels componentLabels trajectory
            ambientReduction part localSegment
    _ = ambientLabels (definition514AmbientSegmentLine M sourceSegment.1) :=
      definition514AmbientAssociatedSegmentLabelAlignment M layerWidth
        ambientLabels trajectory ambientReduction sourceSegment.1
    _ = ambientLabels
        (definition514ComponentLineEmbedding M Hprev part
          (localData.incidence.lineOfEdge edge)) := by
      rw [hsourceSegment, definition514AmbientSegmentLine_maximalOvSegmentOf]
      exact congrArg ambientLabels hsourceLine
    _ = definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part)
          (componentLabels part (localData.incidence.lineOfEdge edge)) := by
      simp [definition514ComponentIndexEmbedding]

end

end Boltzmann.HardSphere
