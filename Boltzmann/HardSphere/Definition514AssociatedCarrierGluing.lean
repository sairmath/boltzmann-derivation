module

public import Boltzmann.HardSphere.Definition514AmbientCarrierAlignment
public import Boltzmann.HardSphere.Definition514ProjectedCarrierPrimitives
public import Boltzmann.Molecule.AssociatedReductionIsoTransport
public import Boltzmann.Molecule.LabeledAssociatedTopologicalReduction

/-!
# Exact carrier gluing for Definition 5.14 associated labeled reductions

The residual component and the single-root components form a literal
partition of the source line carrier.  This file lifts that partition first
to source maximal ov-segments and then, through the normalized particle
charts, to maximal linear pieces of the ambient trajectory.  The resulting
two dependent-sum equivalences assemble the segment--piece equivalences of a
family of component associated reductions into one ambient associated
segment--piece equivalence.

Every map is induced by the canonical component restriction or the literal
projected trajectory.  In particular, singleton segments on atom-free lines
are retained and no cardinality-only replacement is used.  Event
correspondences and the remaining fields of the reverse ambient
`AssociatedTopologicalReduction` certificate are not assembled here.  The
ordinary `TopologicalReduction` is deliberately not used: on these
single-layer molecules its `ellLo = 1` field would make every layer `ell > 1`
vacuous.  Thus this is a genuine reverse-gluing dependency, not equation
(5.59), equation (5.60), or Proposition 5.16.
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

/-- The unique Definition-5.14 component slot containing an ambient source
line, read through the exact dependent line decomposition. -/
def definition514AmbientLinePart (line : M.1.data.incidence.Line) :
    Option (Definition514SingleRoot M Hprev) :=
  ((definition514ComponentLinesEquiv M Hprev).symm line).1

/-- Membership in an actual component line support is exactly equality with
the component tag recovered by the total line equivalence. -/
theorem definition514ComponentLine_mem_support_iff_ambientLinePart_eq
    (part : Option (Definition514SingleRoot M Hprev))
    (line : M.1.data.incidence.Line) :
    line ∈ definition514ComponentLineSupport M Hprev part ↔
      definition514AmbientLinePart M Hprev line = part := by
  constructor
  · rintro ⟨localLine, hline⟩
    unfold definition514AmbientLinePart
    rw [← hline]
    change
      ((definition514ComponentLinesEquiv M Hprev).symm
        (definition514ComponentLinesEquiv M Hprev ⟨part, localLine⟩)).1 = part
    rw [(definition514ComponentLinesEquiv M Hprev).symm_apply_apply]
  · intro hpart
    generalize hentry :
        (definition514ComponentLinesEquiv M Hprev).symm line = entry
    rcases entry with ⟨owner, localLine⟩
    have howner : owner = part := by
      simpa [definition514AmbientLinePart, hentry] using hpart
    subst owner
    refine ⟨localLine, ?_⟩
    change definition514ComponentLinesEquiv M Hprev ⟨part, localLine⟩ = line
    have hroundtrip :=
      (definition514ComponentLinesEquiv M Hprev).apply_symm_apply line
    rw [hentry] at hroundtrip
    exact hroundtrip

/-- The unique Definition-5.14 component slot containing an ambient maximal
ov-segment.  Ownership is read from the segment's actual raw line. -/
def definition514AmbientSegmentPart
    (segment : M.1.data.incidence.MaximalOvSegment) :
    Option (Definition514SingleRoot M Hprev) :=
  definition514AmbientLinePart M Hprev
    (definition514AmbientSegmentLine M segment)

/-- A maximal segment has recovered tag `part` exactly when the canonical
restriction to `part` retains that segment. -/
theorem definition514AmbientSegmentPart_eq_iff_retained
    (part : Option (Definition514SingleRoot M Hprev))
    (segment : M.1.data.incidence.MaximalOvSegment) :
    definition514AmbientSegmentPart M Hprev segment = part ↔
      M.1.data.incidence.deletedClusterToMoleculeComponent
          (M.1.data.incidence.deletedClusterOfCSkeletonEdge segment) ∈
        definition514ActualComponentSet M Hprev part := by
  exact
    (definition514ComponentLine_mem_support_iff_ambientLinePart_eq M Hprev
      part (definition514AmbientSegmentLine M segment)).symm.trans
      (definition514AmbientSegment_retained_iff_line_mem_support M Hprev
        part segment).symm

/-- Replace the selected-component predicate on an ambient maximal segment
by the exact fiber of its recovered component tag. -/
def definition514SelectedAmbientSegmentEquivPartFiber
    (part : Option (Definition514SingleRoot M Hprev)) :
    {segment : M.1.data.incidence.MaximalOvSegment //
      M.1.data.incidence.deletedClusterToMoleculeComponent
          (M.1.data.incidence.deletedClusterOfCSkeletonEdge segment) ∈
        definition514ActualComponentSet M Hprev part} ≃
      {segment : M.1.data.incidence.MaximalOvSegment //
        definition514AmbientSegmentPart M Hprev segment = part} :=
  (Equiv.refl M.1.data.incidence.MaximalOvSegment).subtypeEquiv
    (fun segment =>
      (definition514AmbientSegmentPart_eq_iff_retained M Hprev part
        segment).symm)

/-- The dependent union of the actual residual/single-component maximal
ov-segment carriers is exactly the ambient maximal-ov-segment carrier. -/
def definition514ComponentMaximalSegmentFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment) ≃
      M.1.data.incidence.MaximalOvSegment :=
  (Equiv.sigmaCongrRight fun part =>
      ((definition514ActualComponentRestriction M Hprev part
        ).cSkeletonEdgeEquivSelectedSource).trans
        (definition514SelectedAmbientSegmentEquivPartFiber M Hprev part)).trans
    (Equiv.sigmaFiberEquiv (definition514AmbientSegmentPart M Hprev))

/-- The segment-family equivalence has exactly the canonical component
restriction's source maximal segment as its underlying value. -/
@[simp]
theorem definition514ComponentMaximalSegmentFamilyEquiv_apply
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment) :
    definition514ComponentMaximalSegmentFamilyEquiv M Hprev entry =
      ((definition514ActualComponentRestriction M Hprev entry.1
        ).cSkeletonEdgeEquivSelectedSource entry.2).1 :=
  rfl

/-- On a local maximal segment generated by an edge, the reassembled ambient
segment lies on exactly the canonically decoded source line. -/
theorem definition514ComponentMaximalSegmentFamilyEquiv_maximalOvSegmentOf_line
    (part : Option (Definition514SingleRoot M Hprev))
    (edge :
      (definition514ComponentPart M Hprev part).data.incidence.Edge) :
    definition514AmbientSegmentLine M
        (definition514ComponentMaximalSegmentFamilyEquiv M Hprev
          ⟨part,
            (definition514ComponentPart M Hprev part).data.incidence
              |>.maximalOvSegmentOf edge⟩) =
      definition514ComponentLineEmbedding M Hprev part
        ((definition514ComponentPart M Hprev part).data.incidence
          |>.lineOfEdge edge) := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let sourceEdge := restriction.edgeEquiv.symm edge
  have hsourceSegment :
      (restriction.cSkeletonEdgeEquivSelectedSource
        ((definition514ComponentPart M Hprev part).data.incidence
          |>.maximalOvSegmentOf edge)).1 =
        M.1.data.incidence.maximalOvSegmentOf sourceEdge.1 :=
    restriction.cSkeletonEdgeEquivSelectedSource_maximalOvSegmentOf edge
  have hlineMap := restriction.lineOfEdge_map sourceEdge
  rw [restriction.edgeEquiv.apply_symm_apply] at hlineMap
  have hdecoded := congrArg
    (fun line => (restriction.lineEquiv.symm line).1) hlineMap
  have hsourceLine :
      M.1.data.incidence.lineOfEdge sourceEdge.1 =
        definition514ComponentLineEmbedding M Hprev part
          ((definition514ComponentPart M Hprev part).data.incidence
            |>.lineOfEdge edge) := by
    rw [restriction.lineEquiv.symm_apply_apply] at hdecoded
    rw [definition514ActualComponentRestriction_line_source M Hprev part]
      at hdecoded
    exact hdecoded.symm
  change definition514AmbientSegmentLine M
      (restriction.cSkeletonEdgeEquivSelectedSource
        ((definition514ComponentPart M Hprev part).data.incidence
          |>.maximalOvSegmentOf edge)).1 = _
  rw [hsourceSegment, definition514AmbientSegmentLine_maximalOvSegmentOf]
  exact hsourceLine

/-- The unique Definition-5.14 component slot containing an ambient normalized
particle.  It is transported from the exact source-line partition through
the supplied ambient chart. -/
def definition514AmbientParticlePart
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (particle : Fin M.1.data.incidence.lineCount) :
    Option (Definition514SingleRoot M Hprev) :=
  definition514AmbientLinePart M Hprev (ambientLabels.symm particle)

/-- The range of a literal component-index embedding is exactly the fiber of
the recovered ambient particle tag. -/
theorem definition514AmbientParticle_mem_componentIndexRange_iff_part
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (particle : Fin M.1.data.incidence.lineCount) :
    particle ∈ Set.range
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          (componentLabels part)) ↔
      definition514AmbientParticlePart M Hprev ambientLabels particle = part := by
  have hrange := definition514AmbientLabel_mem_componentRange_iff M Hprev
    ambientLabels part (componentLabels part) (ambientLabels.symm particle)
  have hline :=
    definition514ComponentLine_mem_support_iff_ambientLinePart_eq M Hprev part
      (ambientLabels.symm particle)
  simpa [definition514AmbientParticlePart] using hrange.symm.trans hline

/-- The component tag of an ambient maximal piece is the exact tag of its
physical particle. -/
def definition514AmbientMaximalPiecePart
    {d : ℕ} (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    {trajectory : RawTrajectory d M.1.data.incidence.lineCount}
    {horizon : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece trajectory horizon) :
    Option (Definition514SingleRoot M Hprev) :=
  definition514AmbientParticlePart M Hprev ambientLabels piece.1.particle

/-- Replace component-index range membership of an ambient maximal piece by
the exact fiber of the piece's recovered component tag. -/
def definition514SelectedAmbientPieceEquivPartFiber
    {d : ℕ} (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (part : Option (Definition514SingleRoot M Hprev)) :
    {piece : MaximalTrajectoryLinearPiece trajectory horizon //
      piece.1.particle ∈ Set.range
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          (componentLabels part))} ≃
      {piece : MaximalTrajectoryLinearPiece trajectory horizon //
        definition514AmbientMaximalPiecePart M Hprev ambientLabels piece =
          part} :=
  (Equiv.refl (MaximalTrajectoryLinearPiece trajectory horizon)).subtypeEquiv
    (fun piece =>
      definition514AmbientParticle_mem_componentIndexRange_iff_part M Hprev
        ambientLabels componentLabels part piece.1.particle)

/-- The dependent union of maximal pieces of all literal projected component
trajectories is exactly the ambient maximal-piece carrier. -/
def definition514ProjectedMaximalPieceFamilyEquiv
    {d : ℕ} (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0) :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      MaximalTrajectoryLinearPiece
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) horizon) ≃
      MaximalTrajectoryLinearPiece trajectory horizon :=
  (Equiv.sigmaCongrRight fun part =>
      (definition514ProjectedMaximalPieceEquiv M Hprev ambientLabels part
        (componentLabels part) trajectory horizon).trans
          (definition514SelectedAmbientPieceEquivPartFiber M Hprev ambientLabels
            componentLabels trajectory horizon part)).trans
    (Equiv.sigmaFiberEquiv
      (definition514AmbientMaximalPiecePart M Hprev ambientLabels))

/-- Piece gluing retains the literal complete time carrier. -/
@[simp]
theorem definition514ProjectedMaximalPieceFamilyEquiv_apply_times
    {d : ℕ} (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      MaximalTrajectoryLinearPiece
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) horizon) :
    (definition514ProjectedMaximalPieceFamilyEquiv M Hprev ambientLabels
      componentLabels trajectory horizon entry).1.times = entry.2.1.times :=
  rfl

/-- Piece gluing maps the local particle by the literal component-index
embedding. -/
@[simp]
theorem definition514ProjectedMaximalPieceFamilyEquiv_apply_particle
    {d : ℕ} (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      MaximalTrajectoryLinearPiece
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) horizon) :
    (definition514ProjectedMaximalPieceFamilyEquiv M Hprev ambientLabels
      componentLabels trajectory horizon entry).1.particle =
        definition514ComponentIndexEmbedding M Hprev ambientLabels entry.1
          (componentLabels entry.1) entry.2.1.particle :=
  rfl

/-! ## Associated-reduction segment--piece gluing -/

/-- Canonical component restrictions preserve the exact associated local
horizon, including at physical layers strictly above one. -/
theorem definition514Ambient_component_associatedTransportTime_eq
    (tau : ℝ≥0)
    (part : Option (Definition514SingleRoot M Hprev)) :
    associatedTransportTime M.1.data tau =
      associatedTransportTime (definition514ComponentPart M Hprev part).data
        tau := by
  cases part <;> rfl

variable {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)

/-- Assemble the segment--piece equivalences of genuine labeled associated
component reductions into one ambient associated segment--piece equivalence.
The component associated horizons are transported through the proved
equality with the ambient associated horizon before the maximal pieces are
reassembled. -/
def definition514GlueLabeledAssociatedReductionSegmentPieceEquiv
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part)) :
    M.1.data.incidence.MaximalOvSegment ≃
      MaximalTrajectoryLinearPiece trajectory
        (associatedTransportTime M.1.data layerWidth.1) :=
  (definition514ComponentMaximalSegmentFamilyEquiv M Hprev).symm.trans
    ((Equiv.sigmaCongrRight fun part =>
      (componentReductions part).reduction.segmentPieceEquiv.trans
        (maximalPieceHorizonCast
          (definition514Ambient_component_associatedTransportTime_eq M Hprev
            layerWidth.1 part).symm)).trans
      (definition514ProjectedMaximalPieceFamilyEquiv M Hprev ambientLabels
        componentLabels trajectory
          (associatedTransportTime M.1.data layerWidth.1)))

/-- The particle of a glued segment image is the literal component embedding
of the particle supplied by that component's reduction. -/
@[simp]
theorem definition514GlueLabeledAssociatedReductionSegmentPieceEquiv_apply_particle
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part))
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment) :
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        (definition514ComponentMaximalSegmentFamilyEquiv M Hprev entry)
        ).1.particle =
      definition514ComponentIndexEmbedding M Hprev ambientLabels entry.1
        (componentLabels entry.1)
        ((componentReductions entry.1).reduction.segmentPieceEquiv entry.2
          ).1.particle := by
  rcases entry with ⟨part, segment⟩
  simp only [definition514GlueLabeledAssociatedReductionSegmentPieceEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
  rw [definition514ProjectedMaximalPieceFamilyEquiv_apply_particle]
  cases part <;> rfl

/-- Exact reverse preservation of the coordinate bridge at the
segment--piece level: locally label-compatible correspondences assemble to
an ambient correspondence compatible with the supplied ambient chart. -/
theorem definition514GlueLabeledAssociatedReductionSegmentPieceEquiv_matchesLabels
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part)) :
    ∀ edge : M.1.data.incidence.Edge,
      (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
        layerWidth ambientLabels componentLabels trajectory componentReductions
          (M.1.data.incidence.maximalOvSegmentOf edge)).1.particle =
        ambientLabels (M.1.data.incidence.lineOfEdge edge) := by
  intro edge
  let segment := M.1.data.incidence.maximalOvSegmentOf edge
  generalize hentry :
      (definition514ComponentMaximalSegmentFamilyEquiv M Hprev).symm segment =
        entry
  rcases entry with ⟨part, localSegment⟩
  let localEdge := Classical.choose localSegment.nonempty
  have hlocalEdge : localEdge ∈ localSegment.1 :=
    Classical.choose_spec localSegment.nonempty
  have hlocalSegment :
      localSegment =
        (definition514ComponentPart M Hprev part).data.incidence.maximalOvSegmentOf
          localEdge :=
    (definition514ComponentPart M Hprev part).data.incidence
      |>.eq_maximalOvSegmentOf_of_mem localSegment hlocalEdge
  have hsource :
      definition514ComponentMaximalSegmentFamilyEquiv M Hprev
          ⟨part, localSegment⟩ = segment := by
    rw [← hentry]
    exact (definition514ComponentMaximalSegmentFamilyEquiv M Hprev
      ).apply_symm_apply segment
  have hsourceLine :
      definition514AmbientSegmentLine M segment =
        definition514ComponentLineEmbedding M Hprev part
          ((definition514ComponentPart M Hprev part).data.incidence
            |>.lineOfEdge localEdge) := by
    rw [← hsource]
    rw [hlocalSegment]
    exact
      definition514ComponentMaximalSegmentFamilyEquiv_maximalOvSegmentOf_line
        M Hprev part localEdge
  have hlocalMatch := (componentReductions part).matchesLabels localEdge
  rw [← hlocalSegment] at hlocalMatch
  calc
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        segment).1.particle =
        definition514ComponentIndexEmbedding M Hprev ambientLabels part
          (componentLabels part)
          ((componentReductions part).reduction.segmentPieceEquiv localSegment
            ).1.particle := by
      rw [← hsource]
      exact definition514GlueLabeledAssociatedReductionSegmentPieceEquiv_apply_particle
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions ⟨part, localSegment⟩
    _ = definition514ComponentIndexEmbedding M Hprev ambientLabels part
          (componentLabels part)
          (componentLabels part
            ((definition514ComponentPart M Hprev part).data.incidence
              |>.lineOfEdge localEdge)) :=
      congrArg (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part)) hlocalMatch
    _ = ambientLabels
          (definition514ComponentLineEmbedding M Hprev part
            ((definition514ComponentPart M Hprev part).data.incidence
              |>.lineOfEdge localEdge)) := by
      simp [definition514ComponentIndexEmbedding]
    _ = ambientLabels (definition514AmbientSegmentLine M segment) :=
      congrArg ambientLabels hsourceLine.symm
    _ = ambientLabels (M.1.data.incidence.lineOfEdge edge) := by
      simp [segment]

end

end Boltzmann.HardSphere
