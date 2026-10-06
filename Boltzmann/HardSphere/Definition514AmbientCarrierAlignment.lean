module

public import Boltzmann.HardSphere.Definition514ComponentRestrictionTransport
public import Boltzmann.HardSphere.Definition514ProjectedTrajectory
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Ambient carrier alignment for Definition 5.14 components

This file identifies the raw line carried by an ambient maximal ov-segment
and relates complete-component retention to the exact Definition-5.14 line
support. It also identifies that support with the range of the normalized
component-index embedding.

These are carrier statements only. They retain atom-free singleton segments
and do not infer event correspondence, a topological reduction, equation
(5.59), equation (5.60), or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The original raw line carrying an ambient maximal ov-segment. This
transparent wrapper is definitionally the canonical `RawIncidence.lineOfSegment`.
-/
def definition514AmbientSegmentLine
    (segment : M.1.data.incidence.MaximalOvSegment) :
    M.1.data.incidence.Line :=
  M.1.data.incidence.lineOfSegment M.1.wellFormed.linePathWellFormed segment

/-- An ambient maximal segment belongs to the selected complete components
exactly when its raw carrier line belongs to the corresponding Definition-5.14
support. -/
theorem definition514AmbientSegment_retained_iff_line_mem_support
    (part : Option (Definition514SingleRoot M Hprev))
    (segment : M.1.data.incidence.MaximalOvSegment) :
    M.1.data.incidence.deletedClusterToMoleculeComponent
        (M.1.data.incidence.deletedClusterOfCSkeletonEdge segment) ∈
          definition514ActualComponentSet M Hprev part ↔
      definition514AmbientSegmentLine M segment ∈
        definition514ComponentLineSupport M Hprev part := by
  let oriented := M.1.data.incidence.orientedCSkeletonEdge
    M.1.wellFormed.linePathWellFormed segment
  have hedge : oriented.firstEdge ∈ segment.1 := by
    have hfirst : oriented.firstEdge ∈ oriented.edges.toFinset := by
      simpa using oriented.firstEdge_mem
    simpa [oriented,
      M.1.data.incidence.orientedCSkeletonEdge_toFinset
        M.1.wellFormed.linePathWellFormed segment] using hfirst
  have hcluster :=
    M.1.data.incidence.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
      segment hedge
  have howner :
      M.1.data.incidence.deletedClusterToMoleculeComponent
          (M.1.data.incidence.deletedClusterOfCSkeletonEdge segment) =
        M.1.data.incidence.moleculeComponentOfLine
          M.1.wellFormed.lineEndWellFormed
          (definition514AmbientSegmentLine M segment) := by
    calc
      M.1.data.incidence.deletedClusterToMoleculeComponent
          (M.1.data.incidence.deletedClusterOfCSkeletonEdge segment) =
          M.1.data.incidence.deletedClusterToMoleculeComponent
            (M.1.data.incidence.deletedClusterOfEdge oriented.firstEdge) :=
        congrArg M.1.data.incidence.deletedClusterToMoleculeComponent
          hcluster.symm
      _ = M.1.data.incidence.moleculeComponentOfEdge oriented.firstEdge :=
        M.1.data.incidence
          |>.deletedClusterToMoleculeComponent_deletedClusterOfEdge
            oriented.firstEdge
      _ = M.1.data.incidence.moleculeComponentOfLine
          M.1.wellFormed.lineEndWellFormed
          (definition514AmbientSegmentLine M segment) :=
        M.1.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
          M.1.wellFormed.linePathWellFormed _ _ rfl
  rw [definition514ComponentLine_mem_support_iff_retained M Hprev part]
  constructor
  · intro hselected
    apply (M.1.data.mem_linesInMoleculeComponents_iff
      M.1.wellFormed.lineEndWellFormed
      (definition514ActualComponentSet M Hprev part)
      (definition514AmbientSegmentLine M segment)).mpr
    change M.1.data.incidence.moleculeComponentOfLine
        M.1.wellFormed.lineEndWellFormed
        (definition514AmbientSegmentLine M segment) ∈
      definition514ActualComponentSet M Hprev part
    rw [← howner]
    exact hselected
  · intro hline
    have hselected := (M.1.data.mem_linesInMoleculeComponents_iff
      M.1.wellFormed.lineEndWellFormed
      (definition514ActualComponentSet M Hprev part)
      (definition514AmbientSegmentLine M segment)).mp hline
    change M.1.data.incidence.moleculeComponentOfLine
        M.1.wellFormed.lineEndWellFormed
        (definition514AmbientSegmentLine M segment) ∈
      definition514ActualComponentSet M Hprev part at hselected
    rw [howner]
    exact hselected

/-- Raw-line support and the range of the literal normalized component-index
embedding are the same carrier, with both chart directions explicit. -/
theorem definition514AmbientLabel_mem_componentRange_iff
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (line : M.1.data.incidence.Line) :
    line ∈ definition514ComponentLineSupport M Hprev part ↔
      ambientLabels line ∈ Set.range
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels) := by
  constructor
  · rintro ⟨localLine, hline⟩
    refine ⟨componentLabels localLine, ?_⟩
    change ambientLabels
        (definition514ComponentLineEmbedding M Hprev part
          (componentLabels.symm (componentLabels localLine))) =
      ambientLabels line
    rw [componentLabels.symm_apply_apply, hline]
  · rintro ⟨index, hindex⟩
    refine ⟨componentLabels.symm index, ?_⟩
    apply ambientLabels.injective
    exact hindex

/-- The ambient line read from the maximal segment of an edge is exactly that
edge's raw line. -/
@[simp]
theorem definition514AmbientSegmentLine_maximalOvSegmentOf
    (edge : M.1.data.incidence.Edge) :
    definition514AmbientSegmentLine M
        (M.1.data.incidence.maximalOvSegmentOf edge) =
      M.1.data.incidence.lineOfEdge edge := by
  let segment := M.1.data.incidence.maximalOvSegmentOf edge
  let oriented := M.1.data.incidence.orientedCSkeletonEdge
    M.1.wellFormed.linePathWellFormed segment
  have hfirst : oriented.firstEdge ∈ segment.1 := by
    have hmem : oriented.firstEdge ∈ oriented.edges.toFinset := by
      simpa using oriented.firstEdge_mem
    simpa [oriented, segment,
      M.1.data.incidence.orientedCSkeletonEdge_toFinset
        M.1.wellFormed.linePathWellFormed segment] using hmem
  exact M.1.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
    (M.1.data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      segment hfirst (M.1.data.incidence.mem_maximalOvSegmentOf edge))

end

end Boltzmann.HardSphere
