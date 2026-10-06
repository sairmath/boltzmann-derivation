module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterEdgeOnLine

/-!
# Singleton reduction of edge-on-line on C-molecules

On a C-molecule every maximal ov-segment is a singleton, so the
edge-on-line relation of a post-deletion edge reduces to line ownership of
its unique representative.  Both ends of the canonical reconstruction are
C-molecules, so this reduction converts the reconstruction interface's
edge-on-line clauses into plain line-ownership equations on either end.

Everything here is proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- On a C-molecule, a post-deletion edge lies on a line exactly when its
unique representative does. -/
theorem definition57DeletedEdgeOnLine_iff_of_isCMolecule
    {data : MoleculeData} (hC : data.incidence.IsCMolecule)
    (segment : data.incidence.CSkeletonEdge)
    (line : data.incidence.Line) :
    Definition57DeletedEdgeOnLine data segment line ↔
      data.incidence.lineOfEdge
          (hC.cSkeletonEdgeRepresentative segment) = line := by
  constructor
  · rintro ⟨representative, hmem, howner⟩
    have hsame : data.incidence.SameMaximalOvSegment
        (hC.cSkeletonEdgeRepresentative segment) representative :=
      data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment segment
        (hC.cSkeletonEdgeRepresentative_mem segment) hmem
    rw [(hC.sameMaximalOvSegment_iff_eq _ _).mp hsame]
    exact howner
  · intro howner
    exact ⟨hC.cSkeletonEdgeRepresentative segment,
      hC.cSkeletonEdgeRepresentative_mem segment, howner⟩

/-- On a C-molecule, a C-atom is a boundary endpoint of a post-deletion
edge exactly when the edge-on-line data of its unique representative
matches; stated here in the representative-membership form used by the
interface composition. -/
theorem definition57DeletedEdgeOnLine_of_mem_of_isCMolecule
    {data : MoleculeData} (hC : data.incidence.IsCMolecule)
    (segment : data.incidence.CSkeletonEdge)
    {representative : data.incidence.Edge}
    (hmem : representative ∈ segment.1)
    (line : data.incidence.Line) :
    Definition57DeletedEdgeOnLine data segment line ↔
      data.incidence.lineOfEdge representative = line := by
  rw [definition57DeletedEdgeOnLine_iff_of_isCMolecule hC]
  have hsame : data.incidence.SameMaximalOvSegment
      (hC.cSkeletonEdgeRepresentative segment) representative :=
    data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment segment
      (hC.cSkeletonEdgeRepresentative_mem segment) hmem
  rw [(hC.sameMaximalOvSegment_iff_eq _ _).mp hsame]

end

end Boltzmann.HardSphere
