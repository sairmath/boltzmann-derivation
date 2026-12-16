module

public import Boltzmann.Molecule.Definition317GeometricPrescription

/-!
# Original line ownership and cut-boundary uniqueness of relative geometry

The complete all-particle line equivalence and atom-incident coherence
force exact agreement of line ownership on every retained edge. Therefore
two induced nonempty ends on the same original line and the same side must
be the SAME original edge. This includes free crossing bonds and inherited
ends with their original free/fixed status. No empty-line allocation or
descendant closure of the selected subset is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
variable {completed : AtomSubmolecule ambient}
variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)

/-- The target's actual retained edge owners agree exactly when their
original ambient line owners agree. This uses the full physical line
equivalence, not just the possibly many-to-one submolecule line map. -/
theorem mapped_line_eq_iff
    (first second : RetainedSubmoleculeEdge ambient completed) :
    candidate.data.incidence.lineOfEdge (relative.submoleculeRealization.edgeEquiv first).1 =
        candidate.data.incidence.lineOfEdge (relative.submoleculeRealization.edgeEquiv second).1 ↔
      ambient.incidence.lineOfEdge first.1 = ambient.incidence.lineOfEdge second.1 := by
  have read (edge : RetainedSubmoleculeEdge ambient completed) :
      relative.lineRealization.lineEquiv
        (candidate.data.incidence.lineOfEdge (relative.submoleculeRealization.edgeEquiv edge).1) =
          ambient.incidence.lineOfEdge edge.1 :=
    (relative.atomIncidentLine_map (relative.submoleculeRealization.edgeEquiv edge).line).trans
      (relative.submoleculeRealization.lineOfEdge_map edge)
  constructor
  · intro same
    exact (read first).symm.trans ((congrArg relative.lineRealization.lineEquiv same).trans (read second))
  · intro same
    apply relative.lineRealization.lineEquiv.injective
    exact (read first).trans (same.trans (read second).symm)

include relative in
/-- Two actual induced nonempty boundary ends on the same original
particle line and side coincide as ORIGINAL edges. Both incoming and
outgoing sides are covered, with inherited end status unchanged. -/
theorem boundary_port_edges_eq
    (first second : RetainedSubmoleculePort ambient completed)
    (side : Side)
    (firstSide : ambient.incidence.portSide first.1 = side)
    (secondSide : ambient.incidence.portSide second.1 = side)
    (firstStatus secondStatus : EndStatus)
    (firstEnd : AtomSubmoleculeInducedEdgeForm ambient completed
      (ambient.incidence.portEdge first.1) (.nonemptyEnd firstStatus))
    (secondEnd : AtomSubmoleculeInducedEdgeForm ambient completed
      (ambient.incidence.portEdge second.1) (.nonemptyEnd secondStatus))
    (sameLine : ambient.incidence.lineOfEdge (ambient.incidence.portEdge first.1) =
      ambient.incidence.lineOfEdge (ambient.incidence.portEdge second.1)) :
    ambient.incidence.portEdge first.1 = ambient.incidence.portEdge second.1 := by
  let realization := relative.submoleculeRealization
  have targetEnd (port : RetainedSubmoleculePort ambient completed) (status : EndStatus)
      (portSide : ambient.incidence.portSide port.1 = side)
      (induced : AtomSubmoleculeInducedEdgeForm ambient completed
        (ambient.incidence.portEdge port.1) (.nonemptyEnd status)) :
      (realization.edgeEquiv port.edge).1 ∈ candidate.data.incidence.endEdgesOnSide side := by
    have form := (realization.edgeForm_map port.edge).unique induced
    apply (candidate.data.incidence.mem_endEdgesOnSide side _).mpr
    refine ⟨?_, Or.inr ⟨realization.portEquiv port, ?_, ?_⟩⟩
    · apply (candidate.data.incidence.mem_endEdges _).mpr
      cases status with
      | free => exact Or.inl form
      | fixed => exact Or.inr (Or.inl form)
    · apply (candidate.data.incidence.mem_portsOfEdge _ _).mpr
      exact realization.portEdge_map port
    · exact (realization.portSide_map port).trans portSide
  have targetLine := (relative.mapped_line_eq_iff first.edge second.edge).mpr sameLine
  have unique : ∃! edge : candidate.data.incidence.Edge,
      edge ∈ candidate.data.incidence.endEdgesOnSide side ∧
        candidate.data.incidence.lineOfEdge edge =
          candidate.data.incidence.lineOfEdge (realization.edgeEquiv first.edge).1 := by
    cases side with
    | bottom => exact realization.targetWellFormed.lineEndWellFormed.existsUnique_bottomEnd _
    | top => exact realization.targetWellFormed.lineEndWellFormed.existsUnique_topEnd _
  have equal : (realization.edgeEquiv first.edge).1 = (realization.edgeEquiv second.edge).1 :=
    unique.unique ⟨targetEnd first firstStatus firstSide firstEnd, rfl⟩
      ⟨targetEnd second secondStatus secondSide secondEnd, targetLine.symm⟩
  exact congrArg Subtype.val (realization.edgeEquiv.injective (Subtype.ext equal))

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
