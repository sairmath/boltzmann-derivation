module

public import Boltzmann.Molecule.SubmoleculeCutEdgeForms
public import Boltzmann.Molecule.Definition317GeometricPrescription

/-!
# All-line edge transport for canonical further cuts of relative candidates

The candidate's existing FULL physical line equivalence identifies exactly
which lines have no cut atom. It therefore extends the actual cut-edge map
to the full canonical edge sums, including one synthetic empty edge on
each such line. Edge forms, port attachments and original owners commute.
No equivalence of initial links, layer data or molecule completions is claimed.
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

private theorem cut_edge_owner (selected : AtomSubmolecule candidate.data)
    (edge : RetainedSubmoleculeEdge ambient (relative.submoleculeRealization.cutAtoms selected)) :
    relative.lineRealization.lineEquiv
      (candidate.data.incidence.lineOfEdge (relative.submoleculeRealization.cutEdgeEquiv selected edge).1) =
        ambient.incidence.lineOfEdge edge.1 := by
  let r := relative.submoleculeRealization
  let lift : RetainedSubmoleculeEdge ambient completed := ⟨edge.1, by
    obtain ⟨port, atEdge, chosen⟩ := edge.2
    exact ⟨port, atEdge, r.cutAtoms_subset selected chosen⟩⟩
  exact (relative.atomIncidentLine_map (r.edgeEquiv lift).line).trans (r.lineOfEdge_map lift)

/-- A line meets the further target cut exactly when its actual original
physical owner meets the pulled-back cut. Empty-line correspondence is thus
derived from the complete port carrier and the existing full line map. -/
theorem cut_line_intersects_iff (selected : AtomSubmolecule candidate.data)
    (line : candidate.data.incidence.Line) :
    candidate.data.incidence.LineIntersectsAtomSet selected line ↔
      ambient.incidence.LineIntersectsAtomSet (relative.submoleculeRealization.cutAtoms selected)
        (relative.lineRealization.lineEquiv line) := by
  let r := relative.submoleculeRealization
  have owners (port : RetainedSubmoleculePort ambient (r.cutAtoms selected)) :
      relative.lineRealization.lineEquiv
        (candidate.data.incidence.lineOfEdge
          (candidate.data.incidence.portEdge (r.cutPortEquiv selected port).1)) =
            ambient.incidence.lineOfEdge (ambient.incidence.portEdge port.1) := by
    have edgeRead := congrArg Subtype.val ((r.cut_incidence_readers selected).2.2.1 port)
    change candidate.data.incidence.portEdge (r.cutPortEquiv selected port).1 =
      (r.cutEdgeEquiv selected port.edge).1 at edgeRead
    rw [edgeRead]
    exact relative.cut_edge_owner selected port.edge
  constructor
  · rintro ⟨atom, chosen, port, atAtom, onLine⟩
    let targetPort : RetainedSubmoleculePort candidate.data selected := ⟨port, atAtom ▸ chosen⟩
    let original := (r.cutPortEquiv selected).symm targetPort
    have mapped : r.cutPortEquiv selected original = targetPort :=
      (r.cutPortEquiv selected).apply_symm_apply targetPort
    refine ⟨ambient.incidence.portAtom original.1, original.2, original.1, rfl, ?_⟩
    have owner := owners original
    rw [mapped] at owner
    exact owner.symm.trans (congrArg relative.lineRealization.lineEquiv onLine)
  · rintro ⟨atom, chosen, port, atAtom, onLine⟩
    let original : RetainedSubmoleculePort ambient (r.cutAtoms selected) := ⟨port, atAtom ▸ chosen⟩
    let mapped := r.cutPortEquiv selected original
    refine ⟨candidate.data.incidence.portAtom mapped.1, mapped.2, mapped.1, rfl, ?_⟩
    apply relative.lineRealization.lineEquiv.injective
    exact (owners original).trans onLine

/-- Full canonical edge-sum equivalence: exact retained original edges
and ONE synthetic empty edge for every original line without a cut atom. -/
def cutAllLineEdgeEquiv (selected : AtomSubmolecule candidate.data) :
    ambient.AllLineAtomPrefixEdge (relative.submoleculeRealization.cutAtoms selected) ≃
      candidate.data.AllLineAtomPrefixEdge selected :=
  Equiv.sumCongr (relative.submoleculeRealization.cutEdgeEquiv selected)
    (relative.lineRealization.lineEquiv.symm.subtypeEquiv (fun line => by
      have intersects := relative.cut_line_intersects_iff selected
        (relative.lineRealization.lineEquiv.symm line)
      simpa only [Equiv.apply_symm_apply] using not_congr intersects.symm))

/-- Both branches of the complete cut-edge sum retain the SAME canonical
edge form and original physical line owner. Empty edges are handled by the
derived empty-line correspondence, not discarded from the carrier. -/
theorem cut_allLine_edge_readers (selected : AtomSubmolecule candidate.data)
    (edge : ambient.AllLineAtomPrefixEdge (relative.submoleculeRealization.cutAtoms selected)) :
    candidate.data.allLineAtomPrefixEdgeForm selected (relative.cutAllLineEdgeEquiv selected edge) =
      ambient.allLineAtomPrefixEdgeForm (relative.submoleculeRealization.cutAtoms selected) edge ∧
    relative.lineRealization.lineEquiv
      (candidate.data.allLineAtomPrefixEdgeLine selected (relative.cutAllLineEdgeEquiv selected edge)) =
        ambient.allLineAtomPrefixEdgeLine (relative.submoleculeRealization.cutAtoms selected) edge := by
  cases edge with
  | inl edge => exact ⟨relative.submoleculeRealization.cut_edgeForm selected edge,
      relative.cut_edge_owner selected edge⟩
  | inr line => exact ⟨rfl, relative.lineRealization.lineEquiv.apply_symm_apply line.1⟩

/-- Every cut port attaches to its exact mapped retained edge in the
complete edge sum; no port can be redirected to a synthetic empty edge. -/
theorem cut_allLine_portEdge (selected : AtomSubmolecule candidate.data)
    (port : RetainedSubmoleculePort ambient (relative.submoleculeRealization.cutAtoms selected)) :
    Sum.inl (relative.submoleculeRealization.cutPortEquiv selected port).edge =
      relative.cutAllLineEdgeEquiv selected (.inl port.edge) :=
  congrArg Sum.inl ((relative.submoleculeRealization.cut_incidence_readers selected).2.2.1 port)

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
