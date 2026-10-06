module

public import Boltzmann.HardSphere.LayerCutCandidateEdgeRecovery
public import Boltzmann.HardSphere.LayerCutPortEdgeForms

/-!
# Complete actual candidate edge-form preservation

The full actual empty-edge map handles the zero-port branch. Every other
candidate edge has a genuine incident port, and its recovered original
edge is identified by the proved port-to-edge square. A recovered original
bond has two ports in its individual complete fiber, forcing candidate
bond form. Original nonempty ends retain their actual fixed/free status
by the proved literal inherited-form law, not by a cardinality inference.

Source: Definition 3.1(1b),(1c), printed pages 25--26; the merge preceding
(5.88), pages 57--58; and ordinary sub-molecules in Definition 8.1(3),
pages 67--68. No kernel, edge map, form square or target isomorphism is
an additional hypothesis beyond the original exact representative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Every actual candidate edge recovers the COMPLETE original edge form,
including the exact fixed/free status of both nonempty-end alternatives. -/
theorem layerCutCandidateRawEdgeEquiv_form
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (edge : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Edge) :
    M.data.incidence.edgeForm
        (layerCutCandidateRawEdgeEquiv parameters ell M representative edge) =
      (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).edgeForm edge := by
  let candidate := equation588CandidateRawIncidence
    (layerCutExactRegularSequence parameters ell M representative)
  let candidatePath := equation588CandidateRawIncidence_linePathWellFormed
    (layerCutExactRegularSequence parameters ell M representative)
  by_cases empty : candidate.edgeForm edge = .emptyEnd
  · rw [layerCutCandidateRawEdgeEquiv_empty parameters ell M representative ⟨edge, empty⟩]
    exact (layerCutCandidateEmptyEdgeEquivOriginal parameters ell M representative
      ⟨edge, empty⟩).2.trans empty.symm
  · obtain ⟨port, portEdge⟩ := (candidate.edge_ne_emptyEnd_iff_exists_port candidatePath edge).mp empty
    have originalPortEdge : M.data.incidence.portEdge
        (layerCutCandidateRawPortEquiv parameters ell M representative port) =
        layerCutCandidateRawEdgeEquiv parameters ell M representative edge :=
      (layerCutCandidateRawEdgeEquiv_portEdge parameters ell M representative port).trans
        (congrArg (layerCutCandidateRawEdgeEquiv parameters ell M representative) portEdge)
    cases originalForm : M.data.incidence.edgeForm
        (layerCutCandidateRawEdgeEquiv parameters ell M representative edge) with
    | bond =>
        have originalCard := M.wellFormed.linePathWellFormed.bondOrientation.bondsHaveTwoPorts
          (layerCutCandidateRawEdgeEquiv parameters ell M representative edge) originalForm
        have cardEq := layerCutCandidate_portsOfEdge_card parameters ell M representative edge
        rw [originalCard] at cardEq
        cases candidateForm : candidate.edgeForm edge with
        | bond => rfl
        | nonemptyEnd status =>
            have candidateCard := candidatePath.nonemptyEndArity edge status candidateForm
            rw [candidateCard] at cardEq
            omega
        | emptyEnd => exact False.elim (empty candidateForm)
    | nonemptyEnd status =>
        have portForm : M.data.incidence.edgeForm
            (M.data.incidence.portEdge
              (layerCutCandidateRawPortEquiv parameters ell M representative port)) =
              .nonemptyEnd status := by
          rw [originalPortEdge]
          exact originalForm
        have candidateForm := layerCutCandidatePortEdgeForm_of_original_nonemptyEnd
          parameters ell M representative port status portForm
        rw [portEdge] at candidateForm
        exact candidateForm.symm
    | emptyEnd =>
        have originalNonempty := M.data.incidence.portEdge_ne_emptyEnd
          M.wellFormed.linePathWellFormed
          (layerCutCandidateRawPortEquiv parameters ell M representative port)
        rw [originalPortEdge] at originalNonempty
        exact False.elim (originalNonempty originalForm)

end Boltzmann.HardSphere
