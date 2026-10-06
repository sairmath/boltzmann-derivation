module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutEdgeRecovery

/-!
# Literal form recovery for every surviving source edge at a candidate cut

All actual candidate ports of a surviving source slot come from that SAME
source piece. The ordinary cut therefore retains every port of its edge:
internal bonds stay bonds and inherited ends keep their original fixed/free
status. This proves no form preservation for a consumed boundary end.

Source: Definition 3.1, pages 25--27; the merge before (5.88), pages 57--58;
and the ordinary submolecule rule Definition 8.1(3), pages 67--68. The full
relevant contexts are distinguished from the separate Definition 8.3 cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem cutPortForm_of_allRetained (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (port : data.LayerPort layer)
    (allRetained : ∀ other : data.incidence.Port,
      data.incidence.portEdge other = data.incidence.portEdge port.1 →
        data.layers.atomLayer (data.incidence.portAtom other) = layer) :
    (data.layerCutRawIncidence h layer linkCount).edgeForm
      ((data.layerCutRawIncidence h layer linkCount).portEdge
        (data.layerCutPortEquivIdentity layer port)) =
      data.incidence.edgeForm (data.incidence.portEdge port.1) := by
  rw [data.layerCutRawIncidence_portEdge_naming,
    data.layerCutRawIncidence_edgeForm_naming]
  let retained : data.LayerIncidentEdge layer :=
    ⟨data.incidence.portEdge port.1,
      ⟨port.1, rfl, (data.layers.mem_atomsAt layer _).mpr port.2⟩⟩
  change data.layerIncidentEdgeForm layer retained = _
  by_cases bond : data.incidence.edgeForm retained.1 = .bond
  · have internal : BondInternalToAtomSubmolecule data (data.layers.atomsAt layer) retained.1 := by
      refine ⟨bond, ?_⟩
      intro other member
      exact (data.layers.mem_atomsAt layer _).mpr
        (allRetained other ((data.incidence.mem_portsOfEdge _ other).mp member))
    exact (data.layerIncidentEdgeForm_internal layer retained internal).trans bond.symm
  · exact data.layerIncidentEdgeForm_inherited layer retained bond

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

private theorem survivingPortTarget_allAtomsAt
    (port : (sequence.pieces piece).1.data.incidence.Port)
    (survives : Equation588TaggedEdgeSurvives (sequence := sequence)
      ⟨piece, (sequence.pieces piece).1.data.incidence.portEdge port⟩)
    (other : (equation588CandidateRawIncidence sequence).Port)
    (sameEdge : (equation588CandidateRawIncidence sequence).portEdge other =
      (equation588CandidateRawIncidence sequence).portEdge
        (equation588CandidateRawPort piece port)) :
    (equation588CandidateLayerData sequence).atomLayer
      ((equation588CandidateRawIncidence sequence).portAtom other) =
        equation588CandidatePieceLayer piece := by
  obtain ⟨tagged, rfl⟩ := (equation588TaggedPortEquivIdentity sequence).surjective other
  let survivingEdge : Equation588SurvivingTaggedEdge sequence :=
    ⟨⟨piece, (sequence.pieces piece).1.data.incidence.portEdge port⟩, survives⟩
  have target : equation588GlobalPortEdge tagged = Sum.inl survivingEdge := by
    apply (equation588GlobalEdgeSlotEquivIdentity sequence).injective
    rw [← equation588CandidateRawIncidence_portEdge_naming]
    rw [sameEdge, equation588CandidateRawPort_edge,
      equation588CandidateRawPortTargetEdge_eq_source_of_survives piece port survives]
    rfl
  have taggedEdge := (equation588GlobalPortEdge_eq_source_iff tagged survivingEdge).mp target
  have pieceEqual : tagged.1 = piece := congrArg Sigma.fst taggedEdge
  rw [equation588CandidateRawIncidence_portAtom_naming,
    equation588CandidateAtomLayer_tagged]
  exact congrArg (fun k => equation588CandidatePieceLayer k) pieceEqual

/-- Every surviving source port edge keeps its complete original form in
the selected actual cut, including inherited fixed/free end status. -/
theorem equation588CandidateLayerCut_portEdge_form_of_survives
    (port : (sequence.pieces piece).1.data.incidence.Port)
    (survives : Equation588TaggedEdgeSurvives (sequence := sequence)
      ⟨piece, (sequence.pieces piece).1.data.incidence.portEdge port⟩) :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.edgeForm
      (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.portEdge
        ((equation588CandidateLayerCutPortEquiv sequence piece).symm port)) =
      (sequence.pieces piece).1.data.incidence.edgeForm
        ((sequence.pieces piece).1.data.incidence.portEdge port) := by
  rw [equation588CandidateLayerCutPortEquiv_symm]
  change ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).edgeForm
    (((equation588CandidateMoleculeData sequence).layerCutRawIncidence
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)
      ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
        (equation588CandidatePieceLayer piece))).portEdge _) = _
  rw [cutPortForm_of_allRetained _ _ _ _ _
    (survivingPortTarget_allAtomsAt sequence piece port survives)]
  change (equation588CandidateRawIncidence sequence).edgeForm
    ((equation588CandidateRawIncidence sequence).portEdge
      (equation588CandidateRawPort piece port)) = _
  rw [equation588CandidateRawPort_edge,
    equation588CandidateRawPortTargetEdge_eq_source_of_survives piece port survives]
  exact equation588CandidateRawIncidence_edgeForm_naming sequence
    (.inl ⟨equation588TaggedPortEdge sequence ⟨piece, port⟩, survives⟩)

end

end Boltzmann.HardSphere
