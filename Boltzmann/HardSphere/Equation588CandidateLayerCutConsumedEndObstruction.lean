module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutAtomPorts
public import Boltzmann.Molecule.Isomorphism

/-!
# Prescribed-port obstruction in arbitrary sequence cut recovery

An endpoint consumed by the actual merge becomes a bond between distinct
physical layers. The ordinary temporal cut of Definition 8.1(3) therefore
returns a FREE end at its retained port. Consequently, preservation of edge
forms through the specified complete cut-to-piece port equivalence requires
every consumed endpoint in that piece to have been free already.

Source: Definitions 3.1 and 3.3, pages 25--27; Definition 5.7, pages 40--42;
the merge preceding (5.88), pages 57--58; Definition 8.1(3), pages 67--68.
No global fullness convention is assumed. A fixed-end witness below is an
explicit hypothesis, not an asserted qualified example. The obstruction
concerns only isomorphisms with the prescribed port map, not all possible
isomorphisms or a quotient-level inverse for (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- A retained port and an actual omitted port on the same bond determine
the free form of the named cut port-edge. -/
theorem layerCutRawIncidence_portEdgeForm_free_of_crossing
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (port : data.LayerPort layer) (other : data.incidence.Port)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port.1) = .bond)
    (sameEdge : data.incidence.portEdge other = data.incidence.portEdge port.1)
    (otherLayer : data.layers.atomLayer (data.incidence.portAtom other) ≠ layer) :
    (data.layerCutRawIncidence h layer linkCount).edgeForm
      ((data.layerCutRawIncidence h layer linkCount).portEdge
        (data.layerCutPortEquivIdentity layer port)) = .nonemptyEnd .free := by
  rw [data.layerCutRawIncidence_portEdge_naming,
    data.layerCutRawIncidence_edgeForm_naming]
  change data.layerIncidentEdgeForm layer _ = _
  apply data.layerIncidentEdgeForm_crossing
  refine ⟨bond, ⟨port.1, ?_, ?_⟩, ⟨other, ?_, ?_⟩⟩
  · exact (data.incidence.mem_portsOfEdge _ _).mpr rfl
  · exact (data.layers.mem_atomsAt layer _).mpr port.2
  · exact (data.incidence.mem_portsOfEdge _ _).mpr sameEdge
  · intro inside
    exact otherLayer ((data.layers.mem_atomsAt layer _).mp inside)

end

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

private def taggedCutPortForm (port : Equation588TaggedPort sequence) : EdgeForm :=
  let cut := (equation588CandidateMoleculeData sequence).layerCutMoleculeData
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer port.1)
  cut.incidence.edgeForm (cut.incidence.portEdge
    ((equation588CandidateLayerCutPortEquiv sequence port.1).symm port.2))

private theorem taggedCutPortForm_free_of_crossing
    (first second : Equation588TaggedPort sequence)
    (bond : Equation588GlobalCompressionBond sequence)
    (firstEdge : equation588GlobalPortEdge first = Sum.inr (Sum.inl bond))
    (secondEdge : equation588GlobalPortEdge second = Sum.inr (Sum.inl bond))
    (different : first.1 ≠ second.1) :
    taggedCutPortForm sequence first = .nonemptyEnd .free := by
  unfold taggedCutPortForm
  rw [equation588CandidateLayerCutPortEquiv_symm]
  apply MoleculeData.layerCutRawIncidence_portEdgeForm_free_of_crossing
    (equation588CandidateMoleculeData sequence)
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer first.1)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer first.1))
    (equation588PiecePortEquivCandidateLayerPort sequence first.1 first.2)
    (equation588TaggedPortEquivIdentity sequence second)
  · change (equation588CandidateRawIncidence sequence).edgeForm
      ((equation588CandidateRawIncidence sequence).portEdge
        (equation588TaggedPortEquivIdentity sequence first)) = _
    rw [equation588CandidateRawIncidence_portEdge_naming, firstEdge,
      equation588CandidateRawIncidence_edgeForm_naming]
    rfl
  · change (equation588CandidateRawIncidence sequence).portEdge
      (equation588TaggedPortEquivIdentity sequence second) =
        (equation588CandidateRawIncidence sequence).portEdge
          (equation588TaggedPortEquivIdentity sequence first)
    rw [equation588CandidateRawIncidence_portEdge_naming,
      equation588CandidateRawIncidence_portEdge_naming, firstEdge, secondEdge]
  · change (equation588CandidateLayerData sequence).atomLayer
      ((equation588CandidateRawIncidence sequence).portAtom
        (equation588TaggedPortEquivIdentity sequence second)) ≠ _
    rw [equation588CandidateRawIncidence_portAtom_naming,
      equation588CandidateAtomLayer_tagged]
    intro equal
    apply different
    exact (Subtype.ext (congrArg Subtype.val equal)).symm

private theorem boundaryCutPortForm_free
    (boundary : Equation588GlobalCompressionBoundaryRole sequence) :
    taggedCutPortForm sequence
      (equation588GlobalCompressionBoundaryPort boundary) = .nonemptyEnd .free := by
  rcases boundary with ⟨bond, role⟩
  cases role with
  | leftTop =>
      apply taggedCutPortForm_free_of_crossing sequence
        (equation588GlobalCompressionBoundaryPort (bond, .leftTop))
        (equation588GlobalCompressionBoundaryPort (bond, .rightBottom)) bond
        (equation588GlobalPortEdge_boundaryPort (bond, .leftTop))
        (equation588GlobalPortEdge_boundaryPort (bond, .rightBottom))
      intro equal
      have indices := congrArg Subtype.val equal
      exact (Nat.ne_of_lt (equation588GlobalCompressionBondRun bond).lower_lt_upper)
        indices
  | rightBottom =>
      apply taggedCutPortForm_free_of_crossing sequence
        (equation588GlobalCompressionBoundaryPort (bond, .rightBottom))
        (equation588GlobalCompressionBoundaryPort (bond, .leftTop)) bond
        (equation588GlobalPortEdge_boundaryPort (bond, .rightBottom))
        (equation588GlobalPortEdge_boundaryPort (bond, .leftTop))
      intro equal
      have indices := congrArg Subtype.val equal
      exact (Nat.ne_of_lt (equation588GlobalCompressionBondRun bond).lower_lt_upper)
        indices.symm

/-- Every consumed source-port edge is a newly free end after the actual
temporal cut, regardless of the source endpoint's original status. -/
theorem equation588CandidateLayerCut_portEdgeForm_free_of_consumed
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port)
    (consumed : Equation588TaggedEdgeConsumed (sequence := sequence)
      ⟨piece, (sequence.pieces piece).1.data.incidence.portEdge port⟩) :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.edgeForm
      (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.portEdge
        ((equation588CandidateLayerCutPortEquiv sequence piece).symm port)) =
          .nonemptyEnd .free := by
  obtain ⟨boundary, equal, _⟩ :=
    (equation588TaggedPortEdge_consumed_iff_existsUnique_boundaryPort
      (⟨piece, port⟩ : Equation588TaggedPort sequence)).mp consumed
  change taggedCutPortForm sequence ⟨piece, port⟩ = _
  rw [equal]
  exact boundaryCutPortForm_free sequence boundary

/-- The prescribed port-edge form square forces the exact free status of
ALL consumed edges of the selected piece, using each actual boundary port. -/
theorem equation588CandidateLayerCut_consumed_free_of_portEdgeForm_square
    (piece : PositiveCumulantLayerIndex ell.1)
    (formSquare : ∀ port :
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.Port,
      (sequence.pieces piece).1.data.incidence.edgeForm
        ((sequence.pieces piece).1.data.incidence.portEdge
          (equation588CandidateLayerCutPortEquiv sequence piece port)) =
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.edgeForm
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).incidence.portEdge port)) :
    ∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
      (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free := by
  intro edge consumed
  obtain ⟨bond, role, edgeEqual⟩ := consumed
  let port : Equation588LocalEdgePortFiber
      (⟨piece, edge⟩ : Equation588TaggedEdge sequence) :=
    (equation588LocalEdgePortFiberEquivTagged ⟨piece, edge⟩).symm
      ⟨equation588GlobalCompressionBoundaryPort (bond, role),
        (equation588GlobalCompressionBoundaryPort_edge (bond, role)).trans edgeEqual⟩
  have portEdge : (sequence.pieces piece).1.data.incidence.portEdge port.1 = edge :=
    port.2
  have consumedPort : Equation588TaggedEdgeConsumed (sequence := sequence)
      ⟨piece, (sequence.pieces piece).1.data.incidence.portEdge port.1⟩ := by
    rw [portEdge]
    exact ⟨bond, role, edgeEqual⟩
  have square := formSquare
    ((equation588CandidateLayerCutPortEquiv sequence piece).symm port.1)
  rw [Equiv.apply_symm_apply, portEdge] at square
  exact square.trans
    (equation588CandidateLayerCut_portEdgeForm_free_of_consumed
      sequence piece port.1 consumedPort)

/-- A supplied fixed consumed endpoint excludes any actual raw isomorphism
whose complete port equivalence is the prescribed cut-to-piece map.
This does not assert that such an endpoint exists or exclude other port maps. -/
theorem equation588CandidateLayerCut_no_rawIso_with_prescribedPortEquiv_of_fixed_consumed
    (piece : PositiveCumulantLayerIndex ell.1)
    (edge : (sequence.pieces piece).1.data.incidence.Edge)
    (consumed : Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩)
    (fixed : (sequence.pieces piece).1.data.incidence.edgeForm edge =
      .nonemptyEnd .fixed) :
    ¬ ∃ iso : RawIncidenceIso
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence
      (sequence.pieces piece).1.data.incidence,
      iso.portEquiv = equation588CandidateLayerCutPortEquiv sequence piece := by
  rintro ⟨iso, portMap⟩
  have free :=
    equation588CandidateLayerCut_consumed_free_of_portEdgeForm_square
      sequence piece (fun port => by
        rw [← portMap, iso.portEdge_map, iso.edgeForm_map]) edge consumed
  rw [fixed] at free
  cases free

end

end Boltzmann.HardSphere
