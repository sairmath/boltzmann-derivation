module

public import Boltzmann.Estimates.Proposition72TruncationEdgeRecovery

/-!
# Complete original edge forms, including fixed and free end status

Actual per-edge port fibers distinguish bonds from ends. Fixed/free status
is recovered separately from the literal inherited form in the actual
physical cut; it is never inferred from arity alone.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere
noncomputable section

/-- A real nonbond original port edge retains its complete original end
form in the actual physical cut, including the fixed/free distinction. -/
theorem MoleculeData.layerCutPort_inheritedForm (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (port : (data.layerCutMoleculeData wellFormed layer).incidence.Port)
    (notBond : data.incidence.edgeForm
      (data.incidence.portEdge (data.layerCutPortSigmaEquiv wellFormed ⟨layer, port⟩)) ≠ .bond) :
    (data.layerCutMoleculeData wellFormed layer).incidence.edgeForm
      ((data.layerCutMoleculeData wellFormed layer).incidence.portEdge port) =
    data.incidence.edgeForm (data.incidence.portEdge (data.layerCutPortSigmaEquiv wellFormed ⟨layer, port⟩)) := by
  let original := (data.layerCutPortEquivIdentity layer).symm port
  have naming := data.layerCutRawIncidence_portEdge_naming wellFormed layer
    (data.layerCutInitialLinkCount layer) original
  rw [Equiv.apply_symm_apply] at naming
  change (data.layerCutRawIncidence wellFormed layer (data.layerCutInitialLinkCount layer)).edgeForm
    ((data.layerCutRawIncidence wellFormed layer (data.layerCutInitialLinkCount layer)).portEdge port) = _
  rw [naming, data.layerCutRawIncidence_edgeForm_naming]
  exact data.layerIncidentEdgeForm_inherited layer _ notBond

namespace Section10.RealScaleTruncationFClauses
variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M N : LabeledMolecule}
variable (source : Proposition72LayeredCodeGeometry ell M)
variable (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
variable (same : ∀ k, proposition72ActualCutIncidenceCode M (source.physicalLayer k) = (codes k).1)
variable (target : Proposition72LayeredCodeGeometry ell N)
variable (sameTarget : ∀ k, proposition72ActualCutIncidenceCode N (target.physicalLayer k) = (codes k).1)
variable (sameLinks : ∀ k, ((codeFiber source) codes same k).links = ((codeFiber target) codes sameTarget k).links)
variable (sameRoots : ∀ k, ((codeFiber source) codes same k).roots = ((codeFiber target) codes sameTarget k).roots)
variable (graphs : ∀ (previous current : PositiveCumulantLayerIndex ell.1)
  (adjacent : previous.1 + 1 = current.1),
  (codeMatchingGraph source) codes same previous current adjacent =
    (codeMatchingGraph target) codes sameTarget previous current adjacent)

/-- For nonbond edges on both sides, the actual local inherited form and
full local code recover fixed/free status pointwise. -/
theorem codePortEquiv_nonbondForm (port : M.data.incidence.Port)
    (oldNotBond : M.data.incidence.edgeForm (M.data.incidence.portEdge port) ≠ .bond)
    (newNotBond : N.data.incidence.edgeForm
      (N.data.incidence.portEdge ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots port)) ≠ .bond) :
    N.data.incidence.edgeForm
      (N.data.incidence.portEdge ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots port)) =
      M.data.incidence.edgeForm (M.data.incidence.portEdge port) := by
  obtain ⟨⟨k, original⟩, rfl⟩ := (cutPortDecode source).surjective port
  rw [(codePortEquiv_decode source)] at newNotBond ⊢
  let piece := ((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso
  calc
    _ = (N.layerCut (target.physicalLayer k)).data.incidence.edgeForm
        ((N.layerCut (target.physicalLayer k)).data.incidence.portEdge (piece.portEquiv original)) :=
      (N.data.layerCutPort_inheritedForm N.wellFormed (target.physicalLayer k) _ newNotBond).symm
    _ = (M.layerCut (source.physicalLayer k)).data.incidence.edgeForm
        ((M.layerCut (source.physicalLayer k)).data.incidence.portEdge original) := by
      rw [piece.portEdge_map, piece.edgeForm_map]
    _ = _ := M.data.layerCutPort_inheritedForm M.wellFormed (source.physicalLayer k) original oldNotBond

/-- Every complete original edge form is recovered, including empty edges,
parallel bonds and the separate fixed/free nonempty-end status. -/
theorem codeEdgeEquiv_form (edge : M.data.incidence.Edge) :
    N.data.incidence.edgeForm ((codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge) =
      M.data.incidence.edgeForm edge := by
  have cardinal := (codeEdgeEquiv_ports_card source) codes same target sameTarget sameLinks sameRoots graphs edge
  cases oldForm : M.data.incidence.edgeForm edge with
  | emptyEnd =>
    rw [(codeEdgeEquiv_empty source) codes same target sameTarget sameLinks sameRoots graphs ⟨edge, oldForm⟩]
    exact ((codeEmptyEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs ⟨edge, oldForm⟩).2
  | bond =>
    have two := M.wellFormed.bondOrientation.bondsHaveTwoPorts edge oldForm
    cases newForm : N.data.incidence.edgeForm
      ((codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge) with
    | bond => rfl
    | nonemptyEnd status =>
      have one := N.wellFormed.nonemptyEndsHaveOnePort _ status newForm
      rw [one, two] at cardinal
      omega
    | emptyEnd =>
      rw [N.data.incidence.portsOfEdge_eq_empty_of_emptyEnd N.wellFormed.emptyEndsHaveNoPorts newForm,
        Finset.card_empty, two] at cardinal
      omega
  | nonemptyEnd status =>
    have newNotBond : N.data.incidence.edgeForm
        ((codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge) ≠ .bond := by
      intro targetBond
      have two := N.wellFormed.bondOrientation.bondsHaveTwoPorts _ targetBond
      have one := M.wellFormed.nonemptyEndsHaveOnePort edge status oldForm
      rw [two, one] at cardinal
      omega
    have notEmpty : M.data.incidence.edgeForm edge ≠ .emptyEnd := by rw [oldForm]; simp
    obtain ⟨port, portEdge⟩ :=
      (M.data.incidence.edge_ne_emptyEnd_iff_exists_port M.wellFormed.linePathWellFormed edge).mp notEmpty
    have mapped : N.data.incidence.portEdge
        ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots port) =
        (codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge :=
      ((codeEdgeEquiv_portEdge source) codes same target sameTarget sameLinks sameRoots graphs port).trans
        (congrArg ((codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs) portEdge)
    have recovered := (codePortEquiv_nonbondForm source) codes same target sameTarget sameLinks sameRoots port
      (by rw [portEdge, oldForm]; simp) (by rw [mapped]; exact newNotBond)
    rw [mapped, portEdge, oldForm] at recovered
    exact recovered

end Section10.RealScaleTruncationFClauses
end
end Boltzmann.Molecule
