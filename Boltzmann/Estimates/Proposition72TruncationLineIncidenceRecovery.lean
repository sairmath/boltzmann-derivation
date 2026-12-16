module

public import Boltzmann.Estimates.Proposition72TruncationPrimitiveRecovery

/-!
# Original truncation line and port incidence recovery

The complete line quotient and the independently decoded actual ports are
shown to commute on their ORIGINAL raw owners. The proof reuses the exact
finite cut names and every local raw-incidence square; it does not infer
edge identity from a line identity or from a total cardinality.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere
noncomputable section

/-- At any actual physical cut, the owner of the decoded original port is
exactly the decoded owner of its local raw edge. No regularity is needed. -/
theorem MoleculeData.layerCutPortSigmaEquiv_owner (data : MoleculeData)
    (wellFormed : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (port : (data.layerCutMoleculeData wellFormed layer).incidence.Port) :
    ((data.layerCutLineEquivIdentity layer).symm
      ((data.layerCutMoleculeData wellFormed layer).incidence.lineOfEdge
        ((data.layerCutMoleculeData wellFormed layer).incidence.portEdge port))).1 =
      data.incidence.lineOfEdge (data.incidence.portEdge
        (data.layerCutPortSigmaEquiv wellFormed ⟨layer, port⟩)) := by
  obtain ⟨original, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective port
  change ((data.layerCutLineEquivIdentity layer).symm
    ((data.layerCutRawIncidence wellFormed layer (data.layerCutInitialLinkCount layer)).lineOfEdge
      ((data.layerCutRawIncidence wellFormed layer (data.layerCutInitialLinkCount layer)).portEdge
        (data.layerCutPortEquivIdentity layer original)))).1 =
    data.incidence.lineOfEdge (data.incidence.portEdge
      ((data.layerCutPortEquivIdentity layer).symm (data.layerCutPortEquivIdentity layer original)).1)
  rw [data.layerCutRawIncidence_portEdge_naming, data.layerCutRawIncidence_lineOfEdge_naming,
    data.layerCutEdgeLine_port, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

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

/-- The full original line equivalence restricts to exactly the existing
complete local cut isomorphism on every physical layer. -/
theorem codeLineEquiv_cut (k : PositiveCumulantLayerIndex ell.1)
    (line : (M.layerCut (source.physicalLayer k)).data.incidence.Line) :
    (codeLineEquiv source) codes same target sameTarget graphs
      ((M.data.layerCutLineEquivIdentity (source.physicalLayer k)).symm line).1 =
    ((N.data.layerCutLineEquivIdentity (target.physicalLayer k)).symm
      (((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso.lineEquiv line)).1 := by
  have result := (codeLineEquiv_decode source) codes same target sameTarget graphs
    ⟨k, ((codeFiber source) codes same k).lines line⟩
  change (codeLineEquiv source) codes same target sameTarget graphs
      ((M.data.layerCutLineEquivIdentity (source.physicalLayer k)).symm
        (((codeFiber source) codes same k).lines.symm (((codeFiber source) codes same k).lines line))).1 =
    ((N.data.layerCutLineEquivIdentity (target.physicalLayer k)).symm
      (((codeFiber target) codes sameTarget k).lines.symm (((codeFiber source) codes same k).lines line))).1 at result
  rw [Equiv.symm_apply_apply] at result
  exact result

/-- Every original port is on the recovered original particle line. Both
maps were derived from the actual common code, including empty-line slots. -/
theorem codePortEquiv_owner (port : M.data.incidence.Port) :
    (codeLineEquiv source) codes same target sameTarget graphs
      (M.data.incidence.lineOfEdge (M.data.incidence.portEdge port)) =
    N.data.incidence.lineOfEdge (N.data.incidence.portEdge
      ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots port)) := by
  obtain ⟨⟨k, original⟩, rfl⟩ := (cutPortDecode source).surjective port
  rw [(codePortEquiv_decode source)]
  let piece := ((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso
  calc
    _ = (codeLineEquiv source) codes same target sameTarget graphs
      ((M.data.layerCutLineEquivIdentity (source.physicalLayer k)).symm
        ((M.layerCut (source.physicalLayer k)).data.incidence.lineOfEdge
          ((M.layerCut (source.physicalLayer k)).data.incidence.portEdge original))).1 :=
      congrArg ((codeLineEquiv source) codes same target sameTarget graphs)
        (M.data.layerCutPortSigmaEquiv_owner M.wellFormed (source.physicalLayer k) original).symm
    _ = ((N.data.layerCutLineEquivIdentity (target.physicalLayer k)).symm
        (piece.lineEquiv ((M.layerCut (source.physicalLayer k)).data.incidence.lineOfEdge
          ((M.layerCut (source.physicalLayer k)).data.incidence.portEdge original)))).1 :=
      (codeLineEquiv_cut source) codes same target sameTarget sameLinks sameRoots graphs k _
    _ = ((N.data.layerCutLineEquivIdentity (target.physicalLayer k)).symm
        ((N.layerCut (target.physicalLayer k)).data.incidence.lineOfEdge
          ((N.layerCut (target.physicalLayer k)).data.incidence.portEdge (piece.portEquiv original)))).1 := by
      rw [piece.portEdge_map, piece.lineOfEdge_map]
    _ = _ := N.data.layerCutPortSigmaEquiv_owner N.wellFormed (target.physicalLayer k) _

end Section10.RealScaleTruncationFClauses
end
end Boltzmann.Molecule
