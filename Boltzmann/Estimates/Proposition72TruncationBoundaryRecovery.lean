module

public import Boltzmann.Estimates.Proposition72TruncationLifespanRecovery

/-!
# Recover the original initial links and terminal root labels

Every original initial-link identity is decoded at the actual first layer.
The entire unordered pair of its original line endpoints commutes with the
same global line map. Only the terminal root-label graph is consumed; no
intermediate or nonroot label equality is imposed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section
namespace RealScaleTruncationFClauses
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

/-- All original initial-link identities are present at physical layer one. -/
def firstLinkDecode :
    (M.layerCut (source.physicalLayer (proposition72FirstLayer ell))).data.incidence.Link ≃
      M.data.incidence.Link :=
  (M.data.layerCutInitialLinkEquivIdentity (source.physicalLayer (proposition72FirstLayer ell))).symm.trans
    (M.data.layerCutInitialLinkEquivSourceOfOne (source.physicalLayer (proposition72FirstLayer ell)) rfl)

/-- The first-layer decoder preserves the complete original unordered pair. -/
theorem firstLinkDecode_pair
    (link : (M.layerCut (source.physicalLayer (proposition72FirstLayer ell))).data.incidence.Link) :
    Sym2.map (fun line => ((M.data.layerCutLineEquivIdentity
        (source.physicalLayer (proposition72FirstLayer ell))).symm line).1)
      ((M.layerCut (source.physicalLayer (proposition72FirstLayer ell))).data.links.linkLines
        (M.layerCut (source.physicalLayer (proposition72FirstLayer ell))).wellFormed.lineEndWellFormed link) =
    M.data.links.linkLines M.wellFormed.lineEndWellFormed ((firstLinkDecode source) link) := by
  obtain ⟨original, rfl⟩ := (M.data.layerCutInitialLinkEquivIdentity
    (source.physicalLayer (proposition72FirstLayer ell))).surjective link
  have result := M.data.layerCutInitialLinkData_linkLines_forget M.wellFormed
    (source.physicalLayer (proposition72FirstLayer ell)) original
  change _ = M.data.links.linkLines M.wellFormed.lineEndWellFormed
    ((M.data.layerCutInitialLinkEquivIdentity _).symm
      (M.data.layerCutInitialLinkEquivIdentity _ original)).1
  rw [Equiv.symm_apply_apply]
  exact result

/-- The common actual first-cut pair code recovers ALL original links. -/
def codeLinkEquiv : M.data.incidence.Link ≃ N.data.incidence.Link :=
  (firstLinkDecode source).symm.trans
    (((codePieceIso source) codes same target sameTarget sameLinks sameRoots
      (proposition72FirstLayer ell)).incidenceIso.linkEquiv.trans (firstLinkDecode target))

/-- The global link map uses the exact original first-cut decoder. -/
theorem codeLinkEquiv_decode
    (link : (M.layerCut (source.physicalLayer (proposition72FirstLayer ell))).data.incidence.Link) :
    (codeLinkEquiv source) codes same target sameTarget sameLinks sameRoots ((firstLinkDecode source) link) =
      (firstLinkDecode target) (((codePieceIso source) codes same target sameTarget sameLinks sameRoots
        (proposition72FirstLayer ell)).incidenceIso.linkEquiv link) := by
  change (firstLinkDecode target)
    (((codePieceIso source) codes same target sameTarget sameLinks sameRoots
      (proposition72FirstLayer ell)).incidenceIso.linkEquiv
      ((firstLinkDecode source).symm ((firstLinkDecode source) link))) = _
  rw [Equiv.symm_apply_apply]

/-- Original link incidence is preserved as a full pair, including shared
endpoints and diagonals; no support-set or cardinality substitute is used. -/
theorem codeLinkEquiv_pair (link : M.data.incidence.Link) :
    N.data.links.linkLines N.wellFormed.lineEndWellFormed
      ((codeLinkEquiv source) codes same target sameTarget sameLinks sameRoots link) =
    Sym2.map ((codeLineEquiv source) codes same target sameTarget graphs)
      (M.data.links.linkLines M.wellFormed.lineEndWellFormed link) := by
  obtain ⟨original, rfl⟩ := (firstLinkDecode source).surjective link
  rw [(codeLinkEquiv_decode source), ← (firstLinkDecode_pair target),
    ← (firstLinkDecode_pair source), Sym2.map_map]
  let k := proposition72FirstLayer ell
  let piece := ((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso
  have localPair := Proposition72PresentationOfCode.rawIso_linkLines
    ((codeFiber source) codes same k) ((codeFiber target) codes sameTarget k) (sameLinks k) original
  change (N.layerCut (target.physicalLayer k)).data.links.linkLines
    (N.layerCut (target.physicalLayer k)).wellFormed.lineEndWellFormed (piece.linkEquiv original) =
    Sym2.map piece.lineEquiv ((M.layerCut (source.physicalLayer k)).data.links.linkLines
      (M.layerCut (source.physicalLayer k)).wellFormed.lineEndWellFormed original) at localPair
  rw [localPair]
  erw [Sym2.map_map]
  apply congrArg (fun map => Sym2.map map
    ((M.layerCut (source.physicalLayer k)).data.links.linkLines
      (M.layerCut (source.physicalLayer k)).wellFormed.lineEndWellFormed original))
  funext line
  exact ((codeLineEquiv_cut source) codes same target sameTarget sameLinks sameRoots graphs k line).symm

include sameLinks sameRoots in
/-- Global root status is the actual terminal strict crossing, recovered
from the literal top marks without a top regularity assumption. -/
theorem codeLineEquiv_root_iff (line : M.data.incidence.Line) :
    N.data.layers.IsRootLine ((codeLineEquiv source) codes same target sameTarget graphs line) ↔
      M.data.layers.IsRootLine line := by
  have result := (codeLineEquiv_crosses_iff source) codes same target sameTarget sameLinks sameRoots graphs
    (proposition72LastLayer ell) line
  rw [source.physicalLayer_terminal, target.physicalLayer_terminal,
    N.data.layers.lineCrossesAt_top_iff_isRootLine, M.data.layers.lineCrossesAt_top_iff_isRootLine] at result
  exact result

include sameLinks sameRoots in
/-- The original Definition-3.3 root-label law follows from equality of
ONLY the actual terminal label graph in the complete common code. -/
theorem codeLineEquiv_rootLabel
    (sameTerminalLabels : ((codeFiber source) codes same (proposition72LastLayer ell)).rootLabelGraph =
      ((codeFiber target) codes sameTarget (proposition72LastLayer ell)).rootLabelGraph)
    (line : M.data.incidence.Line) (root : M.data.layers.IsRootLine line) :
    N.labels ((codeLineEquiv source) codes same target sameTarget graphs line) = M.labels line := by
  let k := proposition72LastLayer ell
  have crossing : M.data.layers.LineCrossesAt line (source.physicalLayer k) := by
    rw [source.physicalLayer_terminal]
    exact (M.data.layers.lineCrossesAt_top_iff_isRootLine line).mpr root
  let named : M.data.ExactLayerLine (source.physicalLayer k) := ⟨line,
    (M.data.layers.mem_linesOccurringAt _ _).mpr
      ⟨crossing.1, FinishLayer.strictlyAfter_imp_contains crossing.2⟩⟩
  let cutLine := M.data.layerCutLineEquivIdentity (source.physicalLayer k) named
  have cutRoot : (M.layerCut (source.physicalLayer k)).data.layers.IsRootLine cutLine :=
    (M.data.layerCutLayerData_isRootLine_naming_iff M.wellFormed (source.physicalLayer k)
      (M.data.layerCutInitialLinkCount (source.physicalLayer k)) named).mpr crossing
  have labels := Proposition72PresentationOfCode.lineMap_rootLabel
    ((codeFiber source) codes same k) ((codeFiber target) codes sameTarget k)
    sameTerminalLabels cutLine cutRoot
  let piece := ((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso
  change N.labels ((N.data.layerCutLineEquivIdentity (target.physicalLayer k)).symm
    (piece.lineEquiv cutLine)).1 =
    M.labels ((M.data.layerCutLineEquivIdentity (source.physicalLayer k)).symm cutLine).1 at labels
  rw [← (codeLineEquiv_cut source) codes same target sameTarget sameLinks sameRoots graphs k cutLine] at labels
  change N.labels ((codeLineEquiv source) codes same target sameTarget graphs
    ((M.data.layerCutLineEquivIdentity (source.physicalLayer k)).symm
      (M.data.layerCutLineEquivIdentity (source.physicalLayer k) named)).1) =
    M.labels ((M.data.layerCutLineEquivIdentity (source.physicalLayer k)).symm
      (M.data.layerCutLineEquivIdentity (source.physicalLayer k) named)).1 at labels
  rw [Equiv.symm_apply_apply] at labels
  exact labels

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
