module

public import Boltzmann.Estimates.Proposition72ActualLayerGapPorts
public import Boltzmann.Estimates.Proposition72TruncationEmptyEdgeRecovery
public import Boltzmann.HardSphere.LayerCutOriginalBondCompression

/-!
# Original cross-layer bonds survive the truncation code decoder

The actual original bond gives its two cut-end roles and excludes every
intermediate line atom by the existing complete path theorem. Exact atom,
layer and owner recovery transports that exclusion. The proved actual gap
boundary theorem then identifies the two target port edges as one bond.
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

include graphs in
/-- Actual lower-top and upper-bottom ports of one original cross-layer
bond recover the SAME original target edge. No target edge identity,
intermediate emptiness or target bond is supplied as a hypothesis. -/
theorem codePortEquiv_crossLayerBond
    (lower upper : PositiveCumulantLayerIndex ell.1) (ordered : lower.1 < upper.1)
    (lowerPort : (M.layerCut (source.physicalLayer lower)).data.incidence.Port)
    (upperPort : (M.layerCut (source.physicalLayer upper)).data.incidence.Port)
    (sameEdge : M.data.incidence.portEdge ((cutPortDecode source) ⟨lower, lowerPort⟩) =
      M.data.incidence.portEdge ((cutPortDecode source) ⟨upper, upperPort⟩))
    (bond : M.data.incidence.edgeForm
      (M.data.incidence.portEdge ((cutPortDecode source) ⟨lower, lowerPort⟩)) = .bond)
    (lowerSide : M.data.incidence.portSide ((cutPortDecode source) ⟨lower, lowerPort⟩) = .top)
    (upperSide : M.data.incidence.portSide ((cutPortDecode source) ⟨upper, upperPort⟩) = .bottom) :
    N.data.incidence.portEdge ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots
      ((cutPortDecode source) ⟨lower, lowerPort⟩)) =
    N.data.incidence.portEdge ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots
      ((cutPortDecode source) ⟨upper, upperPort⟩)) := by
  let lowerOriginal := (M.data.layerCutPortEquivIdentity (source.physicalLayer lower)).symm lowerPort
  let upperOriginal := (M.data.layerCutPortEquivIdentity (source.physicalLayer upper)).symm upperPort
  let lowerPiece := ((codePieceIso source) codes same target sameTarget sameLinks sameRoots lower).incidenceIso
  let upperPiece := ((codePieceIso source) codes same target sameTarget sameLinks sameRoots upper).incidenceIso
  have upperOmitted : M.data.layers.atomLayer (M.data.incidence.portAtom upperOriginal.1) ≠
      source.physicalLayer lower := by
    intro equal
    have indices := congrArg Subtype.val (upperOriginal.2.symm.trans equal)
    change upper.1 = lower.1 at indices
    omega
  have lowerOmitted : M.data.layers.atomLayer (M.data.incidence.portAtom lowerOriginal.1) ≠
      source.physicalLayer upper := by
    intro equal
    have indices := congrArg Subtype.val (lowerOriginal.2.symm.trans equal)
    change lower.1 = upper.1 at indices
    omega
  have lowerEnd := M.data.layerCutPort_crossingEnd M.wellFormed
    (source.physicalLayer lower) lowerPort upperOriginal.1 sameEdge bond upperOmitted
  have upperEnd := M.data.layerCutPort_crossingEnd M.wellFormed
    (source.physicalLayer upper) upperPort lowerOriginal.1 sameEdge.symm
    (by
      change M.data.incidence.edgeForm
        (M.data.incidence.portEdge ((cutPortDecode source) ⟨upper, upperPort⟩)) = .bond
      rw [← sameEdge]
      exact bond) lowerOmitted
  change (M.layerCut (source.physicalLayer lower)).data.incidence.IsEndOnSide
    (M.data.incidence.portSide ((cutPortDecode source) ⟨lower, lowerPort⟩))
    ((M.layerCut (source.physicalLayer lower)).data.incidence.portEdge lowerPort) at lowerEnd
  change (M.layerCut (source.physicalLayer upper)).data.incidence.IsEndOnSide
    (M.data.incidence.portSide ((cutPortDecode source) ⟨upper, upperPort⟩))
    ((M.layerCut (source.physicalLayer upper)).data.incidence.portEdge upperPort) at upperEnd
  rw [lowerSide] at lowerEnd
  rw [upperSide] at upperEnd
  have targetLowerEnd : (N.layerCut (target.physicalLayer lower)).data.incidence.IsTopEnd
      ((N.layerCut (target.physicalLayer lower)).data.incidence.portEdge (lowerPiece.portEquiv lowerPort)) := by
    rw [lowerPiece.portEdge_map]
    exact (lowerPiece.isTopEnd_iff _).mpr lowerEnd
  have targetUpperEnd : (N.layerCut (target.physicalLayer upper)).data.incidence.IsBottomEnd
      ((N.layerCut (target.physicalLayer upper)).data.incidence.portEdge (upperPiece.portEquiv upperPort)) := by
    rw [upperPiece.portEdge_map]
    exact (upperPiece.isBottomEnd_iff _).mpr upperEnd
  let owner := M.data.incidence.lineOfEdge (M.data.incidence.portEdge lowerOriginal.1)
  have via : M.data.incidence.ParentVia (M.data.incidence.portEdge lowerOriginal.1)
      (M.data.incidence.portAtom upperOriginal.1) (M.data.incidence.portAtom lowerOriginal.1) :=
    ⟨bond, (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨upperOriginal.1, rfl, upperSide, sameEdge.symm⟩,
      (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨lowerOriginal.1, rfl, lowerSide, rfl⟩⟩
  have noIntermediate (atom : N.data.incidence.Atom)
      (onLine : N.data.incidence.AtomOnLine atom
        ((codeLineEquiv source) codes same target sameTarget graphs owner)) :
      ¬ ((target.physicalLayer lower).1 < (N.data.layers.atomLayer atom).1 ∧
        (N.data.layers.atomLayer atom).1 < (target.physicalLayer upper).1) := by
    obtain ⟨original, rfl⟩ :=
      ((codeAtomEquiv source) codes same target sameTarget sameLinks sameRoots).surjective atom
    have oldOn := ((codeAtomEquiv_onLine_iff source) codes same target sameTarget
      sameLinks sameRoots graphs original owner).mp onLine
    have outside := M.data.originalBond_noIntermediateAtomLayer M.wellFormed via original oldOn
    rw [lowerOriginal.2, upperOriginal.2] at outside
    rw [(codeAtomEquiv_layer source)]
    exact outside
  have lowerOwner : N.data.incidence.lineOfEdge (N.data.incidence.portEdge
      ((cutPortDecode target) ⟨lower, lowerPiece.portEquiv lowerPort⟩)) =
      (codeLineEquiv source) codes same target sameTarget graphs owner := by
    have result := (codePortEquiv_owner source) codes same target sameTarget sameLinks sameRoots graphs
      ((cutPortDecode source) ⟨lower, lowerPort⟩)
    rw [(codePortEquiv_decode source)] at result
    exact result.symm
  have upperOwner : N.data.incidence.lineOfEdge (N.data.incidence.portEdge
      ((cutPortDecode target) ⟨upper, upperPiece.portEquiv upperPort⟩)) =
      (codeLineEquiv source) codes same target sameTarget graphs owner := by
    have result := (codePortEquiv_owner source) codes same target sameTarget sameLinks sameRoots graphs
      ((cutPortDecode source) ⟨upper, upperPort⟩)
    rw [(codePortEquiv_decode source), ← sameEdge] at result
    exact result.symm
  obtain ⟨_, _, lowerEqual, upperEqual⟩ := N.data.layerCutGapPorts_sharedOriginalBond N.wellFormed
    (target.physicalLayer lower) (target.physicalLayer upper) ordered
    (lowerPiece.portEquiv lowerPort) (upperPiece.portEquiv upperPort) targetLowerEnd targetUpperEnd
    ((codeLineEquiv source) codes same target sameTarget graphs owner) lowerOwner upperOwner noIntermediate
  rw [(codePortEquiv_decode source), (codePortEquiv_decode source)]
  exact lowerEqual.trans upperEqual.symm

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
