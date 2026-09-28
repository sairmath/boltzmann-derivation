import Boltzmann.Estimates.Proposition72TruncationCrossLayerEdgeRecovery
import Boltzmann.HardSphere.LayerCutPortEdgeReflectionBasics
import Boltzmann.HardSphere.LayerCutPortEdgeKernel

/-!
# Complete original port-edge kernel from actual truncation codes

Same-layer ports use the existing exact cut naming kernel. Different-layer
ports of one original edge force an oriented bond by its true port fibers;
the actual cross-layer recovery then applies. Reversing the common-code
primitive maps gives the converse. No whole edge map is assumed.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section
namespace RealScaleTruncationFClauses
variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M N : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)
variable (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
variable (same : ∀ k, proposition72ActualCutIncidenceCode M (source.physicalLayer k) = (codes k).1)
variable (target : RealScaleTruncationFClauses scales Gamma ell N)
variable (sameTarget : ∀ k, proposition72ActualCutIncidenceCode N (target.physicalLayer k) = (codes k).1)
variable (sameLinks : ∀ k, (source.codeFiber codes same k).links = (target.codeFiber codes sameTarget k).links)
variable (sameRoots : ∀ k, (source.codeFiber codes same k).roots = (target.codeFiber codes sameTarget k).roots)
variable (graphs : ∀ (previous current : PositiveCumulantLayerIndex ell.1)
  (adjacent : previous.1 + 1 = current.1),
  source.codeMatchingGraph codes same previous current adjacent =
    target.codeMatchingGraph codes sameTarget previous current adjacent)

/-- Equal original edges in one actual layer remain equal under its
complete decoded local port map and the exact original naming kernel. -/
theorem codePortEquiv_sameLayerEdgeEq (k : PositiveCumulantLayerIndex ell.1)
    (first second : (M.layerCut (source.physicalLayer k)).data.incidence.Port)
    (sameEdge : M.data.incidence.portEdge (source.cutPortDecode ⟨k, first⟩) =
      M.data.incidence.portEdge (source.cutPortDecode ⟨k, second⟩)) :
    N.data.incidence.portEdge (source.codePortEquiv codes same target sameTarget sameLinks sameRoots
      (source.cutPortDecode ⟨k, first⟩)) =
    N.data.incidence.portEdge (source.codePortEquiv codes same target sameTarget sameLinks sameRoots
      (source.cutPortDecode ⟨k, second⟩)) := by
  rw [source.codePortEquiv_decode, source.codePortEquiv_decode]
  let piece := (source.codePieceIso codes same target sameTarget sameLinks sameRoots k).incidenceIso
  have oldCut := M.data.layerCutPortEdge_named_eq_of_eq M.wellFormed
    (source.physicalLayer k) first second sameEdge
  have newCut : (N.layerCut (target.physicalLayer k)).data.incidence.portEdge (piece.portEquiv first) =
      (N.layerCut (target.physicalLayer k)).data.incidence.portEdge (piece.portEquiv second) :=
    (piece.portEdge_map first).trans ((congrArg piece.edgeEquiv oldCut).trans (piece.portEdge_map second).symm)
  exact N.data.layerCutPortEdge_eq_of_named_eq N.wellFormed (target.physicalLayer k) _ _ newCut

/-- Swapping the two actual common-code fibers gives the exact inverse of
the recovered original port map, including every physical layer tag. -/
theorem codePortEquiv_inverse (port : M.data.incidence.Port) :
    target.codePortEquiv codes sameTarget source same (fun k => (sameLinks k).symm)
      (fun k => (sameRoots k).symm)
      (source.codePortEquiv codes same target sameTarget sameLinks sameRoots port) = port := by
  obtain ⟨⟨k, original⟩, rfl⟩ := source.cutPortDecode.surjective port
  rw [source.codePortEquiv_decode, target.codePortEquiv_decode]
  have inverse :
      (target.codePieceIso codes sameTarget source same (fun k => (sameLinks k).symm)
        (fun k => (sameRoots k).symm) k).incidenceIso.portEquiv
      ((source.codePieceIso codes same target sameTarget sameLinks sameRoots k).incidenceIso.portEquiv original) =
        original := by
    change (source.codeFiber codes same k).primitive.portEquiv.symm
      ((target.codeFiber codes sameTarget k).primitive.portEquiv
        ((target.codeFiber codes sameTarget k).primitive.portEquiv.symm
          ((source.codeFiber codes same k).primitive.portEquiv original))) = original
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [inverse]

include graphs in
private theorem orderedEdgeEq
    (lower upper : PositiveCumulantLayerIndex ell.1) (ordered : lower.1 < upper.1)
    (lowerPort : (M.layerCut (source.physicalLayer lower)).data.incidence.Port)
    (upperPort : (M.layerCut (source.physicalLayer upper)).data.incidence.Port)
    (sameEdge : M.data.incidence.portEdge (source.cutPortDecode ⟨lower, lowerPort⟩) =
      M.data.incidence.portEdge (source.cutPortDecode ⟨upper, upperPort⟩)) :
    N.data.incidence.portEdge (source.codePortEquiv codes same target sameTarget sameLinks sameRoots
      (source.cutPortDecode ⟨lower, lowerPort⟩)) =
    N.data.incidence.portEdge (source.codePortEquiv codes same target sameTarget sameLinks sameRoots
      (source.cutPortDecode ⟨upper, upperPort⟩)) := by
  have distinct : source.cutPortDecode ⟨lower, lowerPort⟩ ≠ source.cutPortDecode ⟨upper, upperPort⟩ := by
    intro equal
    have indices := congrArg (fun tag => tag.1.1) (source.cutPortDecode.injective equal)
    exact (Nat.ne_of_lt ordered) indices
  have bond := M.data.incidence.edgeForm_bond_of_distinct_ports
    M.wellFormed.nonemptyEndsHaveOnePort M.wellFormed.emptyEndsHaveNoPorts _ _ distinct sameEdge
  have differentSides : M.data.incidence.portSide (source.cutPortDecode ⟨lower, lowerPort⟩) ≠
      M.data.incidence.portSide (source.cutPortDecode ⟨upper, upperPort⟩) := by
    intro equal
    exact distinct (M.data.incidence.bond_ports_eq_of_edge_side M.wellFormed.bondOrientation
      _ bond _ _ rfl sameEdge.symm equal)
  cases lowerSide : M.data.incidence.portSide (source.cutPortDecode ⟨lower, lowerPort⟩) <;>
    cases upperSide : M.data.incidence.portSide (source.cutPortDecode ⟨upper, upperPort⟩)
  · exact False.elim (differentSides (lowerSide.trans upperSide.symm))
  · have via : M.data.incidence.ParentVia
        (M.data.incidence.portEdge (source.cutPortDecode ⟨lower, lowerPort⟩))
        (M.data.incidence.portAtom (source.cutPortDecode ⟨lower, lowerPort⟩))
        (M.data.incidence.portAtom (source.cutPortDecode ⟨upper, upperPort⟩)) :=
      ⟨bond, (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, rfl, lowerSide, rfl⟩,
        (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, rfl, upperSide, sameEdge.symm⟩⟩
    have reversed := M.wellFormed.parentLayersMonotone ⟨_, via⟩
    let lowerOriginal := (M.data.layerCutPortEquivIdentity (source.physicalLayer lower)).symm lowerPort
    let upperOriginal := (M.data.layerCutPortEquivIdentity (source.physicalLayer upper)).symm upperPort
    change (M.data.layers.atomLayer (M.data.incidence.portAtom upperOriginal.1)).1 ≤
      (M.data.layers.atomLayer (M.data.incidence.portAtom lowerOriginal.1)).1 at reversed
    rw [upperOriginal.2, lowerOriginal.2] at reversed
    exact False.elim ((Nat.not_le_of_lt ordered) reversed)
  · exact source.codePortEquiv_crossLayerBond codes same target sameTarget sameLinks sameRoots graphs
      lower upper ordered lowerPort upperPort sameEdge bond lowerSide upperSide
  · exact False.elim (differentSides (lowerSide.trans upperSide.symm))

include graphs in
/-- Equality of ANY two original port edges is preserved, with separate
same-layer and oriented cross-layer proofs using the actual physical tags. -/
theorem codePortEquiv_edgeEq (first second : M.data.incidence.Port)
    (sameEdge : M.data.incidence.portEdge first = M.data.incidence.portEdge second) :
    N.data.incidence.portEdge (source.codePortEquiv codes same target sameTarget sameLinks sameRoots first) =
      N.data.incidence.portEdge (source.codePortEquiv codes same target sameTarget sameLinks sameRoots second) := by
  obtain ⟨⟨firstLayer, first⟩, rfl⟩ := source.cutPortDecode.surjective first
  obtain ⟨⟨secondLayer, second⟩, rfl⟩ := source.cutPortDecode.surjective second
  rcases lt_trichotomy firstLayer.1 secondLayer.1 with before | equal | after
  · exact orderedEdgeEq source codes same target sameTarget sameLinks sameRoots graphs
      firstLayer secondLayer before first second sameEdge
  · have layers : firstLayer = secondLayer := Subtype.ext equal
    subst secondLayer
    exact source.codePortEquiv_sameLayerEdgeEq codes same target sameTarget sameLinks sameRoots firstLayer
      first second sameEdge
  · exact (orderedEdgeEq source codes same target sameTarget sameLinks sameRoots graphs
      secondLayer firstLayer after second first sameEdge.symm).symm

include graphs in
/-- The COMPLETE original port-edge kernel is recovered in both directions;
parallel bonds are never identified merely because their owners agree. -/
theorem codePortEquiv_edgeEq_iff (first second : M.data.incidence.Port) :
    M.data.incidence.portEdge first = M.data.incidence.portEdge second ↔
      N.data.incidence.portEdge (source.codePortEquiv codes same target sameTarget sameLinks sameRoots first) =
        N.data.incidence.portEdge (source.codePortEquiv codes same target sameTarget sameLinks sameRoots second) := by
  constructor
  · exact source.codePortEquiv_edgeEq codes same target sameTarget sameLinks sameRoots graphs first second
  · intro equal
    have recovered := target.codePortEquiv_edgeEq codes sameTarget source same
      (fun k => (sameLinks k).symm) (fun k => (sameRoots k).symm)
      (fun previous current adjacent => (graphs previous current adjacent).symm)
      (source.codePortEquiv codes same target sameTarget sameLinks sameRoots first)
      (source.codePortEquiv codes same target sameTarget sameLinks sameRoots second) equal
    rw [source.codePortEquiv_inverse, source.codePortEquiv_inverse] at recovered
    exact recovered

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
