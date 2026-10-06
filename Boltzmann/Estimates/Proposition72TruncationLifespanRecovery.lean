module

public import Boltzmann.Estimates.Proposition72TruncationLineIncidenceRecovery

/-!
# Recover every original truncation lifespan from complete cut coordinates

The complete occurrence interval and all strict crossings are recovered
from the actual local line maps and root marks. They determine both stored
endpoints, including the exceptional top's root sentinel. No endpoint or
root-preservation conclusion is supplied as a premise.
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

/-- Every occurring original line at a fixed physical layer is recovered
by the same complete local cut map. -/
def codeLayerLineEquiv (k : PositiveCumulantLayerIndex ell.1) :
    M.data.ExactLayerLine (source.physicalLayer k) ≃ N.data.ExactLayerLine (target.physicalLayer k) :=
  (M.data.layerCutLineEquivIdentity (source.physicalLayer k)).trans
    (((codePieceIso source) codes same target sameTarget sameLinks sameRoots k).incidenceIso.lineEquiv.trans
      (N.data.layerCutLineEquivIdentity (target.physicalLayer k)).symm)

/-- The recovered layer-restricted map is the restriction of the full
original line map, not an independently chosen finite bijection. -/
theorem codeLayerLineEquiv_owner (k : PositiveCumulantLayerIndex ell.1)
    (line : M.data.ExactLayerLine (source.physicalLayer k)) :
    (codeLineEquiv source) codes same target sameTarget graphs line.1 =
      ((codeLayerLineEquiv source) codes same target sameTarget sameLinks sameRoots k line).1 := by
  have result := (codeLineEquiv_cut source) codes same target sameTarget sameLinks sameRoots graphs k
    (M.data.layerCutLineEquivIdentity (source.physicalLayer k) line)
  rw [Equiv.symm_apply_apply] at result
  exact result

include sameLinks sameRoots in
/-- All original physical occurrences are preserved and reflected. -/
theorem codeLineEquiv_occurs_iff (k : PositiveCumulantLayerIndex ell.1)
    (line : M.data.incidence.Line) :
    N.data.layers.LineOccursAt ((codeLineEquiv source) codes same target sameTarget graphs line)
        (target.physicalLayer k) ↔ M.data.layers.LineOccursAt line (source.physicalLayer k) := by
  rw [← N.data.layers.mem_linesOccurringAt, ← M.data.layers.mem_linesOccurringAt]
  let bridge := (codeLayerLineEquiv source) codes same target sameTarget sameLinks sameRoots k
  constructor
  · intro member
    let named : N.data.ExactLayerLine (target.physicalLayer k) := ⟨_, member⟩
    let original := bridge.symm named
    have owner : (codeLineEquiv source) codes same target sameTarget graphs original.1 =
        (codeLineEquiv source) codes same target sameTarget graphs line :=
      ((codeLayerLineEquiv_owner source) codes same target sameTarget sameLinks sameRoots graphs k original).trans
        (congrArg Subtype.val (bridge.apply_symm_apply named))
    have equal := ((codeLineEquiv source) codes same target sameTarget graphs).injective owner
    rw [← equal]
    exact original.2
  · intro member
    let named : M.data.ExactLayerLine (source.physicalLayer k) := ⟨line, member⟩
    rw [(codeLayerLineEquiv_owner source) codes same target sameTarget sameLinks sameRoots graphs k named]
    exact (bridge named).2

include sameLinks sameRoots in
/-- All original strict crossings are preserved and reflected by the
actual local root marks, including at the exceptional top. -/
theorem codeLineEquiv_crosses_iff (k : PositiveCumulantLayerIndex ell.1)
    (line : M.data.incidence.Line) :
    N.data.layers.LineCrossesAt ((codeLineEquiv source) codes same target sameTarget graphs line)
        (target.physicalLayer k) ↔ M.data.layers.LineCrossesAt line (source.physicalLayer k) := by
  by_cases occurs : M.data.layers.LineOccursAt line (source.physicalLayer k)
  · let named : M.data.ExactLayerLine (source.physicalLayer k) :=
      ⟨line, (M.data.layers.mem_linesOccurringAt _ _).mpr occurs⟩
    let cutLine := M.data.layerCutLineEquivIdentity (source.physicalLayer k) named
    let piece := (codePieceIso source) codes same target sameTarget sameLinks sameRoots k
    have oldRoot := M.data.layerCutLayerData_isRootLine_naming_iff M.wellFormed
      (source.physicalLayer k) (M.data.layerCutInitialLinkCount (source.physicalLayer k)) named
    have newRoot := N.data.layerCutLayerData_isRootLine_naming_iff N.wellFormed
      (target.physicalLayer k) (N.data.layerCutInitialLinkCount (target.physicalLayer k))
      ((N.data.layerCutLineEquivIdentity (target.physicalLayer k)).symm (piece.incidenceIso.lineEquiv cutLine))
    rw [Equiv.apply_symm_apply] at newRoot
    have owner := (codeLineEquiv_cut source) codes same target sameTarget sameLinks sameRoots graphs k cutLine
    change (codeLineEquiv source) codes same target sameTarget graphs
      ((M.data.layerCutLineEquivIdentity (source.physicalLayer k)).symm
        (M.data.layerCutLineEquivIdentity (source.physicalLayer k) named)).1 = _ at owner
    rw [Equiv.symm_apply_apply] at owner
    rw [← owner] at newRoot
    exact newRoot.symm.trans ((piece.isRootLine_iff cutLine).trans oldRoot)
  · have targetAbsent := ((codeLineEquiv_occurs_iff source) codes same target sameTarget
      sameLinks sameRoots graphs k line).not.mpr occurs
    constructor
    · intro crossing
      exact False.elim (targetAbsent ⟨crossing.1, FinishLayer.strictlyAfter_imp_contains crossing.2⟩)
    · intro crossing
      exact False.elim (occurs ⟨crossing.1, FinishLayer.strictlyAfter_imp_contains crossing.2⟩)

include sameLinks sameRoots in
/-- The exact original starting physical layer is recovered for every line. -/
theorem codeLineEquiv_start (line : M.data.incidence.Line) :
    (N.data.layers.startLayer ((codeLineEquiv source) codes same target sameTarget graphs line)).1 =
      (M.data.layers.startLayer line).1 := by
  let first := source.physicalLayerEquiv.symm (M.data.layers.startLayer line)
  let second := target.physicalLayerEquiv.symm
    (N.data.layers.startLayer ((codeLineEquiv source) codes same target sameTarget graphs line))
  have sourceOccurs : M.data.layers.LineOccursAt line (source.physicalLayer first) := by
    change M.data.layers.LineOccursAt line (source.physicalLayerEquiv (source.physicalLayerEquiv.symm _))
    rw [Equiv.apply_symm_apply]
    exact ⟨le_rfl, source.lifespans line⟩
  have targetOccurs : N.data.layers.LineOccursAt
      ((codeLineEquiv source) codes same target sameTarget graphs line) (target.physicalLayer second) := by
    change N.data.layers.LineOccursAt _ (target.physicalLayerEquiv (target.physicalLayerEquiv.symm _))
    rw [Equiv.apply_symm_apply]
    exact ⟨le_rfl, target.lifespans _⟩
  exact Nat.le_antisymm
    (((codeLineEquiv_occurs_iff source) codes same target sameTarget sameLinks sameRoots graphs first line).mpr sourceOccurs).1
    (((codeLineEquiv_occurs_iff source) codes same target sameTarget sameLinks sameRoots graphs second line).mp targetOccurs).1

private theorem finishIndex_le (bounds : LayerBounds) (finish : FinishLayer bounds) :
    finish.endpointIndex ≤ bounds.ellHi + 1 := by
  cases finish with
  | physical layer => exact layer.le_upper.trans (Nat.le_succ _)
  | rootSentinel => exact le_rfl

private theorem endpoint_eq_of_crossings {L start first second : ℕ}
    (positive : 1 ≤ start) (firstOrder : start ≤ first) (secondOrder : start ≤ second)
    (firstBound : first ≤ L + 1) (secondBound : second ≤ L + 1)
    (crossings : ∀ k : PositiveCumulantLayerIndex L,
      (start ≤ k.1 ∧ k.1 + 1 ≤ first) ↔ (start ≤ k.1 ∧ k.1 + 1 ≤ second)) : first = second := by
  rcases lt_trichotomy first second with earlier | equal | later
  · let k : PositiveCumulantLayerIndex L := ⟨first, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have impossible := (crossings k).mpr ⟨firstOrder, by change first + 1 ≤ second; omega⟩
    change start ≤ first ∧ first + 1 ≤ first at impossible
    omega
  · exact equal
  · let k : PositiveCumulantLayerIndex L := ⟨second, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have impossible := (crossings k).mp ⟨secondOrder, by change second + 1 ≤ first; omega⟩
    change start ≤ second ∧ second + 1 ≤ second at impossible
    omega

include sameLinks sameRoots in
/-- Strict crossing recovery determines the full original numeric endpoint,
including ell+1, without treating the exceptional top as a regular layer. -/
theorem codeLineEquiv_finishIndex (line : M.data.incidence.Line) :
    (N.data.layers.finishLayer ((codeLineEquiv source) codes same target sameTarget graphs line)).endpointIndex =
      (M.data.layers.finishLayer line).endpointIndex := by
  have start := (codeLineEquiv_start source) codes same target sameTarget sameLinks sameRoots graphs line
  apply endpoint_eq_of_crossings (L := ell.1)
    (positive := source.lowest.symm.trans_le (M.data.layers.startLayer line).lower_le)
  · rw [← start]
    exact (FinishLayer.contains_iff_le_endpointIndex _ _).mp (target.lifespans _)
  · exact (FinishLayer.contains_iff_le_endpointIndex _ _).mp (source.lifespans _)
  · exact (finishIndex_le _ _).trans_eq (congrArg (fun n => n + 1) target.highest)
  · exact (finishIndex_le _ _).trans_eq (congrArg (fun n => n + 1) source.highest)
  · intro k
    have result := (codeLineEquiv_crosses_iff source) codes same target sameTarget sameLinks sameRoots graphs k line
    rw [N.data.layers.lineCrossesAt_iff_endpointIndex, M.data.layers.lineCrossesAt_iff_endpointIndex, start] at result
    exact result

include sameLinks sameRoots in
/-- The exact finish constructor and index are preserved: a physical top
endpoint is never confused with the global root sentinel. -/
theorem codeLineEquiv_finish (line : M.data.incidence.Line) :
    (N.data.layers.finishLayer ((codeLineEquiv source) codes same target sameTarget graphs line)).exactCode =
      (M.data.layers.finishLayer line).exactCode := by
  have indices := (codeLineEquiv_finishIndex source) codes same target sameTarget sameLinks sameRoots graphs line
  cases old : M.data.layers.finishLayer line with
  | physical oldLayer =>
    cases new : N.data.layers.finishLayer ((codeLineEquiv source) codes same target sameTarget graphs line) with
    | physical newLayer =>
      rw [old, new] at indices
      exact congrArg some indices
    | rootSentinel =>
      rw [old, new] at indices
      have upper := oldLayer.le_upper
      change N.data.layers.bounds.ellHi + 1 = oldLayer.1 at indices
      have oldTop := source.highest
      have newTop := target.highest
      omega
  | rootSentinel =>
    cases new : N.data.layers.finishLayer ((codeLineEquiv source) codes same target sameTarget graphs line) with
    | physical newLayer =>
      rw [old, new] at indices
      have upper := newLayer.le_upper
      change newLayer.1 = M.data.layers.bounds.ellHi + 1 at indices
      have oldTop := source.highest
      have newTop := target.highest
      omega
    | rootSentinel => rfl

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
