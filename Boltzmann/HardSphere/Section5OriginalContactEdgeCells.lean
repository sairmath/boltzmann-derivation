module

public import Boltzmann.HardSphere.Section5ActualMixedChronology
public import Boltzmann.Molecule.AssociatedReductionPieceTimeCell
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Original component contacts retain their ambient edge time cells

The actual assembled component coordinates identify every original local
clock. Complete component restriction preserves the actual edge cell; a
C-only maximal piece has its literal singleton edge. Thus an original
selected contact is located on the same original ambient edge, without
choosing another edge on its particle line.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {Lambda Gamma : ℕ}
  {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}
  (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
    ActualMoleculeWitness hd positive Lambda Gamma tau
      ((definition55CanonicalIndexedComponentFamily base).component index) initial)
  {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
  (coordinates : ∀ index,
    (definition55Canonical_componentRestriction base index).pullbackAllEdgeRealAssociatedState
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) =
        ((witnesses index).reduction.absoluteClockEdgePhase,
          (witnesses index).reduction.absoluteClockAtomTimes))

include coordinates

/-- Literal component local clocks are the pullback of the original
ambient clocks; the common layer origin cancels without changing time. -/
theorem canonicalComponent_localClock_read
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) :
    ((definition55Canonical_componentRestriction base index).pullbackAllEdgeRealAssociatedState
      (reduction.localClockEdgePhase, fun atom => (reduction.events.eventTime atom : ℝ))).2 =
        fun atom => ((witnesses index).reduction.events.eventTime atom : ℝ) := by
  funext atom
  have same := congrFun (congrArg Prod.snd (coordinates index)) atom
  change reduction.absoluteClockAtomTimes
    ((definition55Canonical_componentRestriction base index).atomEquiv.symm atom).1 =
      (witnesses index).reduction.absoluteClockAtomTimes atom at same
  simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes,
    AssociatedTopologicalReduction.realClockOrigin, base.1.lowestLayer_eq,
    ((definition55CanonicalIndexedComponentFamily base).component index).lowestLayer_eq] at same
  exact add_right_cancel same

/-- Every point on an original component edge piece lies in the SAME
original ambient edge cell, including the incoming contact endpoint. -/
theorem canonicalComponent_originalEdge_cell
    (edge : base.1.data.incidence.Edge) (query : ℝ≥0)
    (member : query ∈ ((witnesses (definition510Equation527ComponentIndexOfEdge
      (definition55CanonicalIndexedComponentFamily base) edge)).reduction.segmentPieceEquiv
        ((componentMolecule base edge).data.incidence.maximalOvSegmentOf
          (componentEdge base edge))).1.times) :
    query ∈ definition73EdgeTimeCell
      (fun atom => (reduction.events.eventTime atom : ℝ)) edge := by
  let index := definition510Equation527ComponentIndexOfEdge
    (definition55CanonicalIndexedComponentFamily base) edge
  let localReduction := (witnesses index).reduction
  have segmentCell := localReduction.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece
    ((componentMolecule base edge).data.incidence.maximalOvSegmentOf (componentEdge base edge)) query member
  obtain ⟨localEdge, localMember, localCell⟩ := segmentCell
  have singleton : localEdge = componentEdge base edge := by
    change localEdge ∈ (componentMolecule base edge).data.incidence.maximalOvSegmentEdges
      (componentEdge base edge) at localMember
    simpa only [(componentMolecule base edge).isCMolecule.maximalOvSegmentEdges_eq_singleton,
      Finset.mem_singleton] using localMember
  subst localEdge
  have pulledCell : query ∈ definition73EdgeTimeCell
      ((definition55Canonical_componentRestriction base index).pullbackAllEdgeRealAssociatedState
        (reduction.localClockEdgePhase, fun atom => (reduction.events.eventTime atom : ℝ))).2
      (componentEdge base edge) := by
    rw [canonicalComponent_localClock_read base witnesses reduction coordinates index]
    exact localCell
  have original := ((definition55Canonical_componentRestriction base index).pullbackAllEdgeRealAssociatedState_edgeTimeCell_iff
      (reduction.localClockEdgePhase, fun atom => (reduction.events.eventTime atom : ℝ))
        (componentEdge base edge) query).mp pulledCell
  simpa only [index, componentEdge, Equiv.symm_apply_apply] using original

/-- Both original selected overlap edges contain its actual contact time. -/
theorem possibleOverlap_originalEdge_cells
    (overlap : Definition510PossibleOverlap base) (query : ℝ≥0)
    (contact : EdgePrecollisionAt (canonicalOverlapContext base witnesses overlap)
      (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) query) :
    query ∈ definition73EdgeTimeCell
        (fun atom => (reduction.events.eventTime atom : ℝ)) overlap.firstEdge ∧
      query ∈ definition73EdgeTimeCell
        (fun atom => (reduction.events.eventTime atom : ℝ)) overlap.secondEdge :=
  ⟨canonicalComponent_originalEdge_cell base witnesses reduction coordinates _ _ contact.2.1,
    canonicalComponent_originalEdge_cell base witnesses reduction coordinates _ _ contact.2.2.1⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
