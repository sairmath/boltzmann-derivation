module

public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Definition73OvSegmentTimeCells
public import Boltzmann.Molecule.Definition73AssembledEdgeCellReader
public import Boltzmann.HardSphere.FreeFlightVirtualPhase

/-!
# Actual free flight on the entire original ov-segment time cell

Locked source: arXiv:2408.07818v3, Definition 3.1(4), Definitions 3.7--3.8,
equation (7.4) and Remark 7.4(1), printed pages 26--28 and 64--65.
Every edge in an original maximal ov-segment has the same phase under
the original regular O equations. At a query in the union time cell,
the actual original edge containing that query reads precisely that
phase. Original O-serial connectivity also identifies its particle line.

Consequently the actual assembled particle follows one exact free-flight
law throughout the FULL original segment cell, not merely at isolated
events or in an assumed aligned model. Any actual member edge can supply
the original phase and label; their equality is derived from the segment.

This gives ParticleFreeFlightOn without presuming nonemptiness, order
connectedness, closure meeting the horizon or maximality. Those remain
separate obligations for an actual maximal-piece construction. Both atom
kinds, arbitrary real atom times, all end statuses and empty lines remain.
No C-only, time injectivity, nonnegative atom time, positive diameter,
dimension bound, phase alignment or prescribed-dynamics assumption is used.
No full associated reduction or Proposition 7.5 is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Every query in the original segment cell reads the original phase
of any actual member edge on that member's actual normalized particle. -/
theorem definition73AssembledTrajectory_of_mem_ovSegmentTimeCell
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1)
    (query : ℝ≥0) (cell : query ∈ definition73OvSegmentTimeCell state.2 segment) :
    hpath.definition73AssembledTrajectory labels state.1 state.2 query
        (labels (M.lineOfEdge edge)) =
      Kinetic.freeTransport (query : ℝ) (state.1 edge) := by
  obtain ⟨current, currentMember, currentCell⟩ := cell
  have same := M.sameMaximalOvSegment_of_mem_maximalOvSegment segment currentMember member
  have owner := M.lineOfEdge_eq_of_sameMaximalOvSegment same
  have phase := hpath.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations epsilon state hregular same
  simpa only [owner, phase] using
    hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell
      labels state.1 state.2 horder current query currentCell

/-- The actual assembled particle obeys one exact free-flight law on
the entire original maximal-ov-segment time cell. -/
theorem particleFreeFlightOn_definition73OvSegmentTimeCell
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1) :
    ParticleFreeFlightOn (hpath.definition73AssembledTrajectory labels state.1 state.2)
      (labels (M.lineOfEdge edge)) (definition73OvSegmentTimeCell state.2 segment) := by
  apply particleFreeFlightOn_iff_exists_freeTransport.mpr
  refine ⟨state.1 edge, ?_⟩
  intro query cell
  exact hpath.definition73AssembledTrajectory_of_mem_ovSegmentTimeCell
    labels presentations epsilon state hregular horder segment edge member query cell

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
