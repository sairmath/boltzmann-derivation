module

public import Boltzmann.Molecule.Definition73AssembledOvSegmentFreeFlight
public import Boltzmann.Molecule.Definition73OvSegmentTimeCellConnected
public import Boltzmann.Molecule.Definition73TimeCellHorizon
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# Actual linear pieces on the original maximal ov-segment cells

Locked source: arXiv:2408.07818v3, Definitions 3.1(4), 3.7--3.8,
equation (7.4) and Remark 7.4(1), printed pages 26--28 and 64--65.
For a regular C/O state with strictly ordered parent times in the closed
nonnegative horizon, the literal union cell of each original maximal
ov-segment constructs an actual trajectory linear piece. Nonemptiness,
order connectedness, closure meeting the horizon and the full free-flight
law are all proved from the original molecule and state.

Any original member edge supplies its actual normalized particle and phase.
The virtual phase of the constructed piece is proved equal to that original
edge phase, using a real point of its nonempty cell and injectivity of free
transport. No phase alignment or piece existence is assumed. Global carriers
are not truncated; zero-time incoming and horizon-time outgoing cells remain.

Both atom kinds and all end statuses are retained. This construction does
not yet assert maximality, a bijection with all maximal pieces, a full
associated reduction, or the prescribed physical-indicator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual untruncated linear piece carried by an original ov-segment.
Every field is derived, with an arbitrary actual member edge as representative. -/
def definition73AssembledOvSegmentLinearPiece
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (horizon : ℝ≥0)
    (htimes : ∀ atom, 0 ≤ state.2 atom ∧ state.2 atom ≤ (horizon : ℝ))
    (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1) :
    TrajectoryLinearPiece
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon where
  particle := labels (M.lineOfEdge edge)
  times := definition73OvSegmentTimeCell state.2 segment
  nonempty := (hpath.nonempty_and_closureMeetsHorizon_definition73OvSegmentTimeCell
    state.2 horder horizon htimes segment).1
  ordConnected := hpath.ordConnected_definition73OvSegmentTimeCell state.2 horder segment
  closureMeetsHorizon :=
    (hpath.nonempty_and_closureMeetsHorizon_definition73OvSegmentTimeCell
      state.2 horder horizon htimes segment).2
  freeFlight := hpath.particleFreeFlightOn_definition73OvSegmentTimeCell
    labels presentations epsilon state hregular horder segment edge member

/-- Exact particle, entire carrier and original virtual phase of the actual
constructed segment piece; the phase equality is derived on its nonempty cell. -/
theorem definition73AssembledOvSegmentLinearPiece_spec
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (horizon : ℝ≥0)
    (htimes : ∀ atom, 0 ≤ state.2 atom ∧ state.2 atom ≤ (horizon : ℝ))
    (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1) :
    let piece := hpath.definition73AssembledOvSegmentLinearPiece labels presentations
      epsilon state hregular horder horizon htimes segment edge member
    piece.particle = labels (M.lineOfEdge edge) ∧
      piece.times = definition73OvSegmentTimeCell state.2 segment ∧
      piece.virtualPhase = state.1 edge := by
  let piece := hpath.definition73AssembledOvSegmentLinearPiece labels presentations
    epsilon state hregular horder horizon htimes segment edge member
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨query, cell⟩ := piece.nonempty
  have actual := piece.eq_freeTransport_virtualPhase cell
  have original := hpath.definition73AssembledTrajectory_of_mem_ovSegmentTimeCell
    labels presentations epsilon state hregular horder segment edge member query cell
  apply (Kinetic.freeTransportEquiv (query : ℝ)).injective
  exact actual.symm.trans original

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
