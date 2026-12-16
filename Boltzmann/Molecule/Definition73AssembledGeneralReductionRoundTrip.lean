module

public import Boltzmann.Molecule.Definition73AssembledGeneralAssociatedReduction
public import Boltzmann.Molecule.AssociatedReductionClockOrigin

/-!
# Complete original coordinates recovered from the general assembled reduction

Locked source: arXiv:2408.07818v3, Definition 3.8, Definition 3.22,
Remark 3.24 and Remark 7.4(1), printed pages 28, 32--33 and 64--67.
The actual general C/O reduction is constructed on the simultaneous
inverse clock change: original edge phases transported forward by the
local origin, and original real atom times minus that origin. Its existing
absolute-clock readers recover the complete original phase and time tuples.

Each original edge belongs to its canonical original maximal ov-segment.
The actual reduction's piece reader applies to that very member edge, even
when its segment has many O-serial edges. No singleton-segment, C-only or
arbitrary representative-identification theorem is used. The inverse free
transport and real time translation then cancel literally.

All original edges and both atom kinds are retained, including fixed,
free and empty ends. Complete regularity, the original whole time domain,
dimension and lowest-layer bounds, and explicit time injectivity remain.
There is no assumed coordinate alignment, prescribed trajectory identity,
physical-indicator equality, literal-minus input-weight identity or
Proposition 7.5 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}
variable (hWF : data.WellFormed) (hd : 2 ≤ d)
variable (hlowest : 1 ≤ data.layers.bounds.ellLo)
variable (labels : NormalizedLineLabeling data.incidence)
variable (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
variable (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
variable (hinjective : Function.Injective state.2)

/-- The entire original edge-phase tuple is recovered through actual
membership in its original ov-segments and the proved piece-phase reader. -/
theorem definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase :
    (hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels presentations tau
      hepsilon state hregular hD hinjective).absoluteClockEdgePhase = state.1 := by
  funext edge
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let reduction := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
    presentations tau hepsilon state hregular hD hinjective
  have localPhase : reduction.localClockEdgePhase edge =
      Kinetic.freeTransport origin (state.1 edge) := by
    have actual := (hWF.definition73AssembledGeneralAssociatedReduction_segmentPieceEquiv_spec
      hd hlowest labels presentations tau hepsilon state hregular hD hinjective
      (data.incidence.maximalOvSegmentOf edge) edge
      (data.incidence.mem_maximalOvSegmentOf edge)).2.2
    change reduction.localClockEdgePhase edge =
      Kinetic.freeTransport origin (state.1 edge) at actual
    exact actual
  change Kinetic.freeTransport (-origin) (reduction.localClockEdgePhase edge) = state.1 edge
  rw [localPhase, ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

/-- Every original real atom time, of either original kind, is recovered
by the actual event-time reader and the exact absolute-clock translation. -/
theorem definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes :
    (hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels presentations tau
      hepsilon state hregular hD hinjective).absoluteClockAtomTimes = state.2 := by
  funext atom
  change ((hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels presentations tau
      hepsilon state hregular hD hinjective).events.eventTime atom : ℝ) +
    ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) = state.2 atom
  rw [hWF.definition73AssembledGeneralAssociatedReduction_eventTime hd hlowest labels
    presentations tau hepsilon state hregular hD hinjective atom]
  exact sub_add_cancel _ _

end

end Boltzmann.Molecule.MoleculeData.WellFormed
