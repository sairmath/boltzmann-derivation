module

public import Boltzmann.Molecule.Definition73AssembledAssociatedReduction
public import Boltzmann.Molecule.AssociatedReductionClockOrigin

/-!
# Original coordinates recovered from the actual assembled reduction

Locked source: arXiv:2408.07818v3, Definition 3.8, Definition 3.22,
Remark 3.24 and Remark 7.4(1), printed pages 28, 32--33 and 64--67.
The reduction constructed from a complete regular C-state uses the
simultaneous inverse clock change: original atom times minus the local
origin and original edge phases transported forward by that origin.
Reading its existing absolute-clock coordinates reverses that change.
The phase proof reads the actual represented piece of the original edge's
canonical maximal ov-segment. The proved C-only segment equivalence cancels
its chosen representative before the free-transport group law is applied.
All original edges, including fixed, free and empty ends, are retained.

The original molecule, labels, presentations, complete state and all
constructor hypotheses remain literal. Time injectivity is explicit;
it is not inferred from the whole partial-order domain D. No prescribed
governing trajectory, bottom-label alignment, physical indicator, printed
minus input-weight identity or Proposition 7.5 conclusion is asserted.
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
variable (hC : data.incidence.IsCMolecule)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
variable (hinjective : Function.Injective state.2)

/-- The actual reduction's existing absolute-clock edge-phase reader
recovers the entire original phase tuple. The chosen maximal segment and
its actual represented piece are eliminated by their proved readers,
not by a supplied phase or particle alignment. -/
theorem definition73AssembledAssociatedReduction_absoluteClockEdgePhase :
    (hWF.definition73AssembledAssociatedReduction hd hlowest labels presentations tau
      hepsilon state hC hregular hD hinjective).absoluteClockEdgePhase = state.1 := by
  funext edge
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let reduction := hWF.definition73AssembledAssociatedReduction hd hlowest labels
    presentations tau hepsilon state hC hregular hD hinjective
  have representative : hC.cSkeletonEdgeEquivEdge
      (data.incidence.maximalOvSegmentOf edge) = edge :=
    hC.cSkeletonEdgeEquivEdge.apply_symm_apply edge
  have localPhase : reduction.localClockEdgePhase edge =
      Kinetic.freeTransport origin (state.1 edge) := by
    have actual := (hWF.definition73AssembledAssociatedReduction_segmentPieceEquiv_spec
      hd hlowest labels presentations tau hepsilon state hC hregular hD hinjective
      (data.incidence.maximalOvSegmentOf edge)).2.2
    change reduction.localClockEdgePhase edge = Kinetic.freeTransport origin
      (state.1 (hC.cSkeletonEdgeEquivEdge (data.incidence.maximalOvSegmentOf edge))) at actual
    simpa only [representative] using actual
  change Kinetic.freeTransport (-origin) (reduction.localClockEdgePhase edge) = state.1 edge
  rw [localPhase, ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

/-- The existing absolute-clock atom-time reader of the actual constructed
reduction recovers every original real atom time, without a clamp or a
replacement time carrier. -/
theorem definition73AssembledAssociatedReduction_absoluteClockAtomTimes :
    (hWF.definition73AssembledAssociatedReduction hd hlowest labels presentations tau
      hepsilon state hC hregular hD hinjective).absoluteClockAtomTimes = state.2 := by
  funext atom
  change ((hWF.definition73AssembledAssociatedReduction hd hlowest labels presentations tau
      hepsilon state hC hregular hD hinjective).events.eventTime atom : ℝ) +
    ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) = state.2 atom
  rw [hWF.definition73AssembledAssociatedReduction_eventTime hd hlowest labels
    presentations tau hepsilon state hC hregular hD hinjective atom]
  exact sub_add_cancel _ _

end

end Boltzmann.Molecule.MoleculeData.WellFormed
