module

public import Boltzmann.Estimates.Section92ActualCanonicalNodeStepsB

/-!
# The leaf state of a `{33B}` node on the support of the extended fold

Locked arXiv:2408.07818v3, Proposition 9.3(2) (printed pp. 78–82) and the
velocity cap of the bounded sector (9.68)–(9.70).

The leaf state of a `{33B}` node is the fixed-output reading `leafReader` of
the parent state. A `{33B}` leaf has no empty edge (`TwoSidedLeaf.noEmpty`),
so every leaf edge is read at a port of the parent and the leaf state is
capped with the parent (`leafReader_capped`); its clocks are the parent's
clocks at the same atoms (`leafReader_time`). These are the support facts
through which the pointwise Proposition 9.3(2) bound of the leaf kernel pays
the `{33B}` node of the extended fold.

Nonclaims: no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeBLeafSupport

open Classical MeasureTheory Boltzmann.Molecule
open MixedFixedRootComposition MixedFixedRootComposition.ThirtyThreeB
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputFactors RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualProfileCutTree.P818

noncomputable section

/-- A `{33B}` leaf has no empty edge. -/
theorem TwoSidedLeaf.noEmpty {L : MoleculeData} {lwf : L.WellFormed}
    (leaf : TwoSidedLeaf L lwf) (edge : L.incidence.Edge) :
    L.incidence.edgeForm edge ≠ .emptyEnd := by
  cases leaf with
  | serial g =>
      cases g with
      | bothSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
          secondBond fixed_shape noEmpty hCF hCG => exact noEmpty edge
      | topSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
          secondBond fixed_shape noEmpty hCF hCG => exact noEmpty edge
      | bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
          secondBond fixed_shape noEmpty hCF hCG => exact noEmpty edge
  | nonserial g => exact g.noEmpty edge

variable {d : ℕ} {data : MoleculeData} {wf : data.WellFormed}
  {selection : Finset data.incidence.Atom}

/-- **The leaf state is capped with the parent.** -/
theorem leafReader_capped
    (leaf : TwoSidedLeaf (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (epsilon cap : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (capped : ∀ edge, ‖(state.1 edge).2‖ ≤ cap)
    (edge : (generalCutOutputData data wf selection false).incidence.Edge) :
    ‖((leafReader data wf selection d state).1 edge).2‖ ≤ cap :=
  Section92ActualCanonicalNodeStepsB.output_edge_capped data wf selection false d epsilon cap
    state regular capped edge (TwoSidedLeaf.noEmpty leaf edge)

/-- **The leaf clocks are the parent clocks** at the same atoms. -/
theorem leafReader_time
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : (generalCutOutputData data wf selection false).incidence.Atom) :
    (leafReader data wf selection d state).2 atom =
      state.2 (outputAtomEmbedding data wf selection false atom) := by
  unfold leafReader
  rw [generalCutOutputState_time]
  rfl

end

end Boltzmann.Estimates.Section92ActualThirtyThreeBLeafSupport
