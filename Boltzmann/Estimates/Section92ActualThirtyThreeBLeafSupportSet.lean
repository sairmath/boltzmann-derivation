module

public import Boltzmann.Estimates.Section92ThirtyThreeBStepKernelMass
public import Boltzmann.Estimates.Section92ActualThirtyThreeBPrefixSeparation

/-!
# The Proposition 9.3(2) support set of a `{33B}` leaf and the step-kernel mass

Locked arXiv:2408.07818v3, Proposition 9.3(2) with the lower gaps (9.23)
(printed pp. 78–82) and the velocity caps of the bounded sector (9.68)–(9.70)
(p. 88).

The pointwise Proposition 9.3(2) bound of a `{33B}` leaf kernel is stated for
unit tests supported in the velocity caps, the leaf's time domain and the
(9.23) clock and velocity gaps of the leaf's two atoms. `leafSupportSet` is
exactly that set, at the leaf's own atom pair `TwoSidedLeaf.atomPair`; it is
measurable (`measurableSet_leafSupportSet`). A parent set read through the
fixed-output reader has, under the `{33B}` step kernel, the leaf kernel's mass
of the leaf set (`Section92ThirtyThreeBStepKernelMass.stepKernel_leafReader_preimage`),
so a leaf-kernel bound for the indicator of `leafSupportSet` bounds the step
kernel's mass of its reader preimage, with the leaf's epsilon factor
(`stepKernel_leafSupport_mass_le`).

Nonclaims: no density bound is proved here; the leaf-kernel bound is the
hypothesis `leafMass`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeBLeafSupportSet

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MixedFixedRootComposition MixedFixedRootComposition.ThirtyThreeB
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open Section92ActualThirtyThreeBPrefixSeparation
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- **The Proposition 9.3(2) support set of a `{33B}` leaf**: every edge velocity
capped, the clocks in the leaf's time domain, and the (9.23) clock gap of the
leaf's two atoms together with the velocity gap of any two distinct edges at
every atom. -/
def leafSupportSet {L : MoleculeData} {lwf : L.WellFormed} (leaf : TwoSidedLeaf L lwf)
    (d : ℕ) (epsilon cap : ℝ) (tau : PositiveLayerWidth) :
    Set (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  {state | (∀ edge : L.incidence.Edge, ‖(state.1 edge).2‖ ≤ cap) ∧
    state.2 ∈ definition73RealAssociatedTimeDomain L.layers tau ∧
    epsilon ^ RawIncidence.upsilon d ≤
      |state.2 (TwoSidedLeaf.atomPair leaf).1 - state.2 (TwoSidedLeaf.atomPair leaf).2| ∧
    ∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge), edge ≠ edge' →
      (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
      (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
      epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖}

theorem measurableSet_leafSupportSet {L : MoleculeData} {lwf : L.WellFormed}
    (leaf : TwoSidedLeaf L lwf) (epsilon cap : ℝ) (tau : PositiveLayerWidth) :
    MeasurableSet (leafSupportSet leaf d epsilon cap tau) := by
  have velocity : ∀ edge : L.incidence.Edge,
      Measurable fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
        (state.1 edge).2 :=
    fun edge => measurable_snd.comp ((measurable_pi_apply edge).comp measurable_fst)
  have clock : ∀ atom : L.incidence.Atom,
      Measurable fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
        state.2 atom :=
    fun atom => (measurable_pi_apply atom).comp measurable_snd
  have capped : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
      ∀ edge : L.incidence.Edge, ‖(state.1 edge).2‖ ≤ cap} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun edge =>
      measurableSet_le (velocity edge).norm measurable_const
  have domain : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
      state.2 ∈ definition73RealAssociatedTimeDomain L.layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain L.layers tau).preimage measurable_snd
  have gap : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
      epsilon ^ RawIncidence.upsilon d ≤
        |state.2 (TwoSidedLeaf.atomPair leaf).1 - state.2 (TwoSidedLeaf.atomPair leaf).2|} :=
    measurableSet_le measurable_const
      (((clock (TwoSidedLeaf.atomPair leaf).1).sub (clock (TwoSidedLeaf.atomPair leaf).2)).abs)
  have gaps : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
      ∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge), edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun atom => MeasurableSet.iInter fun edge =>
      MeasurableSet.iInter fun edge' => ?_
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((velocity edge).sub (velocity edge')).norm
  exact capped.inter (domain.inter (gap.inter gaps))

variable {data : MoleculeData} {wf : data.WellFormed} {selection : Finset data.incidence.Atom}

/-- **The step-kernel mass of the reader preimage of the support set**, from a
leaf-kernel bound on the indicator of the support set, with the leaf's own
epsilon factor. -/
theorem stepKernel_leafSupport_mass_le (full : data.IsFull)
    (leaf : TwoSidedLeaf (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    {epsilon : ℝ} (he : 0 < epsilon) (cap : ℝ) (tau : PositiveLayerWidth) (M : ℝ≥0∞)
    (leafMass : ∀ pair : PhasePoint d × PhasePoint d,
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf selection false).incidence epsilon) *
        ∫⁻ state, (leafSupportSet leaf d epsilon cap tau).indicator 1 state
          ∂leaf.kernel d epsilon pair ≤ M)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wf selection false).incidence epsilon) *
      leaf.stepKernel full d epsilon free
        (leafReader data wf selection d ⁻¹' leafSupportSet leaf d epsilon cap tau) ≤ M := by
  rw [Section92ThirtyThreeBStepKernelMass.stepKernel_leafReader_preimage full leaf he _
    (measurableSet_leafSupportSet leaf epsilon cap tau) free,
    ← lintegral_indicator_one (measurableSet_leafSupportSet leaf epsilon cap tau)]
  exact leafMass _

end

end Boltzmann.Estimates.Section92ActualThirtyThreeBLeafSupportSet
