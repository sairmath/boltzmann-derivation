module

public import Boltzmann.Estimates.Prop1217ActualConditionalHistoryContact
public import Boltzmann.Molecule.Definition73IntermediateRegularSource
public import Boltzmann.Molecule.ActualCutTreeRegularContact

/-!
# Genuine original and terminal contact in every intermediate native fiber

The actual backward-prefix/future law is transported through its literal
terminal count chart and complete original-state chart. Every supplied live
tuple has original contact support, including all C/O atoms and signed
clocks. The same actual tree therefore has simultaneous genuine terminal
contacts inside each such fiber, at its own causal fixed parameters.

This uses the constructed conditional source at each input, not a trace of
an ordinary-volume AE identity. Its future mass remains unnormalized.
It prepares the native Three rest integral; general mixed-fixed source
factorization and physical acceptance remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open BackwardPrefixContactSupport BackwardPrefixJoint BackwardPrefixFutureJoint
open IntermediateRegularSource RegularJointBackwardAssembly GrowingHistorySuffixFactorization
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private def nativeHistoryCast {count total : ℕ} (same : count = total) :
    Definition73GrowingHistoryPrefix d M count ≃ᵐ
      Definition73GrowingHistoryPrefix d M total := by
  subst total
  exact MeasurableEquiv.refl _

private theorem count_transport_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count total : ℕ) (same : count = total)
    (hcount : count ≤ M.atomCount) (htotal : total ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (contact : history ∈ prefixContactSet schedule hpath p epsilon count hcount) :
    nativeHistoryCast same history ∈
        prefixContactSet schedule hpath p epsilon total htotal := by
  subst total
  exact contact

private theorem measurable_allContact
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun atom => (p atom).measurableSet_definition73RegularContactStateSet epsilon

/-- Every literal intermediate live input has genuine original contact
inside its independently constructed backward-prefix/full-future source. -/
theorem q1217_actual_intermediate_native_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount)
    (live : Definition73LinePhaseConfiguration d M) :
    ∀ᵐ state ∂intermediateRegularStateKernel schedule hpath p epsilon start hstart live,
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon := by
  let countChart := terminalSuffixHistoryEquiv (d := d) (M := M) start hstart
  let rawChart := terminalStateMeasurableEquiv (d := d) schedule hpath p
  let regular := {state : Definition73AllEdgeRealAssociatedVariables d M |
    ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon}
  have measurableRegular : MeasurableSet regular := measurable_allContact p epsilon
  rw [intermediateRegularStateKernel, Kernel.map_apply _ rawChart.measurable]
  apply (ae_map_iff rawChart.measurable.aemeasurable measurableRegular).mpr
  rw [intermediateTerminalHistoryKernel, Kernel.map_apply _ countChart.measurable,
    Kernel.map_apply _ measurable_snd]
  apply (ae_map_iff countChart.measurable.aemeasurable
    (measurableRegular.preimage rawChart.measurable)).mpr
  apply (ae_map_iff measurable_snd.aemeasurable
    ((measurableRegular.preimage rawChart.measurable).preimage countChart.measurable)).mpr
  filter_upwards [q1217_actual_conditional_history_contact schedule hpath p he
    start (M.atomCount - start) (by omega) live] with pair hpair
  have fullContact : countChart pair.2 ∈
      prefixContactSet schedule hpath p epsilon M.atomCount le_rfl :=
    count_transport_contact schedule hpath p epsilon (start + (M.atomCount - start))
      M.atomCount (Nat.add_sub_of_le hstart) (by omega) le_rfl pair.2 hpair.2
  exact terminalState_mem_regularContactStateSet_of_prefixContact
    schedule hpath p epsilon (countChart pair.2) fullContact

/-- The SAME actual tree receives original contact from every intermediate
conditional fiber; the terminal fixed tuples remain its actual causal reads. -/
theorem q1217_actual_intermediate_terminal_contact
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ data.incidence.atomCount)
    (live : Definition73LinePhaseConfiguration d data.incidence) :
    ∀ᵐ state ∂intermediateRegularStateKernel schedule wf.linePathWellFormed p epsilon
        start hstart live,
      ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
        terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal ∈
            (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon := by
  filter_upwards [q1217_actual_intermediate_native_contact schedule wf.linePathWellFormed p he
    start hstart live] with state contact
  exact terminal_regularContact_of_allEdge tree d p epsilon state contact

end

end Boltzmann.HardSphere
