module

public import Boltzmann.Molecule.Definition73BackwardPrefixReadback
public import Boltzmann.Molecule.Definition73GrowingHistorySuffixRetention
public import Boltzmann.Molecule.Definition73IntermediateAnchorKernel

/-!
# Direct every-input readback of intermediate and anchored regular fibers

The actual backward prefix reads back EVERY supplied live configuration.
The actual suffix retains EVERY supplied earlier history almost everywhere
in its genuine fiber. Combining these two pointwise-in-input facts and the
exact terminal count/raw charts proves readback for EVERY intermediate
regular raw-state fiber. No native-volume joint equality is used.

The constructed single-phase anchored kernel retains its selected phase
through its identity factor, integrates the genuine spectator-volume
block, and then uses that every-live-input raw-fiber readback. Its actual
selected frontier edge therefore reads back EVERY supplied phase almost
everywhere in that anchored fiber, not merely for almost every parameter.

Every real radius and natural dimension are allowed, including zero and
terminal split counts, zero fibers and empty spectator carriers. The
derived anchor marginal is actual fiber mass times Dirac, with zero and
infinite mass unchanged. No positivity, normalization, physical acceptance,
arbitrary fixed-end conditioning or global cut identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IntermediateFiberReadback

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixJoint RegularJointBackwardAssembly
open GrowingHistorySuffixFactorization BackwardPrefixFutureJoint
open BackwardPrefixReadback GrowingHistorySuffixRetention
open SingleLineNativeSplit IntermediateRegularSource IntermediateAnchorKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "History" => Definition73GrowingHistoryPrefix d M M.atomCount
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M

private theorem intermediateTerminalHistoryKernel_ae_live_readback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) (live : Lines) :
    ∀ᵐ history ∂intermediateTerminalHistoryKernel
      schedule hpath presentations epsilon start hstart live,
      schedule.definition73GrowingLivePhaseReader hpath presentations start hstart
        (definition73GrowingHistoryTruncation hstart history) = live := by
  let remaining := M.atomCount - start
  have hbound : start + remaining ≤ M.atomCount := by dsimp [remaining]; omega
  let countChart := terminalSuffixHistoryEquiv (d := d) (M := M) start hstart
  let read := schedule.definition73GrowingLivePhaseReader (d := d)
    hpath presentations start hstart
  have hread : Measurable read :=
    schedule.measurable_definition73GrowingLivePhaseReader hpath presentations start hstart
  have hterminal : Measurable (fun history : History =>
      read (definition73GrowingHistoryTruncation hstart history)) :=
    hread.comp (measurable_definition73GrowingHistoryTruncation hstart)
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hpath presentations epsilon start hstart
  letI := isSFiniteKernel_growingHistorySuffixKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  rw [intermediateTerminalHistoryKernel,
    Kernel.map_apply _ countChart.measurable, Kernel.map_apply _ measurable_snd]
  apply (ae_map_iff countChart.measurable.aemeasurable
    (measurableSet_eq_fun hterminal measurable_const)).mpr
  have hcountRead : Measurable
      (fun history : Definition73GrowingHistoryPrefix d M (start + remaining) =>
        read (definition73GrowingHistoryTruncation hstart (countChart history))) :=
    hterminal.comp countChart.measurable
  apply (ae_map_iff measurable_snd.aemeasurable
    (measurableSet_eq_fun hcountRead measurable_const)).mpr
  change ∀ᵐ pair ∂backwardPrefixFutureKernel
    schedule hpath presentations epsilon start remaining hbound live,
    read (definition73GrowingHistoryTruncation hstart (countChart pair.2)) = live
  unfold backwardPrefixFutureKernel
  apply Kernel.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (hcountRead.comp measurable_snd) measurable_const)
  filter_upwards [backwardPrefixKernel_ae_live_readback
    schedule hpath presentations epsilon start hstart live] with earlier hearlier
  change ∀ᵐ later ∂growingHistorySuffixKernel
    schedule hpath presentations epsilon start remaining hbound earlier,
    read (definition73GrowingHistoryTruncation hstart (countChart later)) = live
  filter_upwards [ae_growingHistorySuffixKernel_truncate
    schedule hpath presentations epsilon start remaining hbound earlier] with later hlater
  rw [terminalSuffixHistoryEquiv_truncate, hlater]
  exact hearlier

/-- At EVERY supplied live configuration, the actual reconstructed raw
fiber reads that same configuration on all original scheduled frontier
edges. This follows from the explicit fiber construction, not an ambient
almost-everywhere disintegration statement. -/
theorem intermediateRegularStateKernel_ae_frontier_readback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) (live : Lines) :
    ∀ᵐ state ∂intermediateRegularStateKernel
      schedule hpath presentations epsilon start hstart live,
      (fun line => state.1
        (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart line)) =
        live := by
  have hfrontier : Measurable (fun state : State => fun line => state.1
      (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart line)) := by
    fun_prop
  rw [intermediateRegularStateKernel, Kernel.map_apply _
    (terminalStateMeasurableEquiv schedule hpath presentations).measurable]
  apply (ae_map_iff
    (terminalStateMeasurableEquiv schedule hpath presentations).measurable.aemeasurable
    (measurableSet_eq_fun hfrontier measurable_const)).mpr
  filter_upwards [intermediateTerminalHistoryKernel_ae_live_readback
    schedule hpath presentations epsilon start hstart live] with history hhistory
  exact (intermediateLive_eq_originalFrontier
    schedule hpath presentations start hstart history).symm.trans hhistory

/-- EVERY supplied anchor phase is read back on the SAME selected original
frontier edge under its actual anchored fiber. The identity/spectator input
factor and every-live raw-fiber theorem are used directly. -/
theorem anchoredRawKernel_ae_frontier_readback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) (selected : M.Line) (phase : PhasePoint d) :
    ∀ᵐ state ∂anchoredRawKernel
      schedule hpath presentations epsilon start hstart selected phase,
      state.1 (schedule.definition73ScheduledFrontierEdges
        hpath presentations start hstart selected) = phase := by
  letI := isSFiniteKernel_intermediateRegularStateKernel (d := d)
    schedule hpath presentations epsilon start hstart
  letI : SigmaFinite (volume : Measure
      ({line : M.Line // line ≠ selected} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have hfrontier : Measurable (fun state : State => state.1
      (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart selected)) := by
    fun_prop
  have hphase : ∀ᵐ coordinates ∂(Kernel.id ×ₖ
      Kernel.const (PhasePoint d)
        (volume : Measure ({line : M.Line // line ≠ selected} → PhasePoint d))) phase,
      coordinates.1 = phase := by
    rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
    apply (ae_map_iff measurable_prodMk_left.aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_const)).mpr
    exact Filter.Eventually.of_forall (fun _ => rfl)
  rw [anchoredRawKernel]
  apply Kernel.ae_comp_of_ae_ae (measurableSet_eq_fun hfrontier measurable_const)
  filter_upwards [hphase] with coordinates hcoordinates
  change ∀ᵐ state ∂intermediateRegularStateKernel
    schedule hpath presentations epsilon start hstart
      (assembleLinePhase selected coordinates.1 coordinates.2),
    state.1 (schedule.definition73ScheduledFrontierEdges
      hpath presentations start hstart selected) = phase
  filter_upwards [intermediateRegularStateKernel_ae_frontier_readback
    schedule hpath presentations epsilon start hstart
      (assembleLinePhase selected coordinates.1 coordinates.2)] with state hstate
  have same := congrFun hstate selected
  rw [assembleLinePhase_selected, hcoordinates] at same
  exact same

/-- The actual anchor marginal is ACTUAL mass times Dirac at its supplied
phase. Zero and infinite fiber mass remain unchanged; no probability or
unit-mass assertion is made. -/
theorem anchoredRawKernel_map_frontier
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) (selected : M.Line) (phase : PhasePoint d) :
    (anchoredRawKernel schedule hpath presentations epsilon start hstart selected phase).map
      (fun state : State => state.1 (schedule.definition73ScheduledFrontierEdges
        hpath presentations start hstart selected)) =
      (anchoredRawKernel schedule hpath presentations epsilon start hstart selected phase
        Set.univ) • Measure.dirac phase := by
  calc
    _ = (anchoredRawKernel schedule hpath presentations epsilon start hstart selected phase).map
        (fun _ => phase) :=
      Measure.map_congr (anchoredRawKernel_ae_frontier_readback
        schedule hpath presentations epsilon start hstart selected phase)
    _ = _ := Measure.map_const _ phase

end

end Boltzmann.Molecule.IntermediateFiberReadback
