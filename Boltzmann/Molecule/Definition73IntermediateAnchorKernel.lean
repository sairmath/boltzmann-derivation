module

public import Boltzmann.Molecule.Definition73SingleLineNativeSplit
public import Boltzmann.Molecule.Definition73IntermediateRegularSource

/-!
# One actual intermediate-frontier phase anchoring the complete regular source

At any bounded count in the original schedule, select one ORIGINAL line.
Its phase is the phase on that line's ACTUAL scheduled frontier edge. The
anchored kernel integrates native volume on every other original line,
assembles the full live configuration through the exact one-line chart,
then runs the genuine constructed intermediate regular raw-state kernel.

The resulting joint identity concerns the EXISTING scheduled regular source
and keeps the selected frontier phase alongside its ENTIRE raw state. No
raw edge phase or atom time is discarded. All spectator coordinates remain
in the actual intermediate-kernel input, not an independent substitute law.
The same arbitrary joint test is used before and after native splitting.

The explicit kernel and its fiber formula allow every real radius and
dimension, zero/terminal split counts and an empty spectator carrier.
Positive radius/dimension enter only the established actual intermediate
source theorem. No marginal equality, support certificate, normalized
fiber or arbitrary line-independent joint source is assumed. Identifying
this frontier with the affected segment anchor, multiple-anchor gluing,
unrestricted Delta and the global cut identity are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IntermediateAnchorKernel

open Classical MeasureTheory ProbabilityTheory
open SingleLineNativeSplit IntermediateRegularSource
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M

/-- Integrate the literal complementary line-volume block, followed by
the genuine intermediate raw-state kernel at the exactly assembled live
configuration. Its output retains every raw edge phase and atom time. -/
def anchoredRawKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) (selected : M.Line) :
    Kernel (PhasePoint d) State :=
  ((intermediateRegularStateKernel schedule hpath presentations epsilon start hstart).comap
    (fun coordinates : PhasePoint d × ({line : M.Line // line ≠ selected} → PhasePoint d) =>
      assembleLinePhase selected coordinates.1 coordinates.2)
    (measurable_assembleLinePhase selected)) ∘ₖ
      (Kernel.id ×ₖ Kernel.const (PhasePoint d)
        (volume : Measure ({line : M.Line // line ≠ selected} → PhasePoint d)))

theorem isSFiniteKernel_anchoredRawKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) (selected : M.Line) :
    IsSFiniteKernel (anchoredRawKernel (d := d)
      schedule hpath presentations epsilon start hstart selected) := by
  letI := isSFiniteKernel_intermediateRegularStateKernel (d := d)
    schedule hpath presentations epsilon start hstart
  letI : SigmaFinite (volume : Measure
      ({line : M.Line // line ≠ selected} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  unfold anchoredRawKernel
  infer_instance

/-- Exact unnormalized formula at EVERY supplied selected phase. The
original spectator-volume block and actual raw fibers are both retained. -/
theorem lintegral_anchoredRawKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) (selected : M.Line) (phase : PhasePoint d)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ state, F state ∂anchoredRawKernel
      schedule hpath presentations epsilon start hstart selected phase) =
      ∫⁻ spectators : ({line : M.Line // line ≠ selected} → PhasePoint d),
        ∫⁻ state, F state ∂intermediateRegularStateKernel
          schedule hpath presentations epsilon start hstart
            (assembleLinePhase selected phase spectators) := by
  letI := isSFiniteKernel_intermediateRegularStateKernel (d := d)
    schedule hpath presentations epsilon start hstart
  letI : SigmaFinite (volume : Measure
      ({line : M.Line // line ≠ selected} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  rw [anchoredRawKernel, Kernel.lintegral_comp _ _ _ hF]
  exact Kernel.lintegral_id_prod hF.lintegral_kernel
    (Kernel.const (PhasePoint d)
      (volume : Measure ({line : M.Line // line ≠ selected} → PhasePoint d))) phase

/-- The existing regular source jointly retains its ACTUAL selected
intermediate frontier phase and its ENTIRE raw state. Native phase volume
appears by proved full-source reversal and exact one-line splitting only. -/
theorem regularJointMeasure_anchor_joint_eq_anchoredRawKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount) (selected : M.Line) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
      (fun state : State =>
        (state.1 (schedule.definition73ScheduledFrontierEdges
          hpath presentations start hstart selected), state)) =
      (volume : Measure (PhasePoint d)) ⊗ₘ
        anchoredRawKernel schedule hpath presentations epsilon start hstart selected := by
  let kernel := intermediateRegularStateKernel (d := d)
    schedule hpath presentations epsilon start hstart
  letI : IsSFiniteKernel kernel := isSFiniteKernel_intermediateRegularStateKernel
    schedule hpath presentations epsilon start hstart
  letI := isSFiniteKernel_anchoredRawKernel (d := d)
    schedule hpath presentations epsilon start hstart selected
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have hgraph : Measurable (fun state : State =>
      (state.1 (schedule.definition73ScheduledFrontierEdges
        hpath presentations start hstart selected), state)) := by fun_prop
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have hfull : Measurable (fun pair : Lines × State => Q (pair.1 selected, pair.2)) :=
    hQ.comp (((measurable_pi_apply selected).comp measurable_fst).prodMk measurable_snd)
  have htest : Measurable (fun live : Lines =>
      ∫⁻ state, Q (live selected, state) ∂kernel live) :=
    hfull.lintegral_kernel_prod_right' (κ := kernel)
  rw [lintegral_map hQ hgraph]
  calc
    _ = ∫⁻ live : Lines, ∫⁻ state, Q (live selected, state) ∂kernel live :=
      lintegral_regularJointMeasure_eq_intermediateRegularStateKernel
        schedule hpath presentations hd he start hstart hfull
    _ = ∫⁻ phase : PhasePoint d,
        ∫⁻ spectators : ({line : M.Line // line ≠ selected} → PhasePoint d),
          ∫⁻ state, Q (phase, state)
            ∂kernel (assembleLinePhase selected phase spectators) := by
      simpa only [assembleLinePhase_selected] using
        (lintegral_nativeLines_eq_selected_spectators selected htest)
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ state, Q (phase, state)
        ∂anchoredRawKernel schedule hpath presentations epsilon start hstart selected phase := by
      apply lintegral_congr
      intro phase
      exact (lintegral_anchoredRawKernel
        schedule hpath presentations epsilon start hstart selected phase
        (hQ.comp (measurable_const.prodMk measurable_id))).symm
    _ = _ := (Measure.lintegral_compProd hQ).symm

/-- SAME arbitrary measurable joint test of the actual selected frontier
phase and all original raw coordinates, with no factorization restriction. -/
theorem lintegral_regularJointMeasure_eq_anchoredRawKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount) (selected : M.Line)
    {Q : PhasePoint d × State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q
      (state.1 (schedule.definition73ScheduledFrontierEdges
        hpath presentations start hstart selected), state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ state, Q (phase, state)
        ∂anchoredRawKernel schedule hpath presentations epsilon start hstart selected phase := by
  letI := isSFiniteKernel_anchoredRawKernel (d := d)
    schedule hpath presentations epsilon start hstart selected
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have hgraph : Measurable (fun state : State =>
      (state.1 (schedule.definition73ScheduledFrontierEdges
        hpath presentations start hstart selected), state)) := by fun_prop
  rw [← lintegral_map hQ hgraph,
    regularJointMeasure_anchor_joint_eq_anchoredRawKernel
      schedule hpath presentations hd he start hstart selected,
    Measure.lintegral_compProd hQ]

/-- Forgetting only the duplicated selected frontier coordinate gives
the exact existing regular raw source; every raw coordinate remains. -/
theorem regularJointMeasure_eq_anchoredRawKernel_comp
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount) (selected : M.Line) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
      anchoredRawKernel schedule hpath presentations epsilon start hstart selected ∘ₘ
        (volume : Measure (PhasePoint d)) := by
  letI := isSFiniteKernel_anchoredRawKernel (d := d)
    schedule hpath presentations epsilon start hstart selected
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have hfrontier : Measurable (fun state : State => state.1
      (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart selected)) := by
    fun_prop
  have same := congrArg Measure.snd
    (regularJointMeasure_anchor_joint_eq_anchoredRawKernel
      schedule hpath presentations hd he start hstart selected)
  rw [Measure.snd_map_prodMk hfrontier measurable_id'] at same
  change Measure.map id
    (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) = _ at same
  rw [Measure.map_id, Measure.snd_compProd] at same
  exact same

end

end Boltzmann.Molecule.IntermediateAnchorKernel
