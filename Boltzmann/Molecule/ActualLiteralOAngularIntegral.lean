module

public import Boltzmann.Molecule.ActualThreeOJointExtraction
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.ActualTerminalLiteralIntegral
public import Boltzmann.Molecule.Definition73IntermediateRegularSource

/-!
# Literal Q_M 1_P with one actual terminal O atom in angular coordinates

Locked paper: Proposition 8.14, Remark 8.15 and (9.65)--(9.66).
This is a concrete original full-root literal-input consumer, not a supplied
joint-source or native-operator certificate. The exact complete-history
decoder retains the printed-minus input, ALL original clocks and its time
domain, original labels, bottom phases, and the SAME measurable event.

The selected actual terminal atom determines the original scheduled O step.
Its kind comes from the source-independent atom-partition theorem, not an
AE argument on a possibly zero source. The existing exact whole-source
transport and C2013 retain genuine past and future mass. The original source
epsilon factor remains outside, and the one contact contributes precisely
epsilon^(d-1) and ONE incoming flux inside. No profile limit is applied to
the event, and no compactness or integrability hypothesis is required.

This proves a literal regular-source application. It does not yet replace
the remaining past/suffix operator by every native terminal operator or
assert physical prescribed acceptance or full Proposition 8.18.
Ignored draft; ROOT alone compiles and promotes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralOAngularIntegral

open Classical MeasureTheory ProbabilityTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualThreeOriginalAtomReadback ActualThreeOJointExtraction
open GrowingPrefixForwardJoint RegularJointBackwardAssembly IntermediateRegularSource
open BackwardPrefixJoint BackwardPrefixSuccessor BackwardPrefixFutureJoint
open GrowingHistorySuffixFactorization FixedTopLiveLineSurface
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- Exact whole-source transport used both by the literal input and by
the selected terminal's native pair/clock angular substitution. -/
theorem scheduled_lintegral_eq_actualPrefixFuture
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount)
    {test : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (htest : Measurable test) :
    (∫⁻ source, test source
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ pair, test (terminalStateMeasurableEquiv schedule hpath presentations
        (terminalSuffixHistoryEquiv start hstart pair.2))
        ∂actualPrefixFutureJoint schedule hpath presentations epsilon start
          (M.atomCount - start) (by omega) := by
  let decode := (terminalSuffixHistoryEquiv (d := d) (M := M) start hstart).trans
    (terminalStateMeasurableEquiv schedule hpath presentations)
  let Q : Definition73LinePhaseConfiguration d M ×
      (Definition73GrowingHistoryPrefix d M start ×
        Definition73GrowingHistoryPrefix d M (start + (M.atomCount - start))) → ℝ≥0∞ :=
    fun point => test (decode point.2.2)
  have hQ : Measurable Q :=
    (htest.comp decode.measurable).comp (measurable_snd.comp measurable_snd)
  calc
    _ = ∫⁻ live : Definition73LinePhaseConfiguration d M, ∫⁻ source, test source
        ∂intermediateRegularStateKernel schedule hpath presentations epsilon start hstart live :=
      lintegral_regularJointMeasure_eq_intermediateRegularStateKernel
        schedule hpath presentations hd hepsilon start hstart (htest.comp measurable_snd)
    _ = ∫⁻ live : Definition73LinePhaseConfiguration d M, ∫⁻ pair,
        Q (live, pair)
        ∂backwardPrefixFutureKernel schedule hpath presentations epsilon start
          (M.atomCount - start) (by omega) live := by
      apply lintegral_congr
      intro live
      unfold intermediateRegularStateKernel intermediateTerminalHistoryKernel
      rw [Kernel.map_apply _ (terminalStateMeasurableEquiv schedule hpath presentations).measurable,
        lintegral_map htest (terminalStateMeasurableEquiv schedule hpath presentations).measurable,
        Kernel.map_apply _ (terminalSuffixHistoryEquiv (d := d) (M := M) start hstart).measurable]
      change (∫⁻ history, (test ∘ terminalStateMeasurableEquiv schedule hpath presentations) history
        ∂Measure.map (terminalSuffixHistoryEquiv start hstart)
          (((backwardPrefixFutureKernel schedule hpath presentations epsilon start
            (M.atomCount - start) (by omega)).map Prod.snd) live)) = _
      rw [lintegral_map
          (htest.comp (terminalStateMeasurableEquiv schedule hpath presentations).measurable)
          (terminalSuffixHistoryEquiv (d := d) (M := M) start hstart).measurable,
        Kernel.map_apply _ measurable_snd]
      exact lintegral_map (htest.comp decode.measurable) measurable_snd
    _ = _ :=
      (lintegral_actualPrefixFutureJoint_eq_backwardPrefixFutureKernel
        schedule hpath presentations hd hepsilon start (M.atomCount - start) (by omega) hQ).symm

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
variable (tree : CutTree data wf)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (terminal : TerminalComponent tree)
  (atom : (terminalData tree terminal).incidence.Atom)

local notation "originalAtom" => terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
local notation "index" => schedule.indexOf originalAtom
local notation "start" => (Fin.val index + 1)
local notation "hstart" => Nat.succ_le_of_lt (Fin.isLt index)
local notation "remaining" => (data.incidence.atomCount - start)
local notation "Lines" => Definition73LinePhaseConfiguration d data.incidence
local notation "Past" => Definition73GrowingHistoryPrefix d data.incidence (Fin.val index)
local notation "Next" => Definition73GrowingHistoryPrefix d data.incidence start
local notation "Future" => Definition73GrowingHistoryPrefix d data.incidence (start + remaining)
local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => actualBottomOwnerPair_distinct schedule wf.linePathWellFormed presentations index
local notation "Rest" => Spectators d owners.2 owners.1
local notation "Top" => topState owners.2 owners.1 (Ne.symm distinct)

variable (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  {epsilon : ℝ} (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)

local notation "literalQ" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
local notation "decode" =>
  MeasurableEquiv.trans
    (MeasurableEquiv.trans (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart)
      (terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations))
    (MeasurableEquiv.symm (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull))

/-- Literal original Q_M 1_P under the exact angular extraction of a
specified ACTUAL terminal O atom. All other source factors and every original
fixed/bottom/clock parameter remain in the complete future decoder. The
original epsilon normalization is neither canceled nor reassigned. -/
theorem fullRegularAssociatedLIntegral_literal_indicator_O_angular
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon (event.indicator (fun input => ENNReal.ofReal (literalQ input))) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ spectators : Rest, ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d,
          ENNReal.ofReal (epsilon ^ (d - 1)) *
            ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
              let partner : PhasePoint d :=
                (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
              ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
                ∫⁻ past : Past,
                  let history := definition73GrowingHistoryAppend (Fin.val index)
                    (past, ((anchor, partner), time))
                  ∫⁻ future : Future,
                    event.indicator (fun input => ENNReal.ofReal (literalQ input)) (decode future)
                    ∂growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon
                      start remaining (by have := Fin.isLt index; omega) history
                  ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon (Fin.val index)
                    (Nat.le_of_lt (Fin.isLt index)) (Top anchor spectators partner)
              ∂HardSphere.collisionSphereMeasure d := by
  let q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    event.indicator (fun input => ENNReal.ofReal (literalQ input))
  have hq : Measurable q :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))).indicator hevent
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
  have source : schedule.definition73FullRegularAssociatedMeasure
        hfull wf.linePathWellFormed presentations epsilon =
      (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
        sourceChart.symm :=
    (sourceChart.map_apply_eq_iff_map_symm_apply_eq).mp
      (schedule.definition73FullRegularAssociatedMeasure_map_allEdge
        hfull wf.linePathWellFormed presentations epsilon)
  have originalKind : data.incidence.atomKind (schedule.atomAt index) = .O := by
    rw [schedule.atomAt_indexOf]
    exact (terminalAtomSigmaEquiv_kind tree terminal atom).trans kind
  let Q : Lines × (Next × Future) → ℝ≥0∞ := fun point => q (decode point.2.2)
  have hQ : Measurable Q :=
    (hq.comp (decode).measurable).comp (measurable_snd.comp measurable_snd)
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, q (sourceChart.symm state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
      unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
      rw [source, lintegral_map hq sourceChart.symm.measurable]
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ pair, q (decode pair.2)
          ∂actualPrefixFutureJoint schedule wf.linePathWellFormed presentations epsilon
            start remaining (by have := Fin.isLt index; omega) := by
      exact congrArg
        (fun value : ℝ≥0∞ => ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) * value)
        (scheduled_lintegral_eq_actualPrefixFuture schedule wf.linePathWellFormed presentations
          hd hepsilon start hstart (hq.comp sourceChart.symm.measurable))
    _ = _ := by
      exact congrArg
        (fun value : ℝ≥0∞ => ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) * value)
        (lintegral_actualPrefixFutureJoint_O_angular schedule wf.linePathWellFormed presentations index
          originalKind hd hepsilon remaining (by have := Fin.isLt index; omega) hQ)

end

end Boltzmann.Molecule.ActualLiteralOAngularIntegral
