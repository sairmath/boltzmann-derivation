module

public import Boltzmann.Molecule.ActualAnchoredOAngularSource

/-!
# Removing the selected flux once in the actual complete angular integral

Paper (9.67)-(9.68) uses a bound on the actual contact source, not an
ambient-volume bound. Insert its measurable good set before applying the
complete observation identity. Inside the angular formula the literal
incoming flux is exactly the one existing selected angular factor. Moving
that finite factor through the two retained continuation integrals allows
pointwise domination on the good set; the complement contributes zero.
No division by flux, weighted-to-unweighted AE inference, extra source
flux, independent future law, or unit-mass assertion is used.
The actual common-prefactor consumer must discharge the source bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAngularSourceMajorant

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualAnchoredOAngularSource
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem printedFlux_angular
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (velocity : Velocity d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) :
    definition73IncomingFlux epsilon
      (time, (anchor, (anchor.1 + time • (anchor.2 - velocity) -
        epsilon • (omega : Velocity d), velocity))) =
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) := by
  have separation : anchor.1 -
      (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d)) +
      time • (anchor.2 - velocity) = epsilon • (omega : Velocity d) := by
    module
  unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
  dsimp only
  rw [separation, smul_smul, inv_mul_cancel₀ (ne_of_gt he), one_smul]

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (terminal : TerminalComponent tree)
  (atom : (terminalData tree terminal).incidence.Atom)

local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Pair" => PhasePoint d × PhasePoint d
local notation "original" => terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
local notation "index" => schedule.indexOf original
local notation "count" => Fin.val index
local notation "start" => (count + 1)
local notation "hstart" => Nat.succ_le_of_lt (Fin.isLt index)
local notation "remaining" => (data.incidence.atomCount - start)
local notation "Past" => Definition73GrowingHistoryPrefix d data.incidence count
local notation "Future" => Definition73GrowingHistoryPrefix d data.incidence (start + remaining)

/-- A source-AE bound removes precisely the existing selected flux inside
the actual angular formula, retaining the complete original-state test and
both dependent continuations. Its bound is on the native observed incoming
pair and is intended to be supplied by the actual P9.8 source application. -/
theorem exists_angular_majorant_of_source_flux_bound
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ chosen : data.incidence.Definition73AtomBranchPresentationFamily,
      Direct (terminalPresentations tree chosen terminal atom) p ∧
      let owners := actualBottomOwnerPair schedule chosen index
      let distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
      let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart).trans
        (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
      ∀ (Q G : State → ℝ≥0∞), Measurable Q → Measurable G →
        (∀ᵐ source ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
          let native := terminalState tree d
            (definition73RestrictFixedPhase d data.incidence source.1)
            (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal
          definition73IncomingFlux epsilon (native.2 atom, p.incomingPhasePair native.1) *
            Q source ≤ G source) →
        (∫⁻ source, Q source
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
        ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
          ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d,
            ENNReal.ofReal (epsilon ^ (d - 1)) *
              ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
                let partner : PhasePoint d :=
                  (anchor.1 + time • (anchor.2 - velocity) -
                    epsilon • (omega : Velocity d), velocity)
                ∫⁻ past : Past,
                  ∫⁻ future : Future, G (D future)
                    ∂growingHistorySuffixKernel schedule wf.linePathWellFormed chosen epsilon
                      start remaining (by have := Fin.isLt index; omega)
                      (definition73GrowingHistoryAppend count (past, ((anchor, partner), time)))
                  ∂backwardPrefixKernel schedule wf.linePathWellFormed chosen epsilon count
                    (Nat.le_of_lt (Fin.isLt index))
                    (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
                      anchor spectators partner)
                ∂HardSphere.collisionSphereMeasure d := by
  obtain ⟨chosen, direct, angular⟩ :=
    exists_lintegral_terminal_observation_eq_anchored_O_angular
      tree schedule presentations terminal atom p kind hd hepsilon
  refine ⟨chosen, direct, ?_⟩
  dsimp only
  intro Q G hQ hG bound
  let good : Set (State × (Pair × (Pair × ℝ))) :=
    {observation | definition73IncomingFlux epsilon (observation.2.2.2, observation.2.1) *
      Q observation.1 ≤ G observation.1}
  have hflux : Measurable (fun observation : State × (Pair × (Pair × ℝ)) =>
      definition73IncomingFlux epsilon (observation.2.2.2, observation.2.1)) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  have hgood : MeasurableSet good :=
    measurableSet_le (hflux.mul (hQ.comp measurable_fst)) (hG.comp measurable_fst)
  let W : State × (Pair × (Pair × ℝ)) → ℝ≥0∞ :=
    good.indicator (fun observation => Q observation.1)
  have hW : Measurable W := (hQ.comp measurable_fst).indicator hgood
  have sourceEqual : (∫⁻ source, Q source
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ source,
        let native := terminalState tree d
          (definition73RestrictFixedPhase d data.incidence source.1)
          (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal
        W (source, (p.incomingPhasePair native.1,
          (p.outgoingPhasePair native.1, native.2 atom)))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    apply lintegral_congr_ae
    filter_upwards [bound] with source hs
    dsimp only [W]
    apply Eq.symm
    apply Set.indicator_of_mem
    exact hs
  rw [sourceEqual, angular W hW]
  apply lintegral_mono
  intro spectators
  apply lintegral_mono
  intro anchor
  apply lintegral_mono
  intro velocity
  apply mul_le_mul_right
  apply lintegral_mono
  intro time
  apply lintegral_mono
  intro omega
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro past
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro future
  dsimp only [W]
  rw [Set.indicator_apply]
  split_ifs with hg
  · change definition73IncomingFlux epsilon
      (time, (anchor, (anchor.1 + time • (anchor.2 - velocity) -
        epsilon • (omega : Velocity d), velocity))) * Q _ ≤ G _ at hg
    rw [printedFlux_angular hepsilon] at hg
    exact hg
  · simp only [mul_zero, zero_le]

end

end Boltzmann.Molecule.ActualAngularSourceMajorant
