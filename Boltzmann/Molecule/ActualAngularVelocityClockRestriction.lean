module

public import Boltzmann.Molecule.ActualAnchoredOAngularSource
public import Boltzmann.Molecule.ActualGroupedRootPrefix

/-!
# Joint velocity and original-clock restriction in the actual O angular law

The SAME native observation reads the original selected atom clock exactly.
Its velocity and time indicators move through the genuine full-state angular
identity together, retaining every backward/future kernel. The intended
actual consumer uses the literal projected original time domain, not a
fixed-other-time fiber or an independent layer interval. This helper still
receives source support; the actual clock/image consumer must discharge it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAngularVelocityClockRestriction

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualAnchoredOAngularSource
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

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

/-- The actual source support is transferred to a restriction of the genuine
angular velocity integral. One presentation is chosen before the velocity
set and complete test; no angular disintegration or source identity is an input. -/
theorem exists_angular_partner_clock_restriction
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (side : Side) (edge : Definition73StarEdge (terminalData tree terminal).incidence)
    (slot : edge.val = if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ chosen : data.incidence.Definition73AtomBranchPresentationFamily,
      Direct (terminalPresentations tree chosen terminal atom) p ∧
      let owners := actualBottomOwnerPair schedule chosen index
      let distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
      let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart).trans
        (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
      ∀ (V : Set (Velocity d)), MeasurableSet V →
        ∀ (T : Set ℝ), MeasurableSet T →
        ∀ (Q : State → ℝ≥0∞), Measurable Q →
          (∀ᵐ source ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
            Q source ≠ 0 →
              ((terminalState tree d
                (definition73RestrictFixedPhase d data.incidence source.1)
                (definition73RestrictStarPhase d data.incidence source.1, source.2)
                terminal).1 edge.val).2 ∈ V ∧ source.2 original ∈ T) →
          (∫⁻ source, Q source
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
            ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d in V,
              ENNReal.ofReal (epsilon ^ (d - 1)) *
                ∫⁻ time : ℝ in T, ∫⁻ omega : HardSphere.CollisionNormal d,
                  let partner : PhasePoint d :=
                    (anchor.1 + time • (anchor.2 - velocity) -
                      epsilon • (omega : Velocity d), velocity)
                  ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
                    ∫⁻ past : Past,
                      ∫⁻ future : Future, Q (D future)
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
  intro V hV T hT Q hQ supported
  let velocityReader : State × (Pair × (Pair × ℝ)) → Velocity d × ℝ := fun observation =>
    ((if side = .bottom then observation.2.1.2.2 else observation.2.2.1.2.2),
      observation.2.2.2)
  have measurableReader : Measurable velocityReader := by
    dsimp only [velocityReader]
    split_ifs <;> fun_prop
  let W : State × (Pair × (Pair × ℝ)) → ℝ≥0∞ :=
    (velocityReader ⁻¹' (V ×ˢ T)).indicator (fun observation => Q observation.1)
  have measurableW : Measurable W :=
    (hQ.comp measurable_fst).indicator ((hV.prod hT).preimage measurableReader)
  have observedIntegral := angular W measurableW
  have read (source : State) :
      let native := terminalState tree d
        (definition73RestrictFixedPhase d data.incidence source.1)
        (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal
      velocityReader (source, (p.incomingPhasePair native.1,
        (p.outgoingPhasePair native.1, native.2 atom))) =
        ((native.1 edge.val).2, source.2 original) := by
    apply Prod.ext
    · dsimp only [velocityReader]
      rw [slot]
      split_ifs <;> rfl
    · exact ActualGroupedRootPrefix.clock_readback tree d
        (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal atom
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
    filter_upwards [supported] with source hs
    by_cases nonzero : Q source = 0
    · simp only [W, Set.indicator_apply, nonzero, ite_self]
    · have member := hs nonzero
      have belongs : velocityReader
          (source, (p.incomingPhasePair
            (terminalState tree d (definition73RestrictFixedPhase d data.incidence source.1)
              (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal).1,
            (p.outgoingPhasePair
              (terminalState tree d (definition73RestrictFixedPhase d data.incidence source.1)
                (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal).1,
              (terminalState tree d (definition73RestrictFixedPhase d data.incidence source.1)
                (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal).2 atom))) ∈ V ×ˢ T := by
        rw [read source]
        exact member
      exact (Set.indicator_of_mem (s := velocityReader ⁻¹' (V ×ˢ T)) belongs
        (fun observation : State × (Pair × (Pair × ℝ)) => Q observation.1)).symm
  refine (sourceEqual.trans observedIntegral).trans ?_
  apply lintegral_congr
  intro spectators
  apply lintegral_congr
  intro anchor
  rw [← lintegral_indicator hV]
  apply lintegral_congr
  intro velocity
  have atAngular (source : State) (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      let partner : PhasePoint d :=
        (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
      W (source, ((anchor, partner), ((anchor, partner), time))) =
        V.indicator (fun _ => T.indicator (fun _ => Q source) time) velocity := by
    by_cases hv : velocity ∈ V <;> by_cases ht : time ∈ T <;>
      simp [W, velocityReader, hv, ht]
  simp_rw [atAngular]
  by_cases member : velocity ∈ V
  · simp only [Set.indicator_of_mem member]
    apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
    rw [← lintegral_indicator hT]
    apply lintegral_congr
    intro time
    by_cases ht : time ∈ T
    · simp only [Set.indicator_of_mem ht]
    · simp only [Set.indicator_of_notMem ht, lintegral_zero, mul_zero]
  · simp only [Set.indicator_of_notMem member, lintegral_zero, mul_zero]

end

end Boltzmann.Molecule.ActualAngularVelocityClockRestriction
