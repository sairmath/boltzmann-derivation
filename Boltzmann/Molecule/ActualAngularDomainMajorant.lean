module

public import Boltzmann.Molecule.ActualAngularSourceMajorant
public import Boltzmann.Molecule.ActualAngularVelocityClockRestriction

/-!
# One complete angular majorant on the actual velocity and time domain

Choose the lifted presentation once, before the joint test, velocity set,
clock set, or source inequalities. Insert the intersection of the measurable
flux-majorization set and the velocity/time observation domain before using
the actual angular law. This retains both restrictions when removing the
already present selected flux, with the whole backward/future continuation.
There is no division by flux or weighted-to-unweighted AE inference.

The next actual Gaussian consumer supplies the two source facts internally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAngularDomainMajorant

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

/-- Both domain indicators are retained through the actual source-AE
majorization, with one presentation choice and complete future-dependent G.
The subsequent actual application constructs both AE premises itself. -/
theorem exists_angular_domain_majorant_of_source_flux_bound
    {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
    (tree : CutTree data wf)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (side : Side) (edge : Definition73StarEdge (terminalData tree terminal).incidence)
    (slot : edge.val = if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ chosen : data.incidence.Definition73AtomBranchPresentationFamily,
      Direct (terminalPresentations tree chosen terminal atom) p ∧
      let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
      let index := schedule.indexOf original
      let count := Fin.val index
      let start := count + 1
      let hstart := Nat.succ_le_of_lt (Fin.isLt index)
      let remaining := data.incidence.atomCount - start
      let owners := actualBottomOwnerPair schedule chosen index
      let distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
      let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart).trans
        (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
      ∀ (V : Set (Velocity d)), MeasurableSet V →
        ∀ (T : Set ℝ), MeasurableSet T →
        ∀ (Q G : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
          Measurable Q → Measurable G →
          (∀ᵐ source ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
            let native := terminalState tree d
              (definition73RestrictFixedPhase d data.incidence source.1)
              (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal
            definition73IncomingFlux epsilon (native.2 atom, p.incomingPhasePair native.1) *
              Q source ≤ G source) →
          (∀ᵐ source ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
            Q source ≠ 0 →
              ((terminalState tree d
                (definition73RestrictFixedPhase d data.incidence source.1)
                (definition73RestrictStarPhase d data.incidence source.1, source.2)
                terminal).1 edge.val).2 ∈ V ∧ source.2 original ∈ T) →
          (∫⁻ source, Q source
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
          ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
            ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d in V,
              ENNReal.ofReal (epsilon ^ (d - 1)) *
                ∫⁻ time : ℝ in T, ∫⁻ omega : HardSphere.CollisionNormal d,
                  let partner : PhasePoint d :=
                    (anchor.1 + time • (anchor.2 - velocity) -
                      epsilon • (omega : Velocity d), velocity)
                  ∫⁻ past : Definition73GrowingHistoryPrefix d data.incidence count,
                    ∫⁻ future : Definition73GrowingHistoryPrefix d data.incidence (start + remaining),
                      G (D future)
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
  dsimp only at angular ⊢
  intro V hV T hT Q G hQ hG bound supported
  let State := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Pair := PhasePoint d × PhasePoint d
  let good : Set (State × (Pair × (Pair × ℝ))) :=
    {observation | definition73IncomingFlux epsilon (observation.2.2.2, observation.2.1) *
      Q observation.1 ≤ G observation.1}
  have hflux : Measurable (fun observation : State × (Pair × (Pair × ℝ)) =>
      definition73IncomingFlux epsilon (observation.2.2.2, observation.2.1)) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  have hgood : MeasurableSet good :=
    measurableSet_le (hflux.mul (hQ.comp measurable_fst)) (hG.comp measurable_fst)
  let velocityReader : State × (Pair × (Pair × ℝ)) → Velocity d × ℝ := fun observation =>
    ((if side = .bottom then observation.2.1.2.2 else observation.2.2.1.2.2),
      observation.2.2.2)
  have hreader : Measurable velocityReader := by
    dsimp only [velocityReader, Pair, State]
    split_ifs <;> fun_prop
  let domain := velocityReader ⁻¹' (V ×ˢ T)
  have hdomain : MeasurableSet domain := (hV.prod hT).preimage hreader
  let W : State × (Pair × (Pair × ℝ)) → ℝ≥0∞ :=
    (good ∩ domain).indicator (fun observation => Q observation.1)
  have hW : Measurable W := (hQ.comp measurable_fst).indicator (hgood.inter hdomain)
  have read (source : State) :
      let native := terminalState tree d
        (definition73RestrictFixedPhase d data.incidence source.1)
        (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal
      velocityReader (source, (p.incomingPhasePair native.1,
        (p.outgoingPhasePair native.1, native.2 atom))) =
        ((native.1 edge.val).2,
          source.2 (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))) := by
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
    filter_upwards [bound, supported] with source hs support
    by_cases nonzero : Q source = 0
    · simp only [W, Set.indicator_apply, nonzero, ite_self]
    · dsimp only [W]
      apply Eq.symm
      apply Set.indicator_of_mem
      refine ⟨hs, ?_⟩
      change velocityReader _ ∈ V ×ˢ T
      rw [read source]
      exact support nonzero
  rw [sourceEqual, angular W hW]
  apply lintegral_mono
  intro spectators
  apply lintegral_mono
  intro anchor
  dsimp only
  rw [← lintegral_indicator hV]
  apply lintegral_mono
  intro velocity
  have atAngular (source : State) (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      let partner : PhasePoint d :=
        (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
      W (source, ((anchor, partner), ((anchor, partner), time))) =
        V.indicator (fun _ => T.indicator (fun _ =>
          good.indicator (fun observation => Q observation.1)
            (source, ((anchor, partner), ((anchor, partner), time)))) time) velocity := by
    by_cases hv : velocity ∈ V <;> by_cases ht : time ∈ T <;>
      simp [W, domain, velocityReader, Set.indicator_apply, hv, ht]
  simp_rw [atAngular]
  by_cases hv : velocity ∈ V
  · simp only [Set.indicator_of_mem hv]
    apply mul_le_mul_right
    rw [← lintegral_indicator hT]
    apply lintegral_mono
    intro time
    by_cases ht : time ∈ T
    · simp only [Set.indicator_of_mem ht]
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
      dsimp only
      rw [Set.indicator_apply]
      split_ifs with hg
      · change definition73IncomingFlux epsilon
          (time, (anchor, (anchor.1 + time • (anchor.2 - velocity) -
            epsilon • (omega : Velocity d), velocity))) * Q _ ≤ G _ at hg
        rw [printedFlux_angular hepsilon] at hg
        exact hg
      · simp only [mul_zero, zero_le]
    · simp only [Set.indicator_of_notMem ht, lintegral_zero, mul_zero, le_refl]
  · simp only [Set.indicator_of_notMem hv, lintegral_zero, mul_zero, le_refl]

end

end Boltzmann.Molecule.ActualAngularDomainMajorant
