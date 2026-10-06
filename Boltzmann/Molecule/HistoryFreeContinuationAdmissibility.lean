module

public import Boltzmann.Molecule.HistoryFreeContinuation
public import Boltzmann.HardSphere.FreeFlightVirtualPhase

/-!
# Complete admissibility of the literal history free continuation

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15--3.17,
printed pages 27 and 29--30. Every admissibility field is derived for
the actual history-only continuation, without a finite-collision or
additional derivative premise. The original breakpoint set is intersected
with the strict past. The endpoint is NOT inserted: a merely discrete set
may accumulate there, so inserting that point need not preserve discreteness.
Instead, an interval crossing the endpoint inherits its literal free-flight
phase by actual position continuity and incoming velocity left continuity.

The exact velocity-discontinuity set is the original set restricted to the
strict past. No global maximal-piece equivalence, prescribed reduction,
governing oracle, layer-band convention or physical-indicator claim follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}

private theorem continuation_eq_of_le (terminal query : ℝ≥0) (hquery : query ≤ terminal) :
    historyFreeContinuation (restrictTrajectory gamma terminal) query = gamma query :=
  trajectoryPrefixEquivalent_iff.mp
    (restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma terminal)) query hquery

private theorem freeFlight_phase_at_right
    (admissible : AdmissibleTrajectory epsilon gamma) (particle : Fin N)
    {first terminal : ℝ≥0} (hlt : first < terminal)
    (hfree : ParticleFreeFlightOn gamma particle (Ioo first terminal)) :
    ∃ phase : Boltzmann.PhasePoint d,
      EqOn (fun query ↦ gamma query particle)
        (fun query ↦ Kinetic.freeTransport (query : ℝ) phase) (Ioo first terminal) ∧
      gamma terminal particle = Kinetic.freeTransport (terminal : ℝ) phase := by
  obtain ⟨phase, hphase⟩ := hfree.exists_freeTransport
  refine ⟨phase, hphase, ?_⟩
  haveI : NeBot (𝓝[Ioo first terminal] terminal) := right_nhdsWithin_Ioo_neBot hlt
  have hcontinuous : ContinuousWithinAt (fun query ↦ gamma query particle)
      (Iic terminal) terminal := by
    simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
      Boltzmann.velocity, Prod.mk.eta] using
      (admissible.positionContinuous particle).continuousAt.continuousWithinAt.prodMk
        (admissible.velocityLeftContinuous particle terminal)
  have haffine : Continuous
      (fun query : ℝ≥0 ↦ Kinetic.freeTransport (query : ℝ) phase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have hsubset : Ioo first terminal ⊆ Iic terminal := fun _ hquery ↦ hquery.2.le
  exact tendsto_nhds_unique_of_eventuallyEq
    (hcontinuous.mono hsubset).tendsto
    haffine.continuousAt.continuousWithinAt.tendsto
    (hphase.eventuallyEq_of_mem self_mem_nhdsWithin)

/-- The actual continuation is piecewise free flight using only the original
breakpoints strictly before the terminal time; no endpoint is inserted. -/
theorem piecewiseAffineParticle_historyFreeContinuation
    (admissible : AdmissibleTrajectory epsilon gamma)
    (terminal : ℝ≥0) (particle : Fin N) :
    PiecewiseAffineParticle
      (historyFreeContinuation (restrictTrajectory gamma terminal)) particle := by
  obtain ⟨breaks, hdiscrete, hpieces⟩ := admissible.piecewiseAffine particle
  refine ⟨breaks ∩ Iio terminal, hdiscrete.mono inter_subset_left, ?_⟩
  intro first last hlt hbreaks
  by_cases hafter : terminal ≤ first
  · apply particleFreeFlightOn_iff_exists_freeTransport.mpr
    refine ⟨Kinetic.freeTransport (-(terminal : ℝ)) (gamma terminal particle), ?_⟩
    intro query hquery
    dsimp only
    rw [historyFreeContinuation_apply_of_ge _ (hafter.trans hquery.1.le)]
    simp only [restrictTrajectory, ← Kinetic.freeTransport_add, sub_eq_add_neg]
  · have hfirst : first < terminal := lt_of_not_ge hafter
    by_cases hbefore : last ≤ terminal
    · have hdisjoint : Disjoint (Ioo first last) breaks := by
        rw [disjoint_left]
        intro query hquery hmem
        exact disjoint_left.mp hbreaks hquery ⟨hmem, hquery.2.trans_le hbefore⟩
      obtain ⟨phase, hphase⟩ := (hpieces first last hlt hdisjoint).exists_freeTransport
      apply particleFreeFlightOn_iff_exists_freeTransport.mpr
      refine ⟨phase, ?_⟩
      intro query hquery
      dsimp only
      rw [continuation_eq_of_le terminal query (hquery.2.le.trans hbefore)]
      exact hphase hquery
    · have hterminal : terminal < last := lt_of_not_ge hbefore
      have hdisjoint : Disjoint (Ioo first terminal) breaks := by
        rw [disjoint_left]
        intro query hquery hmem
        exact disjoint_left.mp hbreaks ⟨hquery.1, hquery.2.trans hterminal⟩
          ⟨hmem, hquery.2⟩
      obtain ⟨phase, hphase, hendpoint⟩ := freeFlight_phase_at_right admissible particle
        hfirst (hpieces first terminal hfirst hdisjoint)
      apply particleFreeFlightOn_iff_exists_freeTransport.mpr
      refine ⟨phase, ?_⟩
      intro query hquery
      dsimp only
      by_cases hqueryBefore : query < terminal
      · rw [continuation_eq_of_le terminal query hqueryBefore.le]
        exact hphase ⟨hquery.1, hqueryBefore⟩
      · rw [historyFreeContinuation_apply_of_ge _ (le_of_not_gt hqueryBefore)]
        simp only [restrictTrajectory, hendpoint, ← Kinetic.freeTransport_add,
          sub_add_cancel]

/-- The complete velocity-discontinuity set is exactly the original set
restricted to the strict past, not merely a subset or a collision count. -/
theorem velocityDiscontinuityTimes_historyFreeContinuation
    (admissible : AdmissibleTrajectory epsilon gamma) (terminal : ℝ≥0) :
    velocityDiscontinuityTimes (historyFreeContinuation (restrictTrajectory gamma terminal)) =
      velocityDiscontinuityTimes gamma ∩ Iio terminal := by
  ext query
  by_cases hquery : query < terminal
  · have hequal : historyFreeContinuation (restrictTrajectory gamma terminal)
        =ᶠ[nhds query] gamma := by
      filter_upwards [Iio_mem_nhds hquery] with time htime
      exact continuation_eq_of_le terminal time (le_of_lt htime)
    simp only [velocityDiscontinuityTimes, mem_ofPred_eq, mem_inter_iff, mem_Iio,
      hquery, and_true]
    apply exists_congr
    intro particle
    unfold VelocityDiscontinuousAt VelocityContinuousAt
    apply not_congr
    apply continuousAt_congr
    exact hequal.mono fun _ htime ↦ congrArg
      (fun configuration : Boltzmann.Configuration d N ↦
        Boltzmann.velocity (configuration particle)) htime
  · constructor
    · rintro ⟨particle, hdiscontinuous⟩
      exact False.elim (hdiscontinuous
        (velocityContinuousAt_historyFreeContinuation_of_ge admissible terminal query
          (le_of_not_gt hquery) particle))
    · rintro ⟨_, hlt⟩
      exact False.elim (hquery hlt)

/-- Every original admissible trajectory induces a genuinely admissible
literal history free continuation, including terminal zero. Every field is
proved; no new finiteness, contact, free-flight or future-extension premise
is introduced. -/
theorem admissibleTrajectory_historyFreeContinuation
    (admissible : AdmissibleTrajectory epsilon gamma) (terminal : ℝ≥0) :
    AdmissibleTrajectory epsilon
      (historyFreeContinuation (restrictTrajectory gamma terminal)) := by
  refine
    { piecewiseAffine := piecewiseAffineParticle_historyFreeContinuation admissible terminal
      positionContinuous := ?_
      velocityLeftContinuous := ?_
      discontinuityTimesDiscrete := ?_
      collisionLaw := ?_ }
  · intro particle
    have hfuture : Continuous (fun query : ℝ≥0 ↦
        (gamma terminal particle).1 +
          ((query : ℝ) - (terminal : ℝ)) • (gamma terminal particle).2) := by
      fun_prop
    have hcontinuous := (admissible.positionContinuous particle).if_le
      hfuture continuous_id (continuous_const (y := terminal)) (by
        intro query heq
        change query = terminal at heq
        subst query
        simp only [trajectoryPosition, Boltzmann.position, sub_self, zero_smul, add_zero])
    apply hcontinuous.congr
    intro query
    change (if query ≤ terminal then trajectoryPosition gamma particle query
      else (gamma terminal particle).1 +
        ((query : ℝ) - (terminal : ℝ)) • (gamma terminal particle).2) = _
    by_cases hquery : query ≤ terminal
    · simp only [ite_eq_left hquery, trajectoryPosition, Boltzmann.position,
        historyFreeContinuation, dite_eq_left hquery, restrictTrajectory]
    · simp only [ite_eq_right hquery, trajectoryPosition, Boltzmann.position,
        historyFreeContinuation, dite_eq_right hquery, restrictTrajectory, Kinetic.freeTransport]
  · intro particle query
    by_cases hquery : query ≤ terminal
    · apply (admissible.velocityLeftContinuous particle query).congr
      · intro time htime
        change time ≤ query at htime
        change Boltzmann.velocity
          (historyFreeContinuation (restrictTrajectory gamma terminal) time particle) = _
        rw [continuation_eq_of_le terminal time (htime.trans hquery)]
        rfl
      · change Boltzmann.velocity
          (historyFreeContinuation (restrictTrajectory gamma terminal) query particle) = _
        rw [continuation_eq_of_le terminal query hquery]
        rfl
    · exact (velocityContinuousAt_historyFreeContinuation_of_ge admissible terminal query
        (lt_of_not_ge hquery).le particle).continuousWithinAt
  · rw [velocityDiscontinuityTimes_historyFreeContinuation admissible terminal]
    exact admissible.discontinuityTimesDiscrete.mono inter_subset_left
  · intro query hquery
    rw [velocityDiscontinuityTimes_historyFreeContinuation admissible terminal] at hquery
    exact (collisionAt_historyFreeContinuation_iff admissible terminal query).mpr
      ⟨hquery.2, admissible.collisionLaw hquery.1⟩

/-- Every admissible history has this actual admissible free continuation.
Its extension witness is eliminated only in this proof; the continuation
itself remains the literal function of the history's data. -/
theorem admissibleTrajectory_historyFreeContinuation_of_history
    {terminal : ℝ≥0} (history : AdmissibleHistory d N epsilon terminal) :
    AdmissibleTrajectory epsilon (historyFreeContinuation history.1) := by
  obtain ⟨original, horiginal, hequal⟩ := history.2
  simpa only [hequal] using
    (admissibleTrajectory_historyFreeContinuation horiginal terminal)

end

end Boltzmann.HardSphere
