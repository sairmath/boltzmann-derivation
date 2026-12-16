module

public import Boltzmann.HardSphere.RegularTrajectoryStrictPastCollisionEnumeration
public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.HardSphere.FreeFlightVirtualPhase
public import Boltzmann.Molecule.HistoryFreeContinuation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Actual pointwise free flight at the incoming history cutoff

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7
and 3.15--3.17, and Appendix A, printed pages 27, 29--30 and 186--188.
The literal free continuation of a supplied certified finite history obeys
the ORIGINAL pointwise differential equation at and after its cutoff.

For a positive cutoff, the actual finite strict-past collision enumeration
provides a last collision-free open cell. The certificate's differential
law derives its actual affine phase. Position continuity and incoming
velocity left continuity identify that phase at the cutoff. Consequently,
the continuation is ONE affine orbit across the cutoff, not merely on its
right. This proves the within-derivative there. Cutoff zero is treated by
the literal free-transport formula on the entire nonnegative time axis.

A collision at the cutoff is allowed. No outgoing value of the original
trajectory is identified with its incoming value. No global governing-law
certificate for the continuation, local-admissibility extension theorem,
word-source converse, measurability or source-gate compatibility is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Filter Set
open scoped NNReal Topology

noncomputable section

private theorem continuation_eq_freeTransport_of_lastGap
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {lower query : ℝ≥0}
    (interval : CollisionFreeInterval epsilon certificate.trajectory lower query)
    (particle : Fin N) (time : ℝ≥0) (afterLower : lower < time) :
    historyFreeContinuation (restrictTrajectory certificate.trajectory query) time particle =
      Kinetic.freeTransport ((time : ℝ) - (query : ℝ))
        (certificate.trajectory query particle) := by
  by_cases afterQuery : query ≤ time
  · exact historyFreeContinuation_apply_of_ge _ afterQuery particle
  have beforeQuery : time < query := lt_of_not_ge afterQuery
  let flight := certificate.freeFlightTrajectory particle (interval.particle particle)
  let phase := flight.virtualPhase
  have affine : Continuous (fun t : ℝ≥0 => Kinetic.freeTransport (t : ℝ) phase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have reader : EqOn (fun t => certificate.trajectory t particle)
      (fun t => Kinetic.freeTransport (t : ℝ) phase) (Ioo lower query) :=
    fun _ member => flight.eq_freeTransport_virtualPhase member
  haveI : NeBot (𝓝[Ioo lower query] query) := right_nhdsWithin_Ioo_neBot interval.1
  have positionLimit : Tendsto (trajectoryPosition certificate.trajectory particle)
      (𝓝[Ioo lower query] query)
      (𝓝 (trajectoryPosition certificate.trajectory particle query)) :=
    (certificate.admissible.positionContinuous particle).continuousAt.continuousWithinAt.tendsto
  have velocityLimit : Tendsto (trajectoryVelocity certificate.trajectory particle)
      (𝓝[Ioo lower query] query)
      (𝓝 (trajectoryVelocity certificate.trajectory particle query)) :=
    (certificate.admissible.velocityLeftContinuous particle query).tendsto.mono_left
      (nhdsWithin_mono query (fun _ member => member.2.le))
  have incomingLimit : Tendsto (fun t => certificate.trajectory t particle)
      (𝓝[Ioo lower query] query) (𝓝 (certificate.trajectory query particle)) := by
    simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
      Boltzmann.velocity, Prod.mk.eta] using positionLimit.prodMk_nhds velocityLimit
  have atQuery : certificate.trajectory query particle =
      Kinetic.freeTransport (query : ℝ) phase :=
    tendsto_nhds_unique_of_eventuallyEq incomingLimit
      affine.continuousAt.continuousWithinAt.tendsto
      (reader.eventuallyEq_of_mem self_mem_nhdsWithin)
  have original : historyFreeContinuation
      (restrictTrajectory certificate.trajectory query) time = certificate.trajectory time :=
    (trajectoryPrefixEquivalent_iff.mp
      (restrictTrajectory_historyFreeContinuation
        (restrictTrajectory certificate.trajectory query))) time beforeQuery.le
  have atTime := reader ⟨afterLower, beforeQuery⟩
  dsimp only at atTime
  rw [congrFun original particle, atTime, atQuery,
    ← Kinetic.freeTransport_add, sub_add_cancel]

/-- A genuinely certified finite history supplies the pointwise free-flight
equation of its literal incoming free continuation at EVERY time at or after
the cutoff. In particular the cutoff derivative is proved, not assumed. -/
theorem freeFlightAt_historyFreeContinuation_of_ge
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (time : ℝ≥0) (after : query ≤ time) (particle : Fin N) :
    ModifiedFreeFlightAt
      (historyFreeContinuation (restrictTrajectory certificate.trajectory query))
      particle time := by
  let continuation := historyFreeContinuation (restrictTrajectory certificate.trajectory query)
  let terminalPhase := certificate.trajectory query particle
  let orbit : ℝ → PhasePoint d :=
    fun s => Kinetic.freeTransport (s - (query : ℝ)) terminalPhase
  have positionDerivative : HasDerivAt
      (fun s : ℝ => terminalPhase.1 + (s - (query : ℝ)) • terminalPhase.2)
      terminalPhase.2 (time : ℝ) := by
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id (time : ℝ)).sub_const (query : ℝ)).smul_const
        terminalPhase.2).const_add terminalPhase.1
  have orbitDerivative : HasDerivAt orbit (terminalPhase.2, 0) (time : ℝ) :=
    positionDerivative.prodMk (hasDerivAt_const (time : ℝ) terminalPhase.2)
  have germ : originalParticleRealTimePath continuation particle =ᶠ[𝓝[Ici 0] (time : ℝ)]
      orbit := by
    by_cases queryZero : query = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have afterQuery : query ≤ s.toNNReal := by
        rw [queryZero]
        exact zero_le
      change historyFreeContinuation (restrictTrajectory certificate.trajectory query)
        s.toNNReal particle =
          Kinetic.freeTransport (s - (query : ℝ)) (certificate.trajectory query particle)
      rw [historyFreeContinuation_apply_of_ge _ afterQuery, Real.coe_toNNReal s hs]
      rfl
    · have positive : 0 < query :=
        lt_of_le_of_ne (show 0 ≤ query from zero_le) (Ne.symm queryZero)
      obtain ⟨lower, interval⟩ : ∃ lower : ℝ≥0,
          CollisionFreeInterval epsilon certificate.trajectory lower query := by
        by_cases empty : regular.strictPastCollisionCount = 0
        · exact ⟨0, regular.collisionFreeInterval_strictPast_empty empty positive⟩
        · have countPositive : 0 < regular.strictPastCollisionCount := Nat.pos_of_ne_zero empty
          let last : Fin regular.strictPastCollisionCount :=
            ⟨regular.strictPastCollisionCount - 1, by omega⟩
          refine ⟨regular.strictPastCollisionTime last,
            regular.collisionFreeInterval_strictPast_terminal last ?_⟩
          dsimp only [last]
          omega
      have afterLower : (lower : ℝ) < (time : ℝ) := by
        exact_mod_cast interval.1.trans_le after
      have nearAfter : ∀ᶠ s : ℝ in 𝓝 (time : ℝ), (lower : ℝ) < s :=
        Ioi_mem_nhds afterLower
      filter_upwards [nearAfter.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hsLower hsNonneg
      have lowerThan : lower < s.toNNReal := by
        apply NNReal.coe_lt_coe.mp
        rwa [Real.coe_toNNReal s hsNonneg]
      change historyFreeContinuation (restrictTrajectory certificate.trajectory query)
        s.toNNReal particle =
          Kinetic.freeTransport (s - (query : ℝ)) (certificate.trajectory query particle)
      rw [continuation_eq_freeTransport_of_lastGap certificate interval particle
        s.toNNReal lowerThan, Real.coe_toNNReal s hsNonneg]
  have velocityReader : Boltzmann.velocity (continuation time particle) = terminalPhase.2 := by
    change (historyFreeContinuation (restrictTrajectory certificate.trajectory query)
      time particle).2 = (certificate.trajectory query particle).2
    simpa only [Kinetic.freeTransport, restrictTrajectory] using
      congrArg Prod.snd (historyFreeContinuation_apply_of_ge
        (restrictTrajectory certificate.trajectory query) after particle)
  change HasDerivWithinAt (originalParticleRealTimePath continuation particle)
    (Boltzmann.velocity (continuation time particle), 0) (Ici 0) (time : ℝ)
  rw [velocityReader]
  exact orbitDerivative.hasDerivWithinAt.congr_of_eventuallyEq_of_mem germ time.2

/-- The actual cutoff itself satisfies the ORIGINAL pointwise differential
equation, even when the original trajectory collides at that time. -/
theorem freeFlightAt_historyFreeContinuation_terminal
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (particle : Fin N) :
    ModifiedFreeFlightAt
      (historyFreeContinuation (restrictTrajectory certificate.trajectory query))
      particle query :=
  certificate.freeFlightAt_historyFreeContinuation_of_ge regular query le_rfl particle

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
