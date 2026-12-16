module

public import Boltzmann.HardSphere.LocalPointwiseFreeFlightInterval
public import Boltzmann.HardSphere.RegularTrajectoryStrictPastCollisionEnumeration
public import Boltzmann.HardSphere.FreeFlightVirtualPhase
public import Boltzmann.Molecule.HistoryFreeContinuation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Cutoff free flight from a finite history and a strictly local equation

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7
and 3.15--3.17, and Appendix A, printed pages 27, 29--30 and 186--188.
An arbitrary regular trajectory need obey the pointwise free-flight law
only strictly before the query, at times when the selected particle does
not collide. No ModifiedDynamicsCertificate or governing rule is supplied.

The actual finite collision enumeration derives a final collision-free
cell. The local equation integrates there by the genuine interval theorem;
its affine phase is NOT assumed. Incoming continuity then joins that cell
to the literal free future, proving the actual within-derivative at and
after the cutoff. Zero query and a collision at the query are both allowed.

Global admissibility remains explicit in RegularTrajectoryOn. This does
not assert a local-AdmissibleTrajectoryOn extension, a governing cutoff
certificate, source compatibility, word realization or measurability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

noncomputable section

private theorem continuation_eq_freeTransport_of_incoming_cell
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {lower query : ℝ≥0} (ordered : lower < query) (particle : Fin N)
    (flight : ParticleFreeFlightOn gamma particle (Ioo lower query))
    (time : ℝ≥0) (afterLower : lower < time) :
    historyFreeContinuation (restrictTrajectory gamma query) time particle =
      Kinetic.freeTransport ((time : ℝ) - (query : ℝ)) (gamma query particle) := by
  by_cases afterQuery : query ≤ time
  · exact historyFreeContinuation_apply_of_ge _ afterQuery particle
  have beforeQuery : time < query := lt_of_not_ge afterQuery
  let phase := flight.virtualPhase
  have affine : Continuous (fun t : ℝ≥0 => Kinetic.freeTransport (t : ℝ) phase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have reader : EqOn (fun t => gamma t particle)
      (fun t => Kinetic.freeTransport (t : ℝ) phase) (Ioo lower query) :=
    fun _ member => flight.eq_freeTransport_virtualPhase member
  haveI : NeBot (𝓝[Ioo lower query] query) := right_nhdsWithin_Ioo_neBot ordered
  have positionLimit : Tendsto (trajectoryPosition gamma particle)
      (𝓝[Ioo lower query] query) (𝓝 (trajectoryPosition gamma particle query)) :=
    (admissible.positionContinuous particle).continuousAt.continuousWithinAt.tendsto
  have velocityLimit : Tendsto (trajectoryVelocity gamma particle)
      (𝓝[Ioo lower query] query) (𝓝 (trajectoryVelocity gamma particle query)) :=
    (admissible.velocityLeftContinuous particle query).tendsto.mono_left
      (nhdsWithin_mono query (fun _ member => member.2.le))
  have incomingLimit : Tendsto (fun t => gamma t particle)
      (𝓝[Ioo lower query] query) (𝓝 (gamma query particle)) := by
    simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
      Boltzmann.velocity, Prod.mk.eta] using positionLimit.prodMk_nhds velocityLimit
  have atQuery : gamma query particle = Kinetic.freeTransport (query : ℝ) phase :=
    tendsto_nhds_unique_of_eventuallyEq incomingLimit
      affine.continuousAt.continuousWithinAt.tendsto
      (reader.eventuallyEq_of_mem self_mem_nhdsWithin)
  have original : historyFreeContinuation (restrictTrajectory gamma query) time = gamma time :=
    (trajectoryPrefixEquivalent_iff.mp
      (restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)))
      time beforeQuery.le
  have atTime := reader ⟨afterLower, beforeQuery⟩
  dsimp only at atTime
  rw [congrFun original particle, atTime, atQuery,
    ← Kinetic.freeTransport_add, sub_add_cancel]

/-- The incoming free continuation satisfies the actual pointwise equation
at and after the query, using only the original equation strictly before it
and the supplied genuine finite collision history. -/
theorem freeFlightAt_historyFreeContinuation_of_localLaw_of_ge
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (localLaw : ∀ (particle : Fin N) (time : ℝ≥0), time < query →
      ¬ ParticleCollisionAt epsilon gamma particle time →
        OriginalFreeFlightAt gamma particle time)
    (time : ℝ≥0) (after : query ≤ time) (particle : Fin N) :
    OriginalFreeFlightAt (historyFreeContinuation (restrictTrajectory gamma query))
      particle time := by
  let continuation := historyFreeContinuation (restrictTrajectory gamma query)
  let terminalPhase := gamma query particle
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
      change historyFreeContinuation (restrictTrajectory gamma query) s.toNNReal particle =
        Kinetic.freeTransport (s - (query : ℝ)) (gamma query particle)
      rw [historyFreeContinuation_apply_of_ge _ afterQuery, Real.coe_toNNReal s hs]
      rfl
    · have positive : 0 < query :=
        lt_of_le_of_ne (show 0 ≤ query from zero_le) (Ne.symm queryZero)
      obtain ⟨lower, interval⟩ : ∃ lower : ℝ≥0,
          CollisionFreeInterval epsilon gamma lower query := by
        by_cases empty : regular.strictPastCollisionCount = 0
        · exact ⟨0, regular.collisionFreeInterval_strictPast_empty empty positive⟩
        · have countPositive : 0 < regular.strictPastCollisionCount := Nat.pos_of_ne_zero empty
          let last : Fin regular.strictPastCollisionCount :=
            ⟨regular.strictPastCollisionCount - 1, by omega⟩
          refine ⟨regular.strictPastCollisionTime last,
            regular.collisionFreeInterval_strictPast_terminal last ?_⟩
          dsimp only [last]
          omega
      have flight : ParticleFreeFlightOn gamma particle (Ioo lower query) := by
        apply particleFreeFlightOn_of_pointwiseFreeFlightOn_Ioo particle interval.1
        intro event inside
        apply localLaw particle event inside.2
        intro collision
        exact Set.disjoint_left.mp (interval.particle particle).2 inside collision
      have afterLower : (lower : ℝ) < (time : ℝ) := by
        exact_mod_cast interval.1.trans_le after
      have nearAfter : ∀ᶠ s : ℝ in 𝓝 (time : ℝ), (lower : ℝ) < s :=
        Ioi_mem_nhds afterLower
      filter_upwards [nearAfter.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hsLower hsNonneg
      have lowerThan : lower < s.toNNReal := by
        apply NNReal.coe_lt_coe.mp
        rwa [Real.coe_toNNReal s hsNonneg]
      change historyFreeContinuation (restrictTrajectory gamma query) s.toNNReal particle =
        Kinetic.freeTransport (s - (query : ℝ)) (gamma query particle)
      rw [continuation_eq_freeTransport_of_incoming_cell regular.admissible interval.1
        particle flight s.toNNReal lowerThan, Real.coe_toNNReal s hsNonneg]
  have velocityReader : Boltzmann.velocity (continuation time particle) = terminalPhase.2 := by
    change (historyFreeContinuation (restrictTrajectory gamma query) time particle).2 =
      (gamma query particle).2
    simpa only [Kinetic.freeTransport, restrictTrajectory] using
      congrArg Prod.snd (historyFreeContinuation_apply_of_ge
        (restrictTrajectory gamma query) after particle)
  change HasDerivWithinAt (originalParticleRealTimePath continuation particle)
    (Boltzmann.velocity (continuation time particle), 0) (Ici 0) (time : ℝ)
  rw [velocityReader]
  exact orbitDerivative.hasDerivWithinAt.congr_of_eventuallyEq_of_mem germ time.2

end

end Boltzmann.HardSphere
