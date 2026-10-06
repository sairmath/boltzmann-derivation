module

public import Boltzmann.HardSphere.AlexanderOriginalIntervalTransition
public import Boltzmann.HardSphere.AlexanderLocalVolumeRestriction

/-!
# Physical recognition and exact volume of literal interval transitions

The internal transition interface contains actual local original paths,
not a volume or global-flow assertion. Incoming representative uniqueness
and genuine two-sided local comparison identify its map with the existing
real-time action on the unchanged core. Swapping its two observations
uses the same original path, not an incorrectly time-reversed incoming
collision. Negative-time recognition supplies the reverse carrier law.

The actual local source-target homeomorphism then preserves the genuine
quotient-volume comaps. A finite physical application constructs this
interval interface from actual matching continuation; it cannot assume
this interface in place of the needed physical construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set MeasureTheory

/-- Inverting a genuine interval transition swaps its observations on
the same original path and retains its full strict open endcaps. -/
theorem OriginalIntervalTransition.symm
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {a b : ℝ}
    {e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (physical : OriginalIntervalTransition hε a b e) :
    OriginalIntervalTransition hε b a e.symm := by
  intro q target
  obtain ⟨Γ, u, v, original, firstTime, secondTime, za, zb, firstValue, secondValue,
    firstClass, secondClass⟩ := physical (e.symm q) (e.map_target target)
  exact ⟨Γ, u, v, original, secondTime, firstTime, zb, za, secondValue, firstValue,
    secondClass.trans (e.right_inv target), firstClass⟩

/-- Literal original witnesses recognize the actual quotient flow on
every genuine core point of the transition source. The elapsed clock is
exactly the difference of its two real observation times, in either order. -/
theorem OriginalIntervalTransition.eq_quotientFlow_of_mem
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {a b : ℝ}
    {e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (physical : OriginalIntervalTransition hε a b e)
    (q : AlexanderCollisionQuotient d N ε hε)
    (core : q ∈ alexanderOriginalInvariantQuotientCarrier d N hε)
    (source : q ∈ e.source) :
    e q = alexanderCollisionQuotientRealTimeFlow hε (b - a) q := by
  obtain ⟨Z, rfl⟩ := core
  obtain ⟨Γ, u, v, original, firstTime, secondTime, za, zb, firstValue, secondValue,
    firstClass, secondClass⟩ := physical (alexanderInvariantCoreQuotientProjection hε Z) source
  have incoming : AllActiveContactsStrictIncoming ε za.1.1 := by
    rw [← firstValue]
    exact original.allActiveContactsStrictIncoming hε firstTime
  have ordinary : za = (alexanderInvariantCoreIncomingConfiguration hε Z).1 :=
    alexanderCollisionQuotientMk_injOn_strictIncoming hε incoming
      (alexanderInvariantCoreIncomingConfiguration hε Z).2 firstClass
  have initial : Γ a = alexanderOriginalRealTimeTrajectory hε Z 0 := by
    rw [alexanderOriginalRealTimeTrajectory_zero]
    exact firstValue.trans
      (congrArg (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) ordinary)
  have zeroInside : (0 : ℝ) ∈ Ioo (u - a) (v - a) := by
    constructor <;> linarith only [firstTime.1, firstTime.2]
  have elapsedInside : b - a ∈ Ioo (u - a) (v - a) := by
    constructor <;> linarith only [secondTime.1, secondTime.2]
  have globalOriginal := (alexanderOriginalRealTimeTrajectory_spec hε Z).on_openInterval
    (sub_lt_sub_right original.intervalNonempty a)
  have compared := (original.translateTime a).eq_at_of_eq_at globalOriginal hε
    zeroInside zeroInside elapsedInside elapsedInside (by simpa only [add_zero] using initial)
  have phase : Γ b = alexanderOriginalRealTimeTrajectory hε Z (b - a) := by
    have clock : a + (b - a) = b := by ring
    simpa only [clock] using compared
  rw [alexanderCollisionQuotientRealTimeFlow_physicalValue]
  calc
    e (alexanderInvariantCoreQuotientProjection hε Z) = alexanderCollisionQuotientMk hε zb :=
      secondClass.symm
    _ = (alexanderOriginalRealTimeTrajectory_spec hε Z).alexanderCollisionQuotientTrajectory
        hε (b - a) := by
      apply congrArg (alexanderCollisionQuotientMk hε)
      apply Subtype.ext
      apply Subtype.ext
      exact secondValue.symm.trans phase

/-- Forward and inverse physical comparison prove the entire local
source/preimage-target identity up to the genuine core's null complement. -/
theorem OriginalIntervalTransition.source_ae_eq_preimage_target
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {a b : ℝ}
    {e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (physical : OriginalIntervalTransition hε a b e) (hd : 2 ≤ d) :
    e.source =ᵐ[alexanderCollisionQuotientVolume d N hε]
      alexanderCollisionQuotientRealTimeFlow hε (b - a) ⁻¹' e.target := by
  filter_upwards [ae_mem_alexanderOriginalInvariantQuotientCarrier (N := N) hd hε] with q core
  have imageCore : alexanderCollisionQuotientRealTimeFlow hε (b - a) q ∈
      alexanderOriginalInvariantQuotientCarrier d N hε := by
    rw [alexanderCollisionQuotientRealTimeFlow_apply_core hε (b - a) ⟨q, core⟩]
    exact (alexanderInvariantQuotientRealTimeEquiv hε (b - a) ⟨q, core⟩).property
  apply propext
  constructor
  · intro source
    change q ∈ e.source at source
    change alexanderCollisionQuotientRealTimeFlow hε (b - a) q ∈ e.target
    have actual := physical.eq_quotientFlow_of_mem q core source
    rw [← actual]
    exact e.map_source source
  · intro target
    change alexanderCollisionQuotientRealTimeFlow hε (b - a) q ∈ e.target at target
    change q ∈ e.source
    have actual := physical.symm.eq_quotientFlow_of_mem
      (alexanderCollisionQuotientRealTimeFlow hε (b - a) q) imageCore target
    have inverse : e.symm (alexanderCollisionQuotientRealTimeFlow hε (b - a) q) = q := by
      rw [actual, show a - b = -(b - a) by ring,
        alexanderCollisionQuotientRealTimeFlow_neg_apply]
    have member := e.map_target target
    simpa only [inverse] using member

/-- Literal interval transitions preserve actual quotient volume on
their exact source and target subtypes. No source/preimage-target law,
measurable section or local physical volume certificate is assumed. -/
theorem OriginalIntervalTransition.measurePreserving_sourceTarget
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {a b : ℝ}
    {e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (physical : OriginalIntervalTransition hε a b e) (hd : 2 ≤ d) :
    MeasurePreserving e.toHomeomorphSourceTarget
      ((alexanderCollisionQuotientVolume d N hε).comap (Subtype.val : e.source →
        AlexanderCollisionQuotient d N ε hε))
      ((alexanderCollisionQuotientVolume d N hε).comap (Subtype.val : e.target →
        AlexanderCollisionQuotient d N ε hε)) := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε hε) :=
    borelSpace_alexanderCollisionQuotient hε
  obtain ⟨measurable, preserves⟩ :=
    aemeasurable_map_alexanderCollisionQuotientRealTimeFlow hd hε (b - a)
  apply measurePreserving_sourceTarget_of_global_ae (alexanderCollisionQuotientVolume d N hε)
    e (alexanderCollisionQuotientRealTimeFlow hε (b - a)) measurable preserves
  · filter_upwards [ae_mem_alexanderOriginalInvariantQuotientCarrier (N := N) hd hε] with q core
    exact physical.eq_quotientFlow_of_mem q core
  · exact physical.source_ae_eq_preimage_target hd

end Boltzmann.HardSphere
