module

public import Boltzmann.HardSphere.AlexanderQuotientConull
public import Boltzmann.HardSphere.AlexanderInvariantQuotientJointContinuity

/-!
# The same physical quotient action with an explicit stationary complement

On the unchanged invariant quotient image, this representative is exactly
the already constructed physical action. Outside that carrier it is the
identity. The complement is not certified as physical and no full-quotient
continuity is asserted. The exact group and inverse laws hold everywhere
because the actual core action stays in the same carrier.

The proved joint continuity on the actual core supplies continuity there
for every fixed real time. Its independently proved conullness for the
canonical quotient volume then yields almost-everywhere measurability of
this same representative. Borel measurability on its null-modified
complement is not assumed. Exact volume preservation and the completed
measurable flow still require the separate physical transport argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set MeasureTheory
open scoped Topology

/-- The actual quotient action, extended stationarily outside its
unchanged invariant physical image. The complement is not physically
certified, and no measurable or continuous section is chosen. -/
def alexanderCollisionQuotientRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (q : AlexanderCollisionQuotient d N ε hε) :
    AlexanderCollisionQuotient d N ε hε := by
  classical
  exact if member : q ∈ alexanderOriginalInvariantQuotientCarrier d N hε then
    (alexanderInvariantQuotientRealTimeEquiv hε t ⟨q, member⟩ :
      AlexanderCollisionQuotient d N ε hε) else q

/-- On every actual invariant point, the representative is exactly the
pre-existing physical quotient action, including incoming collision classes. -/
theorem alexanderCollisionQuotientRealTimeFlow_apply_core
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (q : alexanderOriginalInvariantQuotientCarrier d N hε) :
    alexanderCollisionQuotientRealTimeFlow hε t q.1 =
      (alexanderInvariantQuotientRealTimeEquiv hε t q :
        AlexanderCollisionQuotient d N ε hε) := by
  simp only [alexanderCollisionQuotientRealTimeFlow, dite_eq_left q.property]

/-- The explicitly uncertified complement has stationary values. This
identity is not an original-trajectory assertion on that complement. -/
theorem alexanderCollisionQuotientRealTimeFlow_apply_outside
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (q : AlexanderCollisionQuotient d N ε hε)
    (outside : q ∉ alexanderOriginalInvariantQuotientCarrier d N hε) :
    alexanderCollisionQuotientRealTimeFlow hε t q = q := by
  simp only [alexanderCollisionQuotientRealTimeFlow, dite_eq_right outside]

/-- The actual quotient representative has the exact initial identity
on the full carrier, with its stationary complement kept explicit. -/
theorem alexanderCollisionQuotientRealTimeFlow_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : AlexanderCollisionQuotient d N ε hε) :
    alexanderCollisionQuotientRealTimeFlow hε 0 q = q := by
  classical
  by_cases member : q ∈ alexanderOriginalInvariantQuotientCarrier d N hε
  · simp only [alexanderCollisionQuotientRealTimeFlow, dite_eq_left member,
      alexanderInvariantQuotientRealTimeEquiv_zero, Equiv.refl_apply]
  · exact alexanderCollisionQuotientRealTimeFlow_apply_outside hε 0 q member

/-- Composition keeps the actual chronological order: first `s`, then
`t`. Invariance follows from the genuine core equivalence rather than a
new physical hypothesis on the displayed representative. -/
theorem alexanderCollisionQuotientRealTimeFlow_add
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s t : ℝ)
    (q : AlexanderCollisionQuotient d N ε hε) :
    alexanderCollisionQuotientRealTimeFlow hε (s + t) q =
      alexanderCollisionQuotientRealTimeFlow hε t
        (alexanderCollisionQuotientRealTimeFlow hε s q) := by
  classical
  by_cases member : q ∈ alexanderOriginalInvariantQuotientCarrier d N hε
  · have imageMember := (alexanderInvariantQuotientRealTimeEquiv hε s ⟨q, member⟩).property
    simp only [alexanderCollisionQuotientRealTimeFlow, dite_eq_left member, dite_eq_left imageMember,
      alexanderInvariantQuotientRealTimeEquiv_add, Equiv.trans_apply]
  · simp only [alexanderCollisionQuotientRealTimeFlow, dite_eq_right member]

/-- Negative real time is the actual pointwise inverse of the same
representative. No inverse supplied by a caller or time discretization is used. -/
theorem alexanderCollisionQuotientRealTimeFlow_neg_apply
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (q : AlexanderCollisionQuotient d N ε hε) :
    alexanderCollisionQuotientRealTimeFlow hε (-t)
        (alexanderCollisionQuotientRealTimeFlow hε t q) = q := by
  rw [← alexanderCollisionQuotientRealTimeFlow_add, add_neg_cancel,
    alexanderCollisionQuotientRealTimeFlow_zero]

/-- On every actual invariant initial phase, the representative orbit
is the canonical projection of the literal all-real-time original trajectory. -/
theorem alexanderCollisionQuotientRealTimeFlow_physicalValue
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    alexanderCollisionQuotientRealTimeFlow hε t
        (alexanderInvariantCoreQuotientProjection hε Z) =
      (alexanderOriginalRealTimeTrajectory_spec hε Z).alexanderCollisionQuotientTrajectory hε t := by
  rw [show alexanderInvariantCoreQuotientProjection hε Z =
      (alexanderInvariantCoreEquivQuotientImage hε Z : AlexanderCollisionQuotient d N ε hε)
        from rfl,
    alexanderCollisionQuotientRealTimeFlow_apply_core]
  exact coe_alexanderInvariantQuotientRealTimeEquiv_physicalValue hε t Z

/-- Fixed-time continuity holds on the same actual invariant quotient
carrier, by the separately proved joint physical action continuity. This
does not assert continuity on the stationary complement or a larger domain. -/
theorem continuousOn_alexanderCollisionQuotientRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ContinuousOn (alexanderCollisionQuotientRealTimeFlow (d := d) (N := N) hε t)
      (alexanderOriginalInvariantQuotientCarrier d N hε) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun q : alexanderOriginalInvariantQuotientCarrier d N hε =>
    alexanderCollisionQuotientRealTimeFlow hε t q.1)
  have actual : (fun q : alexanderOriginalInvariantQuotientCarrier d N hε =>
      alexanderCollisionQuotientRealTimeFlow hε t q.1) =
      (fun q => (alexanderInvariantQuotientRealTimeEquiv hε t q :
        AlexanderCollisionQuotient d N ε hε)) := by
    funext q
    exact alexanderCollisionQuotientRealTimeFlow_apply_core hε t q
  rw [actual]
  exact continuous_subtype_val.comp
    (continuous_alexanderInvariantQuotientRealTimeEquiv_timeSlice hε t)

/-- The same total representative is almost everywhere measurable for
the actual quotient volume. The conull core need only be null measurable;
raw Borel measurability of the modified complement is not presumed. -/
theorem aemeasurable_alexanderCollisionQuotientRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ) :
    AEMeasurable (alexanderCollisionQuotientRealTimeFlow (d := d) (N := N) hε t)
      (alexanderCollisionQuotientVolume d N hε) := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε hε) :=
    borelSpace_alexanderCollisionQuotient hε
  have full := ae_mem_alexanderOriginalInvariantQuotientCarrier (N := N) hd hε
  have coreMeasurable : NullMeasurableSet (alexanderOriginalInvariantQuotientCarrier d N hε)
      (alexanderCollisionQuotientVolume d N hε) :=
    MeasurableSet.univ.nullMeasurableSet.congr (eventuallyEqSet_univ.mpr full).symm
  have measurable := (continuousOn_alexanderCollisionQuotientRealTimeFlow hε t).aemeasurable₀
    coreMeasurable
  rw [Measure.restrict_eq_self_of_ae_mem full] at measurable
  exact measurable

end Boltzmann.HardSphere
