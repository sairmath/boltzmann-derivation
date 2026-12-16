module

public import Boltzmann.HardSphere.AlexanderOrdinaryRealTimeVolume
public import Boltzmann.HardSphere.AlexanderQuotientRealTimeRepresentative
public import Boltzmann.HardSphere.AlexanderCompletedMeasure

/-!
# Exact completed-volume preservation of the actual quotient flow

On the actual invariant incoming representatives, the ordinary real-time
map followed by the genuine projection is exactly the physical quotient
action. Both values are the projection of the same original phase path.
The actual ordinary-volume conull core makes this intertwining hold almost
everywhere on the entire representative space, without claiming it for
arbitrary outgoing representatives on the null collision boundary.

The same quotient representative is already AE measurable for its actual
quotient volume. The proved ordinary-volume transport and actual projection
then give exact equality of quotient pushforward measures. The existing
completion theorem upgrades this very map to measure preservation between
the explicitly completed quotient measurable spaces. No measurable section,
new invariant carrier, volume certificate, or replacement representative is
assumed. The stationary complement remains uncertified as physical.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set MeasureTheory

/-- At every actual invariant incoming phase, both routes give the
quotient of the same literal original trajectory value. This preserves
incoming collision endpoints and is not an assertion about a chosen section's
topological or measure-theoretic regularity. -/
theorem alexanderOrdinaryRealTimeFlow_quotient_at_core
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    alexanderCollisionQuotientMk hε
        (alexanderOrdinaryRealTimeFlow hε t (alexanderInvariantCoreIncomingConfiguration hε Z).1) =
      alexanderCollisionQuotientRealTimeFlow hε t (alexanderInvariantCoreQuotientProjection hε Z) := by
  rw [alexanderCollisionQuotientRealTimeFlow_physicalValue]
  apply congrArg (alexanderCollisionQuotientMk hε)
  apply Subtype.ext
  apply Subtype.ext
  change (alexanderOrdinaryRealTimeFlow hε t
      (alexanderInvariantCoreIncomingConfiguration hε Z).1).1.1 =
    alexanderOriginalRealTimeTrajectory hε Z t
  rw [coe_alexanderOrdinaryRealTimeFlow]
  exact congrFun (alexanderOriginalRealTimeFlow_eq_trajectory hε Z) t

/-- The actual ordinary map and actual quotient representative intertwine
almost everywhere for the literal ordinary volume. No equality is asserted
on arbitrary outgoing representatives outside the actual incoming core. -/
theorem alexanderOrdinaryRealTimeFlow_quotient_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ) :
    (fun z : AlexanderOrdinaryConfiguration d N ε =>
      alexanderCollisionQuotientMk hε (alexanderOrdinaryRealTimeFlow hε t z)) =ᵐ[
        alexanderOrdinaryVolume d N ε]
      (fun z => alexanderCollisionQuotientRealTimeFlow hε t (alexanderCollisionQuotientMk hε z)) := by
  have core := (measurePreserving_alexanderOrdinaryAmbient (N := N) hd hε).quasiMeasurePreserving.ae
    (ae_mem_alexanderOriginalInvariantCarrier (N := N) hd hε)
  filter_upwards [core] with z member
  let Z : alexanderOriginalInvariantCarrier d N ε := ⟨z.1.1, member⟩
  have same : (alexanderInvariantCoreIncomingConfiguration hε Z).1 = z := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have actual := alexanderOrdinaryRealTimeFlow_quotient_at_core hε t Z
  change alexanderCollisionQuotientMk hε
      (alexanderOrdinaryRealTimeFlow hε t (alexanderInvariantCoreIncomingConfiguration hε Z).1) =
    alexanderCollisionQuotientRealTimeFlow hε t
      (alexanderCollisionQuotientMk hε (alexanderInvariantCoreIncomingConfiguration hε Z).1) at actual
  simpa only [same] using actual

/-- The same actual quotient representative is AE measurable and has
exactly the original quotient volume as its pushforward for every real time.
The equality follows from actual physical intertwining and ordinary-volume
preservation, not an assumed measurable conjugacy of incoming sections. -/
theorem aemeasurable_map_alexanderCollisionQuotientRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ) :
    AEMeasurable (alexanderCollisionQuotientRealTimeFlow (d := d) (N := N) hε t)
        (alexanderCollisionQuotientVolume d N hε) ∧
      Measure.map (alexanderCollisionQuotientRealTimeFlow hε t)
          (alexanderCollisionQuotientVolume d N hε) =
        alexanderCollisionQuotientVolume d N hε := by
  let projection := alexanderCollisionQuotientMk (d := d) (N := N) hε
  let Ω := alexanderOrdinaryRealTimeFlow (d := d) (N := N) hε t
  let G := alexanderCollisionQuotientRealTimeFlow (d := d) (N := N) hε t
  let μ := alexanderOrdinaryVolume d N ε
  have projectMeasurable : Measurable projection := measurable_alexanderCollisionQuotientMk hε
  have measurable : AEMeasurable G (Measure.map projection μ) :=
    aemeasurable_alexanderCollisionQuotientRealTimeFlow hd hε t
  have source : AEMeasurable Ω μ ∧ Measure.map Ω μ = μ :=
    aemeasurable_map_alexanderOrdinaryRealTimeFlow hd hε t
  have actual : projection ∘ Ω =ᵐ[μ] G ∘ projection :=
    alexanderOrdinaryRealTimeFlow_quotient_ae hd hε t
  refine ⟨measurable, ?_⟩
  change Measure.map G (Measure.map projection μ) = Measure.map projection μ
  calc
    Measure.map G (Measure.map projection μ) = Measure.map (G ∘ projection) μ :=
      AEMeasurable.map_map_of_aemeasurable measurable projectMeasurable.aemeasurable
    _ = Measure.map (projection ∘ Ω) μ := Measure.map_congr actual.symm
    _ = Measure.map projection (Measure.map Ω μ) :=
      (AEMeasurable.map_map_of_aemeasurable projectMeasurable.aemeasurable source.1).symm
    _ = Measure.map projection μ := by rw [source.2]

/-- The actual quotient representative preserves the actual completed
quotient volume. The type tags retain both completed sigma-algebras, and
the map is unchanged. Only finite Euclidean dimension at least two and
positive sphere diameter are physical hypotheses. -/
theorem measurePreserving_alexanderCollisionQuotientRealTimeFlow_completed
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ) :
    @MeasurePreserving
      (NullMeasurableSpace (AlexanderCollisionQuotient d N ε hε)
        (alexanderCollisionQuotientVolume d N hε))
      (NullMeasurableSpace (AlexanderCollisionQuotient d N ε hε)
        (alexanderCollisionQuotientVolume d N hε))
      (NullMeasurableSpace.instMeasurableSpace (μ := alexanderCollisionQuotientVolume d N hε))
      (NullMeasurableSpace.instMeasurableSpace (μ := alexanderCollisionQuotientVolume d N hε))
      (alexanderCollisionQuotientRealTimeFlow hε t)
      (alexanderCollisionQuotientVolume d N hε).completion
      (alexanderCollisionQuotientVolume d N hε).completion := by
  obtain ⟨measurable, preserves⟩ :=
    aemeasurable_map_alexanderCollisionQuotientRealTimeFlow (N := N) hd hε t
  exact measurePreserving_completed_of_aemeasurable_map_eq measurable preserves

end Boltzmann.HardSphere
