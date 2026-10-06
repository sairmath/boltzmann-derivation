module

public import Boltzmann.HardSphere.AlexanderOriginalGlobalJacobian
public import Boltzmann.HardSphere.AlexanderOriginalConullImage
public import Boltzmann.HardSphere.AlexanderOriginalFlowInjectivity
public import Boltzmann.HardSphere.AlexanderLocalJacobianMeasure

/-!
# Volume transport of the actual original forward map

The actual finite-horizon trajectory provides unit within-Jacobian data
on the fixed-time regular source. Source uniqueness supplies injectivity;
the genuine reverse comparison supplies a conull actual image. The
ambient-Haar change-of-variables theorem therefore applies without a
measurable collision-word selector or a supplied derivative certificate.

The conclusion is AE measurability of the actual raw representative and
exact preservation of nonoverlap-restricted volume. It is not Borel
measurability of an arbitrary null-modified representative, nor yet an
invariant-domain all-real-time group construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The fixed-time regular source is contained in the exact actual
existence domain, by proved physical construction, not by a carrier field. -/
theorem alexanderOriginalFixedTimeRegularSet_subset_existsDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOriginalFixedTimeRegularSet d N ε T ⊆
      {Z | OriginalDynamicsExistsAt ε Z} := by
  intro Z hZ
  obtain ⟨initial, regular, _⟩ := mem_alexanderOriginalFixedTimeRegularSet_iff.mp hZ
  exact (originalHardSphereTrajectory_existsUnique_of_notMem_exceptional hd hε Z regular initial).exists

/-- Every point of the fixed-time regular source has an actual unit
within-Jacobian for the original time map. Generic nonsimultaneity and
the endpoint conditions are derived from the explicit source carrier;
no local-chart or candidate-trajectory premise is supplied. -/
theorem alexanderOriginalFlow_fixedTimeRegularSet_unitJacobian
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0)
    (Z : Boltzmann.Configuration d N)
    (member : Z ∈ alexanderOriginalFixedTimeRegularSet d N ε T) :
    ∃ L : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
      HasFDerivWithinAt (alexanderOriginalFlow ε T) L
        (alexanderOriginalFixedTimeRegularSet d N ε T) Z ∧ L.det = 1 := by
  obtain ⟨initial, regular, observationFree⟩ :=
    mem_alexanderOriginalFixedTimeRegularSet_iff.mp member
  obtain ⟨constructed, _, _, _⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd hε (extendedGoverningProperty d N ε) Z regular
  let c : ExtendedDynamicsCertificate ε Z := constructed
  have original := c.originalHardSphereTrajectory_of_notMem_exceptional regular initial
  have noSimultaneous := c.noSimultaneousCollisions_of_notMem_exceptional regular
  have initialFree : ¬ OriginalCollisionAt ε c.trajectory 0 := by
    rintro ⟨i, j, ω, collision⟩
    have distance := contactAtNormal_dist hε.le collision.contact
    rw [original.initial] at distance
    exact notMem_linearExceptionalSet_of_dynamical regular (Or.inl (Or.inl ⟨i, j, distance⟩))
  have terminalFree : ¬ OriginalCollisionAt ε c.trajectory T := by
    rintro ⟨i, j, ω, collision⟩
    have distance := contactAtNormal_dist hε.le collision.contact
    have same : c.trajectory T = alexanderOriginalFlow ε T Z :=
      congrFun (original.eq_alexanderOriginalTrajectory hε) T
    rw [same] at distance
    exact observationFree ⟨i, j, distance⟩
  obtain ⟨L, derivative, determinant⟩ :=
    original.exists_unitJacobian_originalFlow hε noSimultaneous T initialFree terminalFree
  exact ⟨L, derivative.mono
    (alexanderOriginalFixedTimeRegularSet_subset_existsDomain hd hε T), determinant⟩

/-- The actual Euclidean original time map is AE measurable and preserves
the literal nonoverlap-restricted volume. The only external parameters
are finite dimension at least two, positive diameter and a nonnegative
observation time. Actual trajectory construction, chronological local
Jacobians, source injectivity and conull image have all been proved.
This conclusion deliberately distinguishes AE measurability from Borel
measurability of the raw total representative on its null fallback set. -/
theorem aemeasurable_map_alexanderOriginalFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    AEMeasurable (alexanderOriginalFlow (d := d) (N := N) ε T)
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)) ∧
      Measure.map (alexanderOriginalFlow ε T)
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)) =
        volume.restrict (Boltzmann.nonoverlapSet d N ε) := by
  classical
  letI := configurationVolume_isAddHaarMeasure d N
  let S := alexanderOriginalFixedTimeRegularSet d N ε T
  have data : ∀ Z : Boltzmann.Configuration d N,
      ∃ L : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
        Z ∈ S → HasFDerivWithinAt (alexanderOriginalFlow ε T) L S Z ∧ L.det = 1 := by
    intro Z
    by_cases member : Z ∈ S
    · obtain ⟨L, derivative, determinant⟩ :=
        alexanderOriginalFlow_fixedTimeRegularSet_unitJacobian hd hε T Z member
      exact ⟨L, fun _ => ⟨derivative, determinant⟩⟩
    · exact ⟨0, fun impossible => (member impossible).elim⟩
  choose L property using data
  apply aemeasurable_map_restrict_eq_of_conull_unitJacobian volume
    (nullMeasurableSet_alexanderOriginalFixedTimeRegularSet hd hε T)
    (alexanderOriginalFixedTimeRegularSet_ae_eq_nonoverlap hd hε T)
    (alexanderOriginalFlow_image_fixedTimeRegularSet_ae_eq_nonoverlap hd hε T)
    (fun Z hZ => (property Z hZ).1)
    ((alexanderOriginalFlow_injOn_existsDomain hε T).mono
      (alexanderOriginalFixedTimeRegularSet_subset_existsDomain hd hε T))
  intro Z hZ
  rw [(property Z hZ).2, abs_one]

end Boltzmann.HardSphere
