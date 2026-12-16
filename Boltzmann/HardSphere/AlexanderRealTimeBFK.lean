module

public import Boltzmann.HardSphere.AlexanderOriginalRealTimeVolume
public import Boltzmann.HardSphere.AlexanderRealTimeNonsimultaneity

/-!
# Actual almost-everywhere real-time nonsimultaneity and the BFK bound

At each negative integer origin, the real-time volume law pulls the
proved dynamical exceptional-set exclusion back to almost every initial
nonoverlapping state. A countable intersection makes all those exclusions
simultaneous. Each genuine original suffix then equals a constructed
regular original trajectory by source uniqueness, so its nonsimultaneity
is proved rather than supplied as a hypothesis.

The cofinal suffix theorem gives nonsimultaneity on the whole real line.
The actual real-time collision carrier is finite and obeys the same single
BFK constant. No two half-line bounds are added. Finally, actual real-time
uniqueness transfers both statements to every original trajectory through
almost every initial state, not only the selected flow representative.

The finite equal-sphere Euclidean scope, dimension at least two, positive
diameter and literal nonoverlap-restricted volume are explicit throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

private theorem original_noSimultaneous_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hd : 2 ≤ d) (hε : 0 < ε)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) :
    NoSimultaneousCollisions ε γ := by
  obtain ⟨constructed, _, _, _⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd hε (extendedGoverningProperty d N ε) Z regular
  let c : ExtendedDynamicsCertificate ε Z := constructed
  have initial : Boltzmann.Nonoverlap ε Z := by
    simpa only [original.initial] using original.remainsNonoverlapping 0
  have reference := c.originalHardSphereTrajectory_of_notMem_exceptional regular initial
  have equal : γ = c.trajectory := original.trajectory_eq reference hε
  simpa only [equal] using c.noSimultaneousCollisions_of_notMem_exceptional regular

/-- Almost every physical initial state avoids the proved dynamical bad
set at every negative integer time under the actual real-time map. This
is a countable AE intersection of genuine volume-law pullbacks. -/
theorem alexanderOriginalRealTimeFlow_negativeNat_notMem_exceptional_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∀ n : ℕ, alexanderOriginalRealTimeFlow hε (-(n : ℝ)) Z ∉
        alexanderDynamicalExceptionalSet d N ε := by
  have base : ∀ᵐ Y : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Y ∉ alexanderDynamicalExceptionalSet d N ε :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) hε))
  apply ae_all_iff.mpr
  intro n
  obtain ⟨measurable, preserves⟩ :=
    aemeasurable_map_alexanderOriginalRealTimeFlow (N := N) hd hε (-(n : ℝ))
  have pushed : ∀ᵐ Y : Boltzmann.Configuration d N
      ∂Measure.map (alexanderOriginalRealTimeFlow hε (-(n : ℝ)))
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)),
      Y ∉ alexanderDynamicalExceptionalSet d N ε := by
    rw [preserves]
    exact base
  exact ae_of_ae_map measurable pushed

/-- Almost every actual real-time trajectory has no simultaneous distinct
unordered colliding pairs. Nonsimultaneity is derived from genuine source
uniqueness at countably many regular past origins, not assumed of the
real-time path or inferred from its collision count. -/
theorem alexanderOriginalRealTimeFlow_noSimultaneousCollisions_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      RealTimeNoSimultaneousCollisions ε (fun t => alexanderOriginalRealTimeFlow hε t Z) := by
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) hd hε,
    alexanderOriginalRealTimeFlow_negativeNat_notMem_exceptional_ae (N := N) hd hε]
    with Z original regular
  apply original.noSimultaneousCollisions_of_nat_restrictFrom
  intro n
  exact original_noSimultaneous_of_notMem_exceptional
    (original.restrictFrom (-(n : ℝ))) hd hε (regular n)

/-- The actual collision carrier on the entire real time axis is finite
and has the single BFK bound for almost every nonoverlapping initial
state. Local finiteness and nonsimultaneity are conclusions of the proved
source construction, not additional inputs to this AE theorem. -/
theorem alexanderOriginalRealTimeFlow_collisionBound_bFK_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      (realTimeOriginalCollisionTimes ε (fun t => alexanderOriginalRealTimeFlow hε t Z)).Finite ∧
        ((realTimeOriginalCollisionTimes ε
          (fun t => alexanderOriginalRealTimeFlow hε t Z)).ncard : ℝ) ≤ bFKCollisionBound N := by
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) hd hε,
    alexanderOriginalRealTimeFlow_noSimultaneousCollisions_ae (N := N) hd hε]
    with Z original noSimultaneous
  exact original.globalCollisionBound_bFK hε noSimultaneous

/-- For almost every initial physical state, every literal original
real-time trajectory through that state is nonsimultaneous and has a
finite actual collision carrier with the same BFK bound. The AE set is
chosen before quantifying over candidate trajectories. -/
theorem realTimeOriginalHardSphereTrajectory_collision_properties_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∀ Γ : ℝ → Boltzmann.Configuration d N,
        RealTimeOriginalHardSphereTrajectory ε Γ → Γ 0 = Z →
          RealTimeNoSimultaneousCollisions ε Γ ∧
            (realTimeOriginalCollisionTimes ε Γ).Finite ∧
              ((realTimeOriginalCollisionTimes ε Γ).ncard : ℝ) ≤ bFKCollisionBound N := by
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) hd hε,
    alexanderOriginalRealTimeFlow_noSimultaneousCollisions_ae (N := N) hd hε,
    alexanderOriginalRealTimeFlow_collisionBound_bFK_ae (N := N) hd hε]
    with Z constructed noSimultaneous bound
  intro Γ original initial
  have equal : Γ = (fun t => alexanderOriginalRealTimeFlow hε t Z) :=
    original.trajectory_eq_of_eq_at constructed hε 0
      (initial.trans (alexanderOriginalRealTimeFlow_zero hε Z).symm)
  simpa only [equal] using And.intro noSimultaneous bound

end Boltzmann.HardSphere
