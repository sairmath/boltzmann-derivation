module

public import Boltzmann.HardSphere.AlexanderOriginalTimeShift
public import Boltzmann.HardSphere.AlexanderOriginalWellPosedness

/-!
# The actual original forward dynamics on its exact existence domain

An existing original path is chosen only when one exists. Outside that
domain the raw representative is stationary and is not claimed to satisfy
the original laws. Source-level uniqueness identifies every such choice,
and the genuine restart theorem proves invariance and the semigroup law.
No measurability, volume preservation, inverse, or negative-time extension
is asserted by this forward construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

/-- The exact phase-domain on which a literal original trajectory exists.
This predicate adds no uniqueness or regularity field. -/
def OriginalDynamicsExistsAt {d N : ℕ} (ε : ℝ)
    (Z : Boltzmann.Configuration d N) : Prop :=
  ∃ γ : RawTrajectory d N, OriginalHardSphereTrajectory ε Z γ

/-- Choose an actual original trajectory on its existence domain, with a
stationary raw fallback elsewhere. The fallback is explicitly uncertified. -/
def alexanderOriginalTrajectory {d N : ℕ} (ε : ℝ)
    (Z : Boltzmann.Configuration d N) : RawTrajectory d N := by
  classical
  exact if existsPath : OriginalDynamicsExistsAt ε Z then Classical.choose existsPath
    else fun _ => Z

/-- The forward phase map of the chosen actual original path. -/
def alexanderOriginalFlow {d N : ℕ} (ε : ℝ) (t : ℝ≥0)
    (Z : Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  alexanderOriginalTrajectory ε Z t

/-- The chosen path obeys the literal original laws exactly on the
displayed existence domain, not on the stationary fallback states. -/
theorem alexanderOriginalTrajectory_spec
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (existsPath : OriginalDynamicsExistsAt ε Z) :
    OriginalHardSphereTrajectory ε Z (alexanderOriginalTrajectory ε Z) := by
  unfold alexanderOriginalTrajectory
  rw [dite_eq_left existsPath]
  exact Classical.choose_spec existsPath

/-- Any actual original trajectory equals the chosen one, by the proved
source-level uniqueness theorem, not by a selection premise. -/
theorem OriginalHardSphereTrajectory.eq_alexanderOriginalTrajectory
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) :
    γ = alexanderOriginalTrajectory ε Z :=
  original.trajectory_eq (alexanderOriginalTrajectory_spec ⟨γ, original⟩) hε

/-- The exact original existence domain is forward invariant, including
incoming collision states reached at a restart time. -/
theorem OriginalDynamicsExistsAt.flow
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (existsPath : OriginalDynamicsExistsAt ε Z) (s : ℝ≥0) :
    OriginalDynamicsExistsAt ε (alexanderOriginalFlow ε s Z) :=
  ⟨alexanderRawTrajectoryTimeShift (alexanderOriginalTrajectory ε Z) s,
    (alexanderOriginalTrajectory_spec existsPath).timeShift s⟩

/-- The raw representative has the initial identity both on the certified
domain and on its explicitly stationary complement. -/
theorem alexanderOriginalFlow_zero
    {d N : ℕ} (ε : ℝ) (Z : Boltzmann.Configuration d N) :
    alexanderOriginalFlow ε 0 Z = Z := by
  by_cases existsPath : OriginalDynamicsExistsAt ε Z
  · exact (alexanderOriginalTrajectory_spec existsPath).initial
  · simp only [alexanderOriginalFlow, alexanderOriginalTrajectory, dite_eq_right existsPath]

/-- The actual original forward maps satisfy the semigroup law. It follows
from exact restart and arbitrary-original uniqueness on the certified
domain, and from the stationary fallback off that domain. No almost-
everywhere equality is promoted to an everywhere claim. -/
theorem alexanderOriginalFlow_add
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s t : ℝ≥0)
    (Z : Boltzmann.Configuration d N) :
    alexanderOriginalFlow ε (s + t) Z =
      alexanderOriginalFlow ε t (alexanderOriginalFlow ε s Z) := by
  by_cases existsPath : OriginalDynamicsExistsAt ε Z
  · have restart := (alexanderOriginalTrajectory_spec existsPath).timeShift s
    have same := restart.eq_alexanderOriginalTrajectory hε
    exact congrFun same t
  · have stationary (u : ℝ≥0) : alexanderOriginalFlow ε u Z = Z := by
      simp only [alexanderOriginalFlow, alexanderOriginalTrajectory, dite_eq_right existsPath]
    rw [stationary (s + t), stationary s, stationary t]

/-- Almost every nonoverlapping initial configuration is in the exact
original existence domain; the fallback is therefore unused there almost
everywhere. This is not a measurability theorem for the phase maps. -/
theorem originalDynamicsExistsAt_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      OriginalDynamicsExistsAt ε Z := by
  filter_upwards [originalHardSphereTrajectory_existsUnique_ae (N := N) hd hε] with Z hex
  exact hex.exists

end Boltzmann.HardSphere
