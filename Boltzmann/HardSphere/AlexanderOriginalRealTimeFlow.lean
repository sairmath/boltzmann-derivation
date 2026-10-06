module

public import Boltzmann.HardSphere.AlexanderOriginalInvariantFlow
public import Boltzmann.HardSphere.AlexanderRealTimeEquivExtension
public import Boltzmann.HardSphere.AlexanderRealTimeLocalRealization
public import Boltzmann.HardSphere.AlexanderRealTimeOriginalUniqueness

/-!
# The actual all-real-time original flow on a conull invariant carrier

The nonnegative-time equivalences arise from actual original trajectories
on the arbitrarily-long-past carrier. Their real-time extension has actual
original suffixes from every real starting time. Local realization then
proves all literal real-time physical laws, not just an algebraic group
law. Original source uniqueness also proves uniqueness against any other
literal real-time path, not merely against the selected construction.

The finite equal-sphere Euclidean scope is explicit. This module asserts
neither reflecting-wall dynamics nor the full infinite-system thesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The actual original real-time equivalence on its past-complete source.
Negative time is defined using a proved inverse on this same carrier. -/
def alexanderOriginalRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    alexanderOriginalInvariantCarrier d N ε ≃ alexanderOriginalInvariantCarrier d N ε :=
  nnrealEquivRealExtension (alexanderOriginalInvariantEquiv hε) t

/-- Every nonnegative real time is exactly the original positive map. -/
theorem alexanderOriginalRealTimeEquiv_coe
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    alexanderOriginalRealTimeEquiv (d := d) (N := N) hε (t : ℝ) =
      alexanderOriginalInvariantEquiv hε t :=
  nnrealEquivRealExtension_coe (alexanderOriginalInvariantEquiv hε)
    (alexanderOriginalInvariantEquiv_zero hε) t

/-- The real-time physical equivalence has the exact zero identity. -/
theorem alexanderOriginalRealTimeEquiv_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    alexanderOriginalRealTimeEquiv (d := d) (N := N) hε 0 =
      Equiv.refl (alexanderOriginalInvariantCarrier d N ε) :=
  nnrealEquivRealExtension_zero (alexanderOriginalInvariantEquiv hε)
    (alexanderOriginalInvariantEquiv_zero hε)

/-- Real-time composition keeps the actual chronological order: first s,
then t. The equality holds everywhere on the same invariant carrier. -/
theorem alexanderOriginalRealTimeEquiv_add
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s t : ℝ) :
    alexanderOriginalRealTimeEquiv (d := d) (N := N) hε (s + t) =
      (alexanderOriginalRealTimeEquiv hε s).trans (alexanderOriginalRealTimeEquiv hε t) := by
  exact nnrealEquivRealExtension_add (alexanderOriginalInvariantEquiv hε)
    (fun u v Z => congrArg (fun e : Equiv.Perm (alexanderOriginalInvariantCarrier d N ε) => e Z)
      (alexanderOriginalInvariantEquiv_add hε u v)) s t

/-- Negative time is the actual inverse on the proved physical carrier. -/
theorem alexanderOriginalRealTimeEquiv_neg
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    alexanderOriginalRealTimeEquiv (d := d) (N := N) hε (-t) =
      (alexanderOriginalRealTimeEquiv hε t).symm :=
  nnrealEquivRealExtension_neg (alexanderOriginalInvariantEquiv hε) t

/-- The literal configuration-valued all-real-time phase path of a state
in the proved invariant carrier. -/
def alexanderOriginalRealTimeTrajectory
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Z : alexanderOriginalInvariantCarrier d N ε) : ℝ → Boltzmann.Configuration d N :=
  fun t => (alexanderOriginalRealTimeEquiv hε t Z : Boltzmann.Configuration d N)

/-- The chosen real-time path starts at the displayed physical state. -/
theorem alexanderOriginalRealTimeTrajectory_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    alexanderOriginalRealTimeTrajectory hε Z 0 = Z := by
  simp only [alexanderOriginalRealTimeTrajectory, alexanderOriginalRealTimeEquiv_zero,
    Equiv.refl_apply]

/-- Every translated suffix of the real-time path is a genuinely certified
original trajectory. This is derived from the actual group law and source
existence, not imposed as a field of the real-time construction. -/
theorem alexanderOriginalRealTimeTrajectory_original_suffix
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Z : alexanderOriginalInvariantCarrier d N ε) (a : ℝ) :
    OriginalHardSphereTrajectory ε (alexanderOriginalRealTimeTrajectory hε Z a)
      (realTimeTrajectoryRestrictFrom (alexanderOriginalRealTimeTrajectory hε Z) a) := by
  have original := alexanderOriginalTrajectory_spec
    (alexanderOriginalRealTimeEquiv hε a Z).property.1
  have same : realTimeTrajectoryRestrictFrom (alexanderOriginalRealTimeTrajectory hε Z) a =
      alexanderOriginalTrajectory ε (alexanderOriginalRealTimeTrajectory hε Z a) := by
    funext u
    change ((alexanderOriginalRealTimeEquiv hε (a + (u : ℝ)) Z) : Boltzmann.Configuration d N) = _
    rw [alexanderOriginalRealTimeEquiv_add, Equiv.trans_apply, alexanderOriginalRealTimeEquiv_coe]
    rfl
  rw [same]
  exact original

/-- The constructed real-time path obeys all literal original laws:
nonoverlap, position continuity, incoming left continuity, actual binary
reflection, collision/discontinuity equivalence and particlewise free
flight. These are consequences, not fields supplied to the construction. -/
theorem alexanderOriginalRealTimeTrajectory_spec
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    RealTimeOriginalHardSphereTrajectory ε (alexanderOriginalRealTimeTrajectory hε Z) := by
  apply realTimeOriginalHardSphereTrajectory_of_original_suffixes
  intro t
  exact ⟨t - 1, sub_one_lt t, alexanderOriginalRealTimeTrajectory_original_suffix hε Z (t - 1)⟩

/-- Almost every nonoverlapping Euclidean initial state has exactly one
literal original trajectory on the whole real line. Neither a backward
path nor a flow certificate is assumed. The dimension and positive-diameter
hypotheses remain explicit in this source-level existence conclusion. -/
theorem realTimeOriginalHardSphereTrajectory_existsUnique_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∃! Γ : ℝ → Boltzmann.Configuration d N,
        RealTimeOriginalHardSphereTrajectory ε Γ ∧ Γ 0 = Z := by
  filter_upwards [ae_mem_alexanderOriginalInvariantCarrier (N := N) hd hε] with Z member
  let initial : alexanderOriginalInvariantCarrier d N ε := ⟨Z, member⟩
  refine ⟨alexanderOriginalRealTimeTrajectory hε initial,
    ⟨alexanderOriginalRealTimeTrajectory_spec hε initial,
      alexanderOriginalRealTimeTrajectory_zero hε initial⟩, ?_⟩
  intro Γ property
  apply property.1.trajectory_eq_of_eq_at (alexanderOriginalRealTimeTrajectory_spec hε initial) hε 0
  exact property.2.trans (alexanderOriginalRealTimeTrajectory_zero hε initial).symm

end Boltzmann.HardSphere
