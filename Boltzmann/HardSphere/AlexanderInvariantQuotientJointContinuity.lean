module

public import Boltzmann.HardSphere.AlexanderInvariantQuotientLocalMatching
public import Boltzmann.HardSphere.AlexanderLocalActionContinuity

/-!
# Joint continuity of the actual invariant quotient flow

The already constructed real-time group acts on the unchanged quotient
image of the genuine past-complete carrier. Its exact group laws and
continuous original orbits are existing theorems. The actual matching
charts now supply jointly continuous zero-time windows at every point
of this same carrier. The internal real-action theorem promotes these
proved local windows to joint continuity everywhere.

Every time slice consequently gives a genuine homeomorphism, with the
existing negative-time equivalence as inverse. No new action, global
continuity, incoming-section homeomorphism, local realization or source
extension premise is added. This is topological flow continuity, not a
claim about smoothness on the possibly nonopen invariant carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- The existing invariant quotient real-time action is jointly
continuous in the actual subspace topology. All local continuity inputs
are supplied by constructed matching charts and actual original paths. -/
theorem continuous_alexanderInvariantQuotientRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : ℝ × alexanderOriginalInvariantQuotientCarrier d N hε =>
      alexanderInvariantQuotientRealTimeEquiv hε p.1 p.2) := by
  apply continuous_realAction_of_local_joint
    (fun t q => alexanderInvariantQuotientRealTimeEquiv hε t q)
  · intro q
    rw [alexanderInvariantQuotientRealTimeEquiv_zero]
    rfl
  · intro s t q
    exact congrArg
      (fun E : Equiv.Perm (alexanderOriginalInvariantQuotientCarrier d N hε) => E q)
      (alexanderInvariantQuotientRealTimeEquiv_add hε s t)
  · exact continuous_alexanderInvariantQuotientRealTimeEquiv_orbit hε
  · exact exists_local_jointContinuity_alexanderInvariantQuotientRealTimeEquiv hε

/-- Each fixed real-time slice is continuous on the same genuine
invariant quotient carrier, as a consequence of the actual joint map. -/
theorem continuous_alexanderInvariantQuotientRealTimeEquiv_timeSlice
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Continuous (alexanderInvariantQuotientRealTimeEquiv (d := d) (N := N) hε t) := by
  exact (continuous_alexanderInvariantQuotientRealTimeEquiv hε).comp
    (f := fun q : alexanderOriginalInvariantQuotientCarrier d N hε => (t, q))
    (g := fun p : ℝ × alexanderOriginalInvariantQuotientCarrier d N hε =>
      alexanderInvariantQuotientRealTimeEquiv hε p.1 p.2)
    (show Continuous (fun q : alexanderOriginalInvariantQuotientCarrier d N hε => (t, q)) by
      fun_prop)

/-- The actual real-time equivalence is a homeomorphism of the precise
invariant quotient image. Its inverse is the existing negative-time map,
whose continuity is proved from the same genuine joint action. -/
def alexanderInvariantQuotientRealTimeHomeomorph
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    alexanderOriginalInvariantQuotientCarrier d N hε ≃ₜ
      alexanderOriginalInvariantQuotientCarrier d N hε where
  toEquiv := alexanderInvariantQuotientRealTimeEquiv hε t
  continuous_toFun := continuous_alexanderInvariantQuotientRealTimeEquiv_timeSlice hε t
  continuous_invFun := by
    change Continuous (alexanderInvariantQuotientRealTimeEquiv (d := d) (N := N) hε t).symm
    rw [← alexanderInvariantQuotientRealTimeEquiv_neg hε t]
    exact continuous_alexanderInvariantQuotientRealTimeEquiv_timeSlice hε (-t)

/-- The homeomorphism preserves the literal existing real-time action;
only its proved topological regularity has been packaged. -/
theorem alexanderInvariantQuotientRealTimeHomeomorph_apply
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (q : alexanderOriginalInvariantQuotientCarrier d N hε) :
    alexanderInvariantQuotientRealTimeHomeomorph hε t q =
      alexanderInvariantQuotientRealTimeEquiv hε t q := rfl

end Boltzmann.HardSphere
