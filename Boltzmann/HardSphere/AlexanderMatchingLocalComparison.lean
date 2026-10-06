module

public import Boltzmann.HardSphere.AlexanderMatchingEndcaps
public import Boltzmann.HardSphere.AlexanderMatchingOrdinaryState
public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalUniqueness

/-!
# Matching-window realization and comparison with literal local originals

The same explicit matching candidate is genuinely original on an open
neighborhood of its complete closed horizon, by its constructed free
endcaps. Local original uniqueness therefore identifies it with any
other literal local original path having the same initial phase and an
open source interval containing that horizon.

All observation times, including incoming collision values and both
closed endpoints, are compared as actual labeled configurations before
passing to the existing ordinary collision quotient. Selected pairs are
unordered physically, their oriented normals remain in the construction,
and distinct disjoint roots may coincide. There is no no-simultaneity,
global extension, separately assumed realization, or global-flow
uniqueness premise. No joint continuity of a family of source flows is
asserted by this comparison module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- Any actual local original path on an open neighborhood of the closed
matching horizon, with the same literal initial phase, agrees with the
explicit candidate on the entire closed horizon. The candidate's local
original laws and its two-sided endcaps are constructed from the actual
geometric matching domain, not assumed as a realization premise. -/
theorem matchingRealCandidate_eqOn_of_localOriginal
    {d N m : ℕ} {ε T a b : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N} {Γ : ℝ → Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (window : Icc (0 : ℝ) T ⊆ Ioo a b) (initial : Γ 0 = Z) :
    EqOn (matchingRealCandidate ε M Z) Γ (Icc (0 : ℝ) T) := by
  obtain ⟨c, e, _left, _right, inside, constructed⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon member
  have atZero : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, member.2.1.le⟩
  have atEnd : T ∈ Icc (0 : ℝ) T := ⟨member.2.1.le, le_rfl⟩
  exact constructed.eqOn_Icc_of_eq original member.1
    (inside atZero) (window atZero) (inside atEnd) (window atEnd) member.2.1.le
    ((matchingRealCandidate_initial member).trans initial.symm)

/-- The terminal value of any such literal local original is the exact
coordinate-assembled matching branch endpoint. This is actual phase
equality, not merely quotient equality or collision-count agreement. -/
theorem localOriginal_terminal_eq_matchingChronologyEndpoint
    {d N m : ℕ} {ε T a b : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N} {Γ : ℝ → Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (window : Icc (0 : ℝ) T ⊆ Ioo a b) (initial : Γ 0 = Z) :
    Γ T = matchingChronologyEndpoint ε T M Z := by
  have terminal := matchingRealCandidate_eqOn_of_localOriginal member original window initial
    (show T ∈ Icc (0 : ℝ) T from ⟨member.2.1.le, le_rfl⟩)
  exact terminal.symm.trans (matchingRealCandidate_terminal member)

/-- The actual geometric matching domain alone constructs a literal
finite-window realization on an open neighborhood, with its exact
initial and terminal phases. Any other actual local original with the
same initial phase agrees on this closed horizon. No whole-future
extension or uniqueness of paths outside the horizon is claimed. -/
theorem matchingChronologyDomain_exists_localOriginal_realization
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    ∃ (Γ : ℝ → Boltzmann.Configuration d N) (a b : ℝ),
      a < 0 ∧ T < b ∧ Icc (0 : ℝ) T ⊆ Ioo a b ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b ∧
      Γ 0 = Z ∧ Γ T = matchingChronologyEndpoint ε T M Z ∧
      ∀ (Δ : ℝ → Boltzmann.Configuration d N) (c e : ℝ),
        OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e →
        Icc (0 : ℝ) T ⊆ Ioo c e → Δ 0 = Z → EqOn Γ Δ (Icc (0 : ℝ) T) := by
  obtain ⟨a, b, left, right, window, original⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon member
  refine ⟨matchingRealCandidate ε M Z, a, b, left, right, window, original,
    matchingRealCandidate_initial member, matchingRealCandidate_terminal member, ?_⟩
  intro Δ c e other inside initial
  exact matchingRealCandidate_eqOn_of_localOriginal member other inside initial

/-- At every closed-horizon time, the matching quotient evaluation is
the projection of any actual ordinary lift of the compared local source
state. Equality is proved first in the genuine double ordinary subtype,
using literal phase equality; no continuity or quotient-equality premise
is imposed on the source lift. -/
theorem matchingCollisionQuotientAt_eq_of_localOriginal
    {d N m : ℕ} {ε T a b : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N} {Γ : ℝ → Boltzmann.Configuration d N}
    (hε : 0 < ε) (member : Z ∈ matchingChronologyDomain ε T M)
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (window : Icc (0 : ℝ) T ⊆ Ioo a b) (initial : Γ 0 = Z)
    (t : Icc (0 : ℝ) T) (w : AlexanderOrdinaryConfiguration d N ε)
    (lift : w.1.1 = Γ t) :
    matchingCollisionQuotientAt hε M ⟨Z, member⟩ t = alexanderCollisionQuotientMk hε w := by
  have equal : matchingOrdinaryConfigurationAt M ⟨Z, member⟩ t = w := by
    apply Subtype.ext
    apply Subtype.ext
    exact (matchingRealCandidate_eqOn_of_localOriginal member original window initial t.property).trans
      lift.symm
  exact congrArg (alexanderCollisionQuotientMk hε) equal

end Boltzmann.HardSphere
