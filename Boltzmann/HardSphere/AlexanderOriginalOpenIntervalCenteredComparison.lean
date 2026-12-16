module

public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalUniqueness
public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalBackwardUniqueness

/-!
# Literal local comparison from a common interior state

The already proved forward and backward comparison theorems combine at
an arbitrary common interior time. Every observed time remains inside
both actual open source intervals. In particular, equality propagates
across an incoming collision value in either direction without replacing
it by the right limit. This is comparison of two given local originals,
not existence of an extension, a reverse path or a smooth coordinate map.

No matching, nonsimultaneity, finite event carrier, local realization
certificate or separate uniqueness premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- Two literal local originals agreeing at one common interior incoming
state agree at any other common interior time, in either time direction.
The interval between the two observations stays in both source intervals. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.eq_at_of_eq_at
    {d N : ℕ} {ε a b c e q s : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (hε : 0 < ε) (hq : q ∈ Ioo a b) (hq' : q ∈ Ioo c e)
    (hs : s ∈ Ioo a b) (hs' : s ∈ Ioo c e)
    (state : Γ q = Δ q) : Γ s = Δ s := by
  rcases le_total q s with forward | backward
  · exact (original.eqOn_Icc_of_eq other hε hq hq' hs hs' forward state)
      ⟨forward, le_rfl⟩
  · exact (original.eqOn_Icc_of_terminal_eq other hε hs hs' hq hq' backward state)
      ⟨le_rfl, backward⟩

/-- A common interior incoming state determines the actual path on the
entire intersection of its two given open source intervals. No behavior
at the excluded source endpoints or beyond the overlap is asserted. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.eqOn_inter_of_eq_at
    {d N : ℕ} {ε a b c e q : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (hε : 0 < ε) (hq : q ∈ Ioo a b) (hq' : q ∈ Ioo c e)
    (state : Γ q = Δ q) : EqOn Γ Δ (Ioo a b ∩ Ioo c e) := by
  intro s hs
  exact original.eq_at_of_eq_at other hε hq hq' hs.1 hs.2 state

end Boltzmann.HardSphere
