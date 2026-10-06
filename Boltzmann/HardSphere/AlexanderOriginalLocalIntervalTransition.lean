module

public import Boltzmann.HardSphere.AlexanderMatchingIntervalTransition
public import Boltzmann.HardSphere.AlexanderSmoothPartialTransition

/-!
# Actual open transitions near every local original observation time

The given path is only a literal original on its actual open interval.
Its interior incoming state constructs a genuine matching center. The
proved uniform free-anchor neighborhood supplies the local partial maps,
and two-sided original uniqueness identifies their values with the given
path. Actual partial inversion therefore connects any two nearby
observations. The matching interval theorem constructs the corresponding
literal originals for every point of the actual open source.

This is not an assumed local extension or trajectory-realization field.
It is the local block used by finite real-time subdivision of a compact
interval. No global original extension or quotient-orbit continuity is
needed for that pure time-cover argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic

/-- Every interior observation of a merely local original has a positive
time neighborhood on which any two actual observations are connected by
a genuine open transition with constructed literal original witnesses. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_local_interval_transition
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (c : Ioo a b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s t : Ioo a b,
      s.1 - c.1 ∈ Ioo (-ρ) ρ → t.1 - c.1 ∈ Ioo (-ρ) ρ →
      ∃ e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
        (AlexanderCollisionQuotient d N ε hε),
        OriginalIntervalTransition hε s.1 t.1 e ∧
        AlexanderSmoothPartialTransition hε e ∧
        original.alexanderCollisionQuotientTrajectory hε s ∈ e.source ∧
        e (original.alexanderCollisionQuotientTrajectory hε s) =
          original.alexanderCollisionQuotientTrajectory hε t := by
  let z := original.alexanderOrdinaryConfigurationAt hε c
  obtain ⟨m, M, δ, hδ, _carrier, domain, _roots, centerPhase⟩ :=
    exists_matchingWindow_of_strictIncoming hε z
      (original.allActiveContactsStrictIncoming hε c.property)
  let W : matchingChronologyDomain (d := d) ε (2 * δ) M :=
    ⟨configurationFreeTransport (-δ) z.1.1, domain⟩
  let q := matchingCenteredQuotientEvaluation hε hδ M W
  obtain ⟨ρ, positive, U, _open, contains, _inChart, neighborhood⟩ :=
    exists_matchingLocalFlow_neighborhood hε hδ M W W
  have source (s : Ioo a b) (near : s.1 - c.1 ∈ Ioo (-ρ) ρ) :
      q ∈ (matchingLocalFlow hε hδ M W (s.1 - c.1)).source ∧
        s.1 - c.1 ∈ Icc (-δ) δ :=
    neighborhood (s.1 - c.1) near q contains
  obtain ⟨u, v, left, right, fullWindow, candidate⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon W.property
  have actual (s : Ioo a b) (near : s.1 - c.1 ∈ Ioo (-ρ) ρ) :
      matchingLocalFlow hε hδ M W (s.1 - c.1) q =
        original.alexanderCollisionQuotientTrajectory hε s := by
    obtain ⟨member, window⟩ := source s near
    have shifted := ((mem_matchingLocalFlow_source_iff hε hδ M W
      (s.1 - c.1) q).mp member).2
    have anchor : matchingTopologicalChart hε hδ M W q = W.1 :=
      matchingTopologicalChart_apply_center hε hδ M W W
    rw [anchor] at shifted
    have observation : (s.1 - c.1) + δ ∈ Icc (0 : ℝ) (2 * δ) := by
      constructor <;> linarith only [window.1, window.2]
    rw [matchingLocalFlow_apply_center hε hδ M W W (s.1 - c.1) shifted observation]
    have baseInside : c.1 ∈ Ioo (u - (δ - c.1)) (v - (δ - c.1)) := by
      constructor <;> linarith only [left, right, hδ]
    have observed := fullWindow observation
    have observeInside : s.1 ∈ Ioo (u - (δ - c.1)) (v - (δ - c.1)) := by
      constructor <;> linarith only [observed.1, observed.2]
    have base : Γ c.1 = matchingRealCandidate ε M W.1 ((δ - c.1) + c.1) := by
      rw [sub_add_cancel]
      exact centerPhase.symm
    have compared := original.eq_at_of_eq_at (candidate.translateTime (δ - c.1)) hε
      c.property baseInside s.property observeInside base
    apply congrArg (alexanderCollisionQuotientMk hε)
    apply Subtype.ext
    apply Subtype.ext
    change matchingRealCandidate ε M W.1 ((s.1 - c.1) + δ) = Γ s.1
    have clock : (s.1 - c.1) + δ = (δ - c.1) + s.1 := by ring
    rw [clock]
    exact compared.symm
  refine ⟨ρ, positive, ?_⟩
  intro s t nearS nearT
  let first := matchingLocalFlow hε hδ M W (s.1 - c.1)
  let second := matchingLocalFlow hε hδ M W (t.1 - c.1)
  have firstSource : q ∈ first.source := (source s nearS).1
  have secondSource : q ∈ second.source := (source t nearT).1
  have firstActual : first q = original.alexanderCollisionQuotientTrajectory hε s := actual s nearS
  have secondActual : second q = original.alexanderCollisionQuotientTrajectory hε t := actual t nearT
  have firstTarget : original.alexanderCollisionQuotientTrajectory hε s ∈ first.target := by
    rw [← firstActual]
    exact first.map_source firstSource
  have inverse : first.symm (original.alexanderCollisionQuotientTrajectory hε s) = q := by
    rw [← firstActual]
    exact first.left_inv firstSource
  refine ⟨first.symm.trans second,
    originalIntervalTransition_matchingLocalFlow hε hδ M W
      (source s nearS).2 (source t nearT).2,
    (alexanderSmoothPartialTransition_matchingLocalFlow hε hδ M W (s.1 - c.1)).symm.trans
      (alexanderSmoothPartialTransition_matchingLocalFlow hε hδ M W (t.1 - c.1)), ?_, ?_⟩
  · change original.alexanderCollisionQuotientTrajectory hε s ∈ first.target ∧
      first.symm (original.alexanderCollisionQuotientTrajectory hε s) ∈ second.source
    exact ⟨firstTarget, by simpa only [inverse] using secondSource⟩
  · change second (first.symm (original.alexanderCollisionQuotientTrajectory hε s)) = _
    rw [inverse]
    exact secondActual

end Boltzmann.HardSphere
