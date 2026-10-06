module

public import Boltzmann.Molecule.Definition73AssembledAdmissibility
public import Boltzmann.Molecule.Definition75AllScheduleTimePartition

/-!
# Actual admissibility in the auxiliary chronological sector

Locked source: arXiv:2408.07818v3, Definition 3.7 and Proposition 7.5,
equations (7.11)--(7.13), printed pages 27 and 65--66. The EXISTING
ordering-only chronological sector retains an actual complete atom
schedule and the strict lower bound for every atom, including a singleton.
Its existing exact ordering laws derive both real-time injectivity and
strict parent order, so neither is an added premise here.

Complete regular C-data in that sector give the already defined all-line
trajectory actual global admissibility. Every actual physical collision
occurs strictly after the retained real lower bound. This is proved through
the exact discontinuity-time carrier and original atom times, not from
ambient almost-everywhere tie removal. Nonnegative query time, including
zero when allowed by the real lower bound, is unchanged. Empty lines and
empty atom carriers remain present.

No layer window is silently added to this ordering-only sector. No whole
associated-domain, overlap, physical-indicator, topological-reduction,
singular tie-nullity, or Proposition 7.5 equality is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual auxiliary chronological sector discharges the injectivity
and parent-order conditions of the genuine assembled admissibility theorem. -/
theorem admissibleTrajectory_definition73AssembledTrajectory_of_chronologicalSector
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hC : M.IsCMolecule)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hsector : state.2 ∈ definition75ChronologicalTimeSector schedule tMin) :
    AdmissibleTrajectory epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) := by
  have hinjective : Function.Injective state.2 :=
    (definition75ChronologicalTimeSector_subset_parentOrderedNoTie
      schedule tMin hsector).2.1
  have horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent := by
    intro parent child hparent
    exact definition75ChronologicalTimeSector_time_lt_of_parent hsector hparent
  exact hpath.admissibleTrajectory_definition73AssembledTrajectory_of_injectiveTimes
    labels presentations hepsilon state hC hregular horder hinjective

/-- Every actual assembled collision lies strictly after the sector's real
lower time. The witness atom is recovered through the exact physical
discontinuity set; no negative real event is reinterpreted as time zero. -/
theorem collisionAt_definition73AssembledTrajectory_time_gt_of_chronologicalSector
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hC : M.IsCMolecule)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hsector : state.2 ∈ definition75ChronologicalTimeSector schedule tMin)
    {query : ℝ≥0}
    (collision : CollisionAt epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query) :
    tMin < (query : ℝ) := by
  have hinjective : Function.Injective state.2 :=
    (definition75ChronologicalTimeSector_subset_parentOrderedNoTie
      schedule tMin hsector).2.1
  have horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent := by
    intro parent child hparent
    exact definition75ChronologicalTimeSector_time_lt_of_parent hsector hparent
  have hquery : query ∈ velocityDiscontinuityTimes
      (hpath.definition73AssembledTrajectory labels state.1 state.2) :=
    collisionTimes_subset_velocityDiscontinuityTimes collision
  rw [hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_eq_of_injectiveTimes
    labels presentations hepsilon state hC hregular horder hinjective] at hquery
  rcases hquery with ⟨atom, equal⟩
  change state.2 atom = (query : ℝ) at equal
  rw [← equal]
  exact hsector.1 atom

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
