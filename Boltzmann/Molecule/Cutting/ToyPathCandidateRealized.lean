module

public import Boltzmann.Molecule.Cutting.ToyPathCandidatePhysicalReduction
public import Boltzmann.Molecule.Cutting.ToyPathCandidateTrajectoryCarrier

/-!
# Actual reduction on the original candidate particle carrier

The constructed complete separated trajectory is read through the original
particle-line labels onto exactly the carrier required by the existing
associated-reduction predicate. The actual reduction is supplied by the
proved physical construction, rather than left as an input. Both the time
width and diameter are the same in the trajectory and the predicate.

This is an actual topological-reduction realization. It does not assert
that a prescribed flow selected elsewhere equals this trajectory, or that
a chosen density or operator contribution is nonzero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

/-- The original candidate's exact line-count carrier has a constructed
trajectory satisfying the original associated-reduction predicate and
non-overlap at every original time. The bound precedes the diameter. -/
theorem candidate_actual_associated_reduction_on_original_carrier
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) (hm : 2 ≤ m)
    (tau : PositiveLayerWidth) :
    let M := candidate parameters hL m hcap₁ hcap₂
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      let gamma := candidateTrajectoryOnLineCount parameters hL m hcap₁ hcap₂
        (toySeparatedPolygonTrajectory m (tau.1 : ℝ) u epsilon)
      reducesByAssociatedTopologicalReductionCertificate 3 M.data epsilon tau gamma ∧
        ∀ time : ℝ≥0, Nonoverlap epsilon (gamma time) := by
  obtain ⟨eta, heta, hreductions⟩ := candidate_associated_topological_reduction
    parameters hL m hcap₁ hcap₂ hm (tau.1 : ℝ) tau.2
  refine ⟨eta, heta, ?_⟩
  intro u hu epsilon hepsilon
  obtain ⟨reduction, _, _, hnonoverlap⟩ := hreductions u hu epsilon hepsilon
  refine ⟨candidate_reducesByAssociatedTopologicalReductionCertificate
    parameters hL m hcap₁ hcap₂ tau reduction, ?_⟩
  intro time
  exact (candidateTrajectoryOnLineCount_nonoverlap_iff parameters hL m hcap₁ hcap₂
    (toySeparatedPolygonTrajectory m (tau.1 : ℝ) u epsilon) epsilon time).mpr (hnonoverlap time)

end Boltzmann.Molecule.ToyPathSequence
