module

public import Boltzmann.Molecule.Definition73ActualReductionTrajectoryUniqueness
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity

/-!
# Physical-initial uniqueness within each actual molecular labeling

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24 and Proposition 7.5, printed pages 27--28 and 32--33,
65--67. The exceptional set is taken in ordinary PHYSICAL initial
configuration volume, after fixing the molecule, diameter and layer width.
Only afterward are arbitrary actual normalized reductions considered.

Two such reductions with the same physical initial configuration AND the
same induced line/particle equivalence have exactly the same complete
original absolute phase/time state and the same physical trajectory on
the ORIGINAL closed local window. Bottom equality follows from the actual
initial-coordinate theorem, not from an assumed coordinate alignment.
Regularity comes from the genuine uniform physical-initial AE theorem.

The labeling condition is essential to this statement: equal physical
initial configurations alone do not identify original line-indexed bottom
tuples for different induced labelings. No uniqueness across those fibers,
global off-window equality, reduction existence, measurable choice,
prescribed-governing identity, indicator identity or Proposition 7.5
closure is asserted. All original particles, empty ends and boundary
times remain, and the complete clock origin is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- At ordinary almost every physical initial configuration, every pair
of actual reductions in the SAME induced-label fiber has the same original
coordinates and the same physical path on the original closed window. -/
theorem ae_definition73PhysicalInitial_actualReduction_unique_of_same_labeling
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma₁ gamma₂ : RawTrajectory d data.incidence.lineCount)
        (first : AssociatedTopologicalReduction data epsilon gamma₁ tau.1)
        (second : AssociatedTopologicalReduction data epsilon gamma₂ tau.1),
        gamma₁ 0 = initial → gamma₂ 0 = initial →
        first.lineParticleEquiv = second.lineParticleEquiv →
        (first.absoluteClockEdgePhase, first.absoluteClockAtomTimes) =
          (second.absoluteClockEdgePhase, second.absoluteClockAtomTimes) ∧
        Set.EqOn gamma₁ gamma₂ (associatedReductionTimeWindow data tau.1) := by
  filter_upwards
    [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      hpath presentations hd he tau] with initial good
  intro gamma₁ gamma₂ first second firstInitial secondInitial sameLabels
  have firstBoundary :=
    first.absoluteBottom_eq_clocked_inverse_normalizedInitial first.lineParticleEquiv
  have secondBoundary :=
    second.absoluteBottom_eq_clocked_inverse_normalizedInitial second.lineParticleEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at firstBoundary secondBoundary
  have sameBottom :
      definition73BottomEndPhaseRestriction first.absoluteClockEdgePhase =
        definition73BottomEndPhaseRestriction second.absoluteClockEdgePhase := by
    rw [firstBoundary, secondBoundary, firstInitial, secondInitial, sameLabels]
    rfl
  have sameState := schedule.eq_of_regularContact_of_bottomEndPhase_eq
    hpath presentations epsilon sameBottom
    (good gamma₁ first firstInitial).1 (good gamma₂ second secondInitial).1
  refine ⟨sameState, ?_⟩
  have sameReindexed :=
    first.eqOn_lineParticle_reindexed_of_absoluteClockState_eq second sameState
  intro query queryIn
  funext particle
  obtain ⟨line, rfl⟩ := first.lineParticleEquiv.surjective particle
  simpa only [sameLabels] using congrFun (sameReindexed queryIn) line

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
